"""Validate the article's rational examples and figure against retained records.

Run with Python 3.10 or later. Only the standard library is needed.
This is a verifier, not a certificate generator. For each model one
passive fundamental matrix checks all supplied prefix witnesses.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
TEX = HERE.parent / "src"


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def values(entries):
    return tuple(Q(x) for x in entries)


def pair(x, y):
    return zip(x, y, strict=True)


def dot(x, y):
    return sum(a * b for a, b in pair(x, y))


def sub(x, y):
    return tuple(a - b for a, b in pair(x, y))


def add(x, y):
    return tuple(a + b for a, b in pair(x, y))


def scale(a, x):
    return tuple(a * b for b in x)


def lincomb(x, rows):
    return tuple(dot(x, col) for col in zip(*rows, strict=True))


def mul(rows, x):
    return tuple(dot(row, x) for row in rows)


def inverse(rows):
    """Invert a small rational matrix by elimination."""
    n = len(rows)
    aug = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(rows)]
    for k in range(n):
        j = next(i for i in range(k, n) if aug[i][k])
        aug[k], aug[j] = aug[j], aug[k]
        aug[k] = scale(1 / aug[k][k], aug[k])
        for i in range(n):
            if i != k:
                aug[i] = sub(aug[i], scale(aug[i][k], aug[k]))
    return tuple(row[n:] for row in aug)


def witnesses(model, cert, extra_tie=None):
    """Check the supplied advantages through passive-row Poisson identities.

    Write Z = (I - P0 + 11^T)^-1 and D = (P1 - P0)Z.
    Given price-independent advantage columns a,b at prefix H, the
    claimed advantage is a - price*b. With passive rewards zero the
    charged Poisson right hand side relative to P0 is H*(a-price*b).
    Thus a=r+D(H*a), b=1+D(H*b), and the activity is pi0 dot (H*b).
    """
    passive, active, reward = model
    n = len(reward)
    ones = (Q(1),) * n
    require(len(passive) == len(active) == n, "number of rows")
    require(cert["deterministic_rules"] == 2**n, "number of deterministic binary rules")
    for row in passive + active:
        require(len(row) == n and sum(row) == 1 and min(row) > 0, "positive row")
    z = inverse(tuple(tuple(1 + (i == j) - p for j, p in enumerate(row))
                      for i, row in enumerate(passive)))
    mu = lincomb(ones, z)
    require(sum(mu) == 1 and min(mu) > 0 and lincomb(mu, passive) == mu,
            "passive invariant law")
    delta = tuple(sub(a, p) for a, p in pair(active, passive))
    response = tuple(lincomb(row, z) for row in delta)
    idx = values(cert["indices"])
    require(len(idx) == n and all(a > b for a, b in zip(idx, idx[1:])),
            "decreasing prices")
    levels = values(cert["prefix_activation"])
    require(len(levels) == len(cert["bellman"]) == n + 1, "prefix list")
    require(len(cert["zone_l1"]) == n, "number of affine zones")
    for k, rec in enumerate(cert["bellman"]):
        require(k == rec["active"], "prefix size")
        a, b = values(rec["intercept"]), values(rec["price_coefficient"])
        ha = a[:k] + (Q(0),) * (n - k)
        hb = b[:k] + (Q(0),) * (n - k)
        require(a == add(reward, mul(response, ha)), "intercepts")
        require(b == add(ones, mul(response, hb)), "slopes")
        require(dot(mu, hb) == levels[k], "prefix activity")
        for switch in (k - 1, k):
            if not 0 <= switch < n:
                require(b == ones, "unbounded price interval")
                continue
            nu = idx[switch]
            for i, value in enumerate(sub(a, scale(nu, b))):
                equality = i == switch or (i, nu) == extra_tie
                signed = value if i < k else -value
                require(signed == 0 if equality else signed > 0,
                        f"advantage at prefix {k}, price {nu}, state {i + 1}")
        if k < n:
            rows = tuple(sub(active[i], delta[k]) if i < k else passive[i]
                         for i in range(n))
            largest = max(sum(map(abs, sub(r, s))) for r, s in combinations(rows, 2))
            require(largest / 2 == Q(cert["zone_l1"][k]), "zone norm")
    return mu, response, idx, levels


def equation(filename, label):
    source = (TEX / filename).read_text(encoding="utf-8")
    return source.split(r"\label{eq:" + label + "}", 1)[1].split(r"\end{equation}", 1)[0]


def tex_matrices(block, denominator):
    matrices = re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", block, re.S)
    for match in matrices:
        if "P^" in match:
            continue
        yield tuple(tuple(Q(x.strip()) / denominator for x in line.split("&"))
                    for line in match.strip().split(r"\\"))


def logarithmic(cert):
    raw = equation("counterexample.tex", "rows")
    triples = re.findall(r"&(\d+/\d+)&(\d+/\d+)&(\d+/\d+)", raw)
    require(len(triples) == 5 and r"2\ \mathrm{active}" in raw,
            "four passive rows and one active replacement")
    source = (TEX / "counterexample.tex").read_text(encoding="utf-8")
    require(r"$t=1/8$" in source and r"r^0=0" in raw, "middle split and passive rewards")
    rows = tuple((a, b / 8, 7 * b / 8, c) for a, b, c in map(values, triples))
    passive = rows[:4]
    active = (rows[0], rows[4], *rows[2:4])
    reward = values(re.search(r"r\^1=\(([^)]+)\)", raw).group(1).split(","))
    require(reward == (1, Q(3, 4), -1, -2), "logarithmic rewards")
    mu, resp, idx, levels = witnesses((passive, active, reward), cert)
    require(mu == values(cert["equilibrium"]) == values(["7/48", "1/96", "7/96", "37/48"]),
            "four-state equilibrium")
    require(resp[1] == values(cert["passive_response"]) == scale(Q(1, 8), (-6, 3, 21, -18)),
            "active deviation in state 2")
    require(idx == (1, 0, -1, -2) and levels[1] == Q(7, 48), "index order and cut")
    require(min(row[1] for row in rows) == Q(1, 384) and max(row[1] for row in rows) < Q(1, 8),
            "bounds on entry to state 2")
    require(sub(rows[1], rows[2])[0] == Q(29, 42) and
            sum(sub(rows[1], rows[2])[1:3]) == Q(-17, 21), "split error coefficients")
    lam = Q(cert["unstable_eigenvalue"])
    # Recover the two group columns and the effect of an activation.
    middle = scale(Q(1, 8), add(passive[1], scale(7, passive[2])))
    rho = passive[0][0] - passive[3][0]
    a = middle[0] - passive[3][0]
    b = (passive[1][0] - active[1][0]) / 2
    g = sum(sub(active[1], passive[1])[1:3])
    require(sum(sub(passive[0], passive[3])[1:3]) == 0
            and sum(sub(middle, passive[3])[1:3]) == rho, "passive group dynamics")
    require((rho, a, b, g) == values(["3/4", "3/16", "3/8", "3/4"]), "group coefficients")
    require(lam == rho + b == Q(9, 8) and a * g == b**2, "positive expansion")
    require(2 * b / (1 - rho) - a * g / (1 - rho)**2 == Q(3, 4), "deterministic run sum")
    # Test the typeset marks against the full four-state priority rule.
    text = (TEX / "iterates.tex").read_text(encoding="ascii")
    marks = {}
    for branch, data in re.findall(r"\\def\\exc(\w+)\{([^}]+)\}", text):
        for step, percentage in re.findall(r"\(([-.0-9]+),([-.0-9]+)\)", data):
            require(Q(step).denominator == 1 and Q(step) not in marks, "step label")
            marks[int(Q(step))] = (branch, Q(percentage))
    require(set(marks) == set(range(-24, 41)), "all plotted steps")
    x = lam**-24 / 72
    m = add(mu, scale(x, values([-1, "1/4", "7/4", -1])))
    for n in range(-24, 41):
        x = levels[1] - m[0]
        y = m[1] + m[2] - Q(1, 12)
        require(min(m) > 0 and m[2] == 7 * m[1], "split and interior")
        if n <= 0:
            require(y == 2 * x and x == lam**n / 72, "incoming ray")
        branch, height = marks[n]
        expected = ("Returning" if x < 0 else "Saturated" if x >= m[1]
                    else "Rising" if n < 0 else "Falling")
        require(branch == expected and abs(100 * x - height) <= Q(1, 20_000_000),
                f"plotted branch and ordinate at {n}")
        m = add(lincomb(m, passive), scale(min(max(0, x), m[1]), sub(rows[4], rows[1])))
    print("Four-state counterexample: prices, equilibrium, split, all 65 plotted steps.")


def source_tables(cert, calibrated):
    raw = equation("applications.tex", "print")
    require(all(x in raw for x in ("10^8P^0", "10^8P^1", "10^8 r^1", "r^0&=0")),
            "three-state scale and passive rewards")
    passive, active = tex_matrices(raw, 10**8)
    reward = scale(Q(1, 10**8), values(re.search(r"r\^1=\(([^)]+)\)", raw).group(1).split(",")))
    if calibrated:
        eps = Q(4039579407, 15414669800000000)
        source = " ".join((TEX / "applications.tex").read_text(encoding="utf-8").split())
        require(f"transfer ${eps}$ from entry $(1,3)$ to $(1,1)$ in $P^1$" in source,
                "transfer in article")
        active = (add(active[0], (eps, 0, -eps)), *active[1:])
    _, _, idx, levels = witnesses((passive, active, reward), cert)
    require(levels[2] > Q(3, 4), "second prefix")
    if calibrated:
        require(levels[1] == Q(2, 5), "calibrated cut")
    else:
        numer, denom = re.search(r"\\frac\{(\d+)\}\{(\d+)\}",
                                 equation("applications.tex", "quota")).groups()
        require(levels[1] == Q(int(numer), int(denom)), "printed cut")
        require(Q(2, 5) - levels[1] == Q(cert["distance_to_two_fifths"]) > 0,
                "regular implemented quota")
        require(Q("0.3999999302355") < levels[1] < Q("0.3999999302356"), "cut decimals")
    norm = max(values(cert["zone_l1"]))
    require(norm < Q("0.56") and (calibrated or norm == Q(111891, 200000)),
            "global contraction")
    require(idx[0] == Q("0.99663977") and Q("0.3110") < idx[1] < Q("0.3111")
            and Q("-0.3282") < idx[2] < Q("-0.3280"), "three index enclosures")
    table = [
        (idx[0], (22, 23), (17, 18)),
        (idx[0], idx[1], (-48, -46)),
        ((87, 89), idx[1], idx[2]),
        ((101, 102), (29, 30), idx[2]),
    ]
    for rec, bounds in pair(cert["bellman"], table):
        coefficients = pair(values(rec["intercept"]), values(rec["price_coefficient"]))
        for (a, b), bound in pair(coefficients, bounds):
            require(b > 0, "positive price coefficient")
            if isinstance(bound, tuple):
                require(bound[0] < 100 * a / b < bound[1], "ratio interval")
            else:
                require(a / b == bound, "shared ratio")
    nu = (idx[0] + idx[1]) / 2
    prefix = cert["bellman"][1]
    adv = sub(values(prefix["intercept"]), scale(nu, values(prefix["price_coefficient"])))
    cost = (adv[0], -adv[1], -adv[2])
    require(min(cost) > 0 and max(cost[:2]) < Q("0.3845"), "change costs")
    threshold = (active[0], *passive[1:])
    changes = tuple(sub(row, orig) for row, orig in pair((passive[0], *active[1:]), threshold))
    for kind, intervals in (("WIP", [559, -104, 70]), ("split", [195, -17, 18])):
        rec = cert[kind]
        x = values([-1, 0, 1])
        total = 0
        for n, (step, lower) in enumerate(pair(rec["steps"], intervals)):
            require(step["step"] == n + 1, "iteration number")
            u = (max(x[0], 0), max(-x[0], 0), 0)
            if kind == "split" and n == 0:
                u = (0, Q(1, 2), Q(1, 2))
            require(dot(u, (-1, 1, 1)) == -x[0], "signed budget")
            x = add(lincomb(x, threshold), lincomb(u, changes))
            total += dot(cost, u)
            require(x == values(step["x"]) and total == Q(step["partial_cost"]),
                    "displayed iteration and cost")
            require(lower < 1000 * x[0] < lower + 1, "enclosure of first coordinate")
        tail = max(cost[:2]) * sum(map(abs, x)) / (2 * (1 - norm))
        require(Q(rec["tail"]) == tail and Q(rec["cost"]) == total
                and Q(rec["upper"]) == total + tail, "retained tail bound")
        if kind == "split":
            require(sum(map(abs, x)) < Q("0.0366") and total < Q("0.576"), "split bounds")
            require(tail < Q("0.3845") * Q("0.0366") / (2 * (1 - Q("0.56"))) < Q("0.0161"),
                    "article tail bound")
        else:
            require(total > Q("0.6003"), "priority lower bound")
    require(Q(cert["split"]["upper"]) < Q(cert["WIP"]["cost"]), "strict comparison")
    name = "Transferred" if calibrated else "Printed"
    print(f"{name} data: q = {levels[1]}, zone bound {norm}, strict three-step comparison.")


def variance(cert):
    raw = equation("variance.tex", "variance")
    passive, replacements = tex_matrices(raw, 100)
    active = (passive[0], replacements[0], passive[2], replacements[1])
    source = (TEX / "variance.tex").read_text(encoding="utf-8")
    require(raw.count(r"\frac1{100}") == 2 and r"r^0=0" in source,
            "variance scale and passive rewards")
    require(r"P^1_{2,\cdot}\\ P^1_{4,\cdot}" in raw, "variance replacement rows")
    reward = values(re.search(r"r\^1=\(([^)]+)\)", source).group(1).split(","))
    mu, _, idx, _ = witnesses((passive, active, reward), cert, extra_tie=(3, 0))
    require(idx == (1, 0, -1, Q(-25, 22)), "indices with extra indifference")
    require(mu == values(cert["mean"]) == scale(Q(1, 125), (25, 16, 64, 20)), "population")
    expected = [
        ("-1/20", 1, "-1/20", 1), (0, "21/20", 0, "21/20"),
        (0, "700/257", 0, "-35/257"), ("1309/771", "791/771", "-875/771", "770/771"),
        ("19/11", 1, "-25/22", 1)
    ]
    for rec, row in pair(cert["bellman"], expected):
        a = values(rec["intercept"])
        b = values(rec["price_coefficient"])
        require((a[1], b[1], a[3], b[3]) == values(row), "advantage table")
    q, p_b, p_c, d = values(["1/5", "3/20", "2/5", "1/20"])
    high, eta = values([1, 0, 0, 0]), (q, p_b, p_b, p_c)
    for row in passive:
        require(lincomb(lincomb(row, passive), passive) == mu, "third passive power")
    for row in passive + active:
        require(row[3] == (1 - row[0]) / 5 and dot(row, eta) == q, "conditional split")
    shifts = [sub(a, p) for a, p in pair(active, passive)]
    require(mul(passive, high) == eta and mul(shifts, high) == (0, d, 0, d), "mean effect")
    require(sub(shifts[1], shifts[3]) == scale(Q(21, 20), (0, 1, -1, 0)), "hidden difference")

    def moments(row):
        return tuple(sum(p * a * b for p, a, b in zip(row, f, g, strict=True))
                     - dot(row, f) * dot(row, g) for f in (high, eta) for g in (high, eta))

    innovations = lincomb(mu, [moments(row) for row in passive])
    cov = values(x for row in cert["projected_covariance"] for x in row)
    require(innovations == cov == scale(Q(1, 125), (19, 0, 0, 1))
            and "$19/125$ and $1/125$" in source, "noise covariance")
    require(cov[0] + cov[3] == q * (1 - q), "scalar variance")
    diff = [sub(moments(a), moments(p)) for a, p in pair(active, passive)]
    factor = d * (p_c - p_b)
    require(sub(diff[1], diff[3]) == (2 * factor, 0, 0, 0), "covariance correction")
    require(factor == Q(cert["exchange_factor"]) == Q(1, 80)
            and r"p_{\mathsf C}-p_{\mathsf B})=1/80" in source, "gain factor")
    print("Variance example: extra tie, mean, noise covariance, gain factor 1/80.")


def main():
    data = json.loads((HERE / "certificates.json").read_bytes())
    require(set(data) == {"logarithmic", "printed", "calibrated", "variance"}, "record set")
    logarithmic(data["logarithmic"])
    source_tables(data["printed"], False)
    source_tables(data["calibrated"], True)
    variance(data["variance"])
    print("Exact comparisons passed. The asymptotic and all-budget claims use the proofs.")


if __name__ == "__main__":
    main()
