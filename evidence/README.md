# Exact rational examples

Run `python3 -B evidence/check.py` from the repository root. Python 3.10+ and its standard library are sufficient. The checker is a finite arithmetic verifier, not a certificate generator.

The exact JSON input records the four-state logarithmic-loss counterexample, the printed and calibrated three-state examples, and the four-state variance-reduction model. The script also verifies the deterministic trajectory plotted in Figure 1 using coordinates in the TeX source. It checks the Bellman advantages, stationary prefix activities, relevant contraction and excursion inequalities, and variance calculations. The paper itself proves the stationary estimates and asymptotic results under their stated hypotheses.
