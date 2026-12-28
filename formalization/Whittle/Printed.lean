/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Comparison

/-! # Exact printed and transferred three-state data (§6.2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Printed
def passive : Mat 3 := (1/10^8 : ℝ) • Matrix.of ![
  ![30368587,25184515,44446898],
  ![40839084,41334941,17825975],
  ![66146205,18408290,15445505]]
def active : Mat 3 := (1/10^8 : ℝ) • Matrix.of ![
  ![23763148,42381178,33855674],
  ![54401527,27028947,18569526],
  ![6938943,38776507,54284550]]

/-- false is the exact printed table. true moves mass in active row 1 only. -/
def arm (transfer : Bool) : Arm 3 where
  P a :=
    let ε : ℝ := if transfer then 4039579407/15414669800000000 else 0
    if a then active + Matrix.of (fun i => if i = 0 then ![ε,0,-ε] else 0)
    else passive
  r a i := if a then ![99663977,22770951,17300611] i / (10^8 : ℝ) else 0

def cut (transfer : Bool) : Cut 3 :=
  if transfer then
    ⟨2/5, vec ![2/5, 139987226/385366745, 91232821/385366745], 0, 1⟩
  else
    ⟨1544082906852485/3860207940394447,
      vec ![1544082906852485/3860207940394447, 1402248056144190/3860207940394447,
        913876977397772/3860207940394447], 0, 1⟩

/-- Exact prefix witnesses recorded in the public arithmetic supplement. -/
def prices (transfer : Bool) : State 3 → ℝ :=
  if transfer then
    ![99663977/100000000, 115418146629481372418857/371084806434529100000000,
      -11536766821007135240593286778767/35159328877744428910840200000000]
  else
    ![99663977/100000000, 100990889798929293042257/324699256124955550000000,
      -74842762808015354780839/228090128554508400000000]

def middle (transfer : Bool) : ℝ := (prices transfer 0 + prices transfer 1) / 2
end Printed

end Whittle
