module

public import Paper.ConvexFilling

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## Forms at or above the dimension of the parameter space -/

variable [FiniteDimensional ℝ Y]

theorem too_many (hp : Module.finrank ℝ Y < p) (a : Form Y p) : a = 0 := by
  ext v
  exact a.toAlternatingMap.map_linearDependent v (fun hv => hp.not_ge
    (by simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank))

theorem top_exact (hp : Module.finrank ℝ Y ≤ p+1) (a : Smooth Y (p+1)) :
    ∃ b : Smooth Y p, a = exterior b := by
  have hh : exterior a = 0 := Subtype.ext (funext fun _ =>
    too_many (hp.trans_lt (Nat.lt_succ_self _)) _)
  refine ⟨contract (0:Y) a,?_⟩
  have he := poincare (0:Y) a
  rwa [hh,_root_.map_zero,zero_add] at he

end DeRham
end Paper
end
