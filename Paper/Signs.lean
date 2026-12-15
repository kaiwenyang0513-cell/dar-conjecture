module

public import Paper.Patches

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Rotation
variable {N : ℕ} [NeZero N] {U : Rotation X N}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

def signed (U : Rotation X N) (σ : ZMod N → ℚ) : X →ₗ[ℝ] X :=
  ∑ i, (σ i:ℝ) • (U.move i).toLinearMap

theorem signed_apply (U : Rotation X N) (σ : ZMod N → ℚ) (x : X) :
    U.signed σ x = ∑ i, (σ i:ℝ) • U.move i x := by
  simp [signed,LinearMap.sum_apply]

theorem Patch.abs_sign (A : Patch U) {w z : X}
    (hw : w ∈ Metric.closedBall A.center (2*A.rad))
    (hz : ‖z‖ ≤ 2*A.rad) (k : ZMod N) :
    |⟪w,U.move k (A.v+z)⟫| = (A.σ k : ℝ)*⟪w,U.move k (A.v+z)⟫ := by
  have hp := A.valid w hw z (mem_closedBall_zero_iff.mpr hz) k
  rcases A.signs k with h|h <;> simp [h] at hp ⊢
  · exact hp.le
  exact hp.le

end Rotation

end Paper
end
