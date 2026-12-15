module

public import Paper.SmoothBodies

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

open SmoothBody
open scoped ContDiff NNReal

/-! ## The gradient of the support function on the affine slope slice -/

def inverseSlope (D : Set X) (w : Y) := H.F.proj (contact D (H.direction w))

def radii (D : Set X) (w : Y) := fderiv ℝ (H.inverseSlope D) w

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem direction_ne (w : Y) : H.direction w ≠ 0 := by
  intro h
  have ht : ⟪H.e,H.direction w⟫ = 1 := H.normal.last w 1
  simp [h] at ht

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem direction_deriv (w : Y) :
    HasFDerivAt H.direction H.F.emb.toContinuousLinearMap w :=
  H.F.emb.toContinuousLinearMap.hasFDerivAt.add_const _

omit [FiniteDimensional ℝ Y] in
theorem support_deriv (hd : SmoothBody D) (w : Y) :
    HasFDerivAt (ht D ∘ H.direction) (dual Y (H.inverseSlope D w)) w := by
  have hh := ((hd.smooth _ (H.direction_ne w)).differentiableAt (by simp)).hasFDerivAt
  rw [Face.gradient hd.toSolid hh.differentiableAt (hd.contact_mem (H.direction_ne w))] at hh
  have he : dual Y (H.inverseSlope D w) =
      (innerSL ℝ (contact D (H.direction w))).comp H.F.emb.toContinuousLinearMap := by
    ext v
    change ⟪H.F.proj (contact D (H.direction w)),v⟫ =
      ⟪contact D (H.direction w),H.F.emb v⟫
    rw [real_inner_comm v,H.F.adj,real_inner_comm (H.F.emb v)]
  rw [he]
  exact hh.comp w (H.direction_deriv w)

omit [FiniteDimensional ℝ Y] in
theorem inverse_smooth (hd : SmoothBody D) : ContDiff ℝ ∞ (H.inverseSlope D) := by
  have hc : ContDiff ℝ ∞ H.direction :=
    H.F.emb.toContinuousLinearMap.contDiff.add contDiff_const
  apply contDiff_iff_contDiffAt.mpr
  intro w
  exact H.F.proj.toContinuousLinearMap.contDiff.contDiffAt.comp w
    ((hd.smooth_contact (H.direction_ne w)).comp w hc.contDiffAt)

theorem inverse_mem (hd : SmoothBody D) (w : Y) :
    H.inverseSlope D w ∈ H.base D ∧ H.grad D (H.inverseSlope D w) = w := by
  change H.inverseSlope D w ∈ {b ∈ H.base D | H.grad D b = w}
  rw [H.gradient_fiber hd.toRounded]
  exact mem_image_of_mem _ (hd.contact_mem (H.direction_ne w))

theorem inverse_grad (hd : SmoothBody D) (hy : b₀ ∈ H.base D) :
    H.inverseSlope D (H.grad D b₀) = b₀ := by
  rw [inverseSlope,hd.contact_eq (H.direction_ne _) (H.tangent hd.toSolid hy),H.first]

theorem inverse_range (hd : SmoothBody D) : range (H.inverseSlope D) = H.base D := by
  ext y
  exact ⟨by rintro ⟨w,rfl⟩; exact (H.inverse_mem hd w).1,
    fun hy => ⟨_,H.inverse_grad hd hy⟩⟩

theorem inverse_injective (hd : SmoothBody D) : Function.Injective (H.inverseSlope D) :=
  Function.LeftInverse.injective (g:=H.grad D) (fun w => (H.inverse_mem hd w).2)

end Upper

end Sections
end Paper
end
