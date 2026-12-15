module

public import Paper.NormalUpper

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

/-! ## Volume in the time and space axes of a chart -/

variable (R : NormalChart X Y I)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem time_axis (z : ℝ × X) : R.axes.repr z none = z.1 := by
  rw [axes,Basis.repr_reindex_apply]
  change ((Basis.singleton Unit ℝ).prod R.e.toBasis).repr z (Sum.inl ()) = _
  rw [Basis.prod_repr_inl,Basis.singleton_repr]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem space_axis (z : ℝ × X) (i : I) : R.axes.repr z (some i) = ⟪R.e i,z.2⟫ := by
  rw [axes,Basis.repr_reindex_apply]
  change ((Basis.singleton Unit ℝ).prod R.e.toBasis).repr z (Sum.inr i) = _
  rw [Basis.prod_repr_inr,R.e.coe_toBasis_repr_apply,R.e.repr_apply_apply]

omit [FiniteDimensional ℝ Y] in
theorem axes_inner (z r : ℝ × X) :
    ⟪R.toAmbient z,R.toAmbient r⟫ = ⟪z.1,r.1⟫ + ⟪z.2,r.2⟫ := by
  have h (p : ℝ × X) (i : Option I) : ⟪R.b i,R.toAmbient p⟫ = R.axes.repr p i := by
    rw [← R.from_repr,R.toAmbient.symm_apply_apply]
  rw [← R.b.sum_inner_mul_inner (R.toAmbient z) (R.toAmbient r),Fintype.sum_option,
    ← R.e.sum_inner_mul_inner z.2 r.2,← real_inner_comm (R.toAmbient z),h,h,R.time_axis,
    R.time_axis,Real.inner_apply,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_comm (R.toAmbient z),h,h,R.space_axis,R.space_axis,← real_inner_comm (R.e i)]

def axesIsometry : WithLp 2 (ℝ × X) ≃ₗᵢ[ℝ] Y where
  toLinearEquiv := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).toLinearEquiv.trans
    R.toAmbient.toLinearEquiv
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
    exact R.axes_inner z.ofLp z.ofLp

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem preserving : MeasurePreserving R.toAmbient (volume.prod volume) volume :=
  R.axesIsometry.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

end NormalChart
end Paper
end
