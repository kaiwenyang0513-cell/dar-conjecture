module

public import Paper.RadiiPositivity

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

/-! ## Positivity persists near the time endpoints -/

omit [LinearOrder I] [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem near_positive {F : ℝ × X → Matrix I I ℝ} (hc : Continuous F)
    (hh : ∀ y, (F y).IsHermitian) (hp : (F z).PosDef) : ∀ᶠ w in 𝓝 z, (F w).PosDef := by
  have hu : Continuous (fun q : (ℝ × X) × (I → ℝ) => q.2 ⬝ᵥ F q.1 *ᵥ q.2) :=
    continuous_snd.dotProduct ((hc.comp continuous_fst).matrix_mulVec continuous_snd)
  let S := sphere (0:I → ℝ) 1
  have ht : ∀ᶠ w in 𝓝 z, ∀ y ∈ S, 0 < y ⬝ᵥ F w *ᵥ y := by
    apply Paper.Barrier.tube (isCompact_sphere _ _)
    intro y hy
    have he := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hy).trans_ne one_ne_zero)
    have hb : 0 < y ⬝ᵥ F z *ᵥ y := by simpa only [star_trivial] using hp.dotProduct_mulVec_pos he
    exact hu.continuousAt.eventually (lt_mem_nhds hb)
  filter_upwards [ht] with w hw
  apply PosDef.of_dotProduct_mulVec_pos (hh w)
  intro a ha
  rw [star_trivial]
  have hn := norm_pos_iff.mpr ha
  have hh' := hw (‖a‖⁻¹ • a) (mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn.ne']))
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh' (by positivity)) (by positivity)

omit [FiniteDimensional ℝ X]

theorem Pair.spatial_tangent (H : Pair K L) (N : NormalChart X Y I) (z : ℝ × X) (v : X) :
    ⟪N.u z.2,Bochner.part (0,v) (N.position K L) z⟫ = 0 := by
  rw [H.spatial,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    H.left.tangent_contact (N.ne_zero _),H.right.tangent_contact (N.ne_zero _),
    mul_zero,mul_zero,add_zero]

theorem Pair.metric (H : Pair K L) (hg : 0 < gap K L (N.u z.2)) :
    (N.chart K L).R z = (gap K L (N.u z.2))⁻¹ • N.interpolate K L z := by
  ext i j
  change ⟪fderiv ℝ (N.scaled K L) z.2 (N.e i),
      Bochner.part (0,N.e j) (N.position K L) z⟫ = _
  rw [H.normal_deriv hg,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    H.spatial_tangent,mul_zero,add_zero,H.spatial,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm (fderiv ℝ (contact K) _ _),
    real_inner_comm (fderiv ℝ (contact L) _ _),H.left.contact_hessian (N.ne_zero _),
    H.right.contact_hessian (N.ne_zero _)]
  rfl

theorem Pair.positive_near (H : Pair K L) (N : NormalChart X Y I) (ht : z.1 ∈ Icc 0 1) :
    ∀ᶠ w in 𝓝 z, (N.interpolate K L w).PosDef :=
  near_positive (H.interpolate_smooth N).continuous (H.interpolate_symm N) (H.interpolate_pos N ht)

end NormalChart
end Paper
end
