module

public import Paper.InitialPositivity

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace RegularGauge
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

variable [Nontrivial X]

/-! ## Bounding the shape operator by the reciprocal of the ball radius -/

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem slope_bound {f g : X → X} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ∀ᶠ z in 𝓝 x, ‖f z-f x‖ ≤ ‖g z-g x‖ / a) (v : X) :
    ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ g x v‖ / a := by
  have aux {f : X → X} (hf : DifferentiableAt ℝ f x) :
      Tendsto (fun s : ℝ => s⁻¹ • (f (x+s • v) - f x)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    simpa only [zero_add,zero_smul,add_zero] using!
      (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto (aux hf).norm ((aux hg).norm.div_const a)
  have hc : Tendsto (fun s : ℝ => x+s • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using! (((continuous_const.add (continuous_id.smul continuous_const)) :
      Continuous (fun s : ℝ => x+s • v)).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  filter_upwards [hc.eventually h] with s hs
  rw [norm_smul,norm_smul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem tangent_le (hu : ‖u‖ = 1) (v : X) : ‖tangentProj u v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tangent_apply,norm_sub_sq_real,real_inner_smul_right,real_inner_comm v u,
    norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
  nlinarith [sq_nonneg ⟪u,v⟫]

theorem curvature_bound (hd : Window D) (hp : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (v : X) : ‖shape D u x v‖ ≤ ‖v‖ / a := by
  by_cases hf : DifferentiableAt ℝ (Gauge.normal D) x
  · have hb := Gauge.boundary hd.toSolid hx (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    have hn : x ≠ 0 := fun he => hb.2 (he.symm ▸ hd.zero)
    obtain ⟨hg,he⟩ := radial_derivative hd hp hb
    have he' := he (tangentProj u v) (by rw [normal_at hd hp hu hx,tangent_orthogonal hu])
    apply (slope_bound hf hg (a:=a) ((eventually_ne_nhds hn).mono
      fun z hz => Gauge.norm_control hd hp hz hn) (tangentProj u v)).trans
    rw [he']
    exact div_le_div_of_nonneg_right (tangent_le hu v) hp.1.le
  rw [shape,ContinuousLinearMap.comp_apply,fderiv_zero_of_not_differentiableAt hf]
  simpa using div_nonneg (norm_nonneg v) hp.1.le

end RegularGauge
end Sections
end Paper
end
