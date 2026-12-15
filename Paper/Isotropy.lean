module

public import Paper.Hyperplane
public import Paper.Change
public import Paper.Hessian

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

/-! ## An isotropic quadratic lower bound on every inner ball -/

namespace Laplace
open Metric
open scoped InnerProductSpace
variable {a v w : X} {r : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem ball_shape (hr : 0 < r) : Window (closedBall (0:X) r) := by
  have hz := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds (0:X) hr)
  exact ⟨⟨isCompact_closedBall _ _,convex_closedBall _ _,0,hz⟩,hz⟩

theorem moment_pos (μ : Measure X) [μ.IsAddHaarMeasure] (hr : 0 < r) (hv : v ≠ 0) :
    0 < ∫ x in closedBall (0:X) r, ⟪v,x⟫^2 ∂μ := by
  have h := ball_shape (X:=X) hr
  have hi : IntegrableOn (fun x => ⟪v,x⟫^2) (closedBall (0:X) r) μ :=
    ((continuous_const.inner continuous_id).pow 2).continuousOn.integrableOn_compact h.compact
  have hn : ∀ᵐ x ∂μ, ⟪v,x⟫ ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (Graphs.hyperplane_null μ v hv _)
  have he : Function.support (fun x => ⟪v,x⟫^2) =ᵐ[μ.restrict (closedBall (0:X) r)] (univ : Set X) := by
    filter_upwards [ae_restrict_of_ae hn] with x hx
    exact propext ⟨fun _ => mem_univ _,fun _ => pow_ne_zero 2 hx⟩
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).mpr
  rw [measure_congr he,Measure.restrict_apply_univ]
  exact (isOpen_interior.measure_pos μ h.full).trans_le (measure_mono interior_subset)

theorem same_moment (μ : Measure X) [μ.IsAddHaarMeasure] (r : ℝ) (he : ‖v‖ = ‖w‖) :
    (∫ x in closedBall (0:X) r, ⟪w,x⟫^2 ∂μ) =
      ∫ x in closedBall (0:X) r, ⟪v,x⟫^2 ∂μ := by
  let E := (ℝ ∙ (v-w))ᗮ
  let R := E.reflection
  let e := R.toContinuousLinearEquiv
  have hdet : |LinearMap.det (e : X →ₗ[ℝ] X)| = 1 := by
    change |LinearMap.det E.reflection.toLinearMap| = 1
    rw [E.det_reflection,abs_pow,abs_neg,abs_one,one_pow]
  have hm : e '' closedBall (0:X) r = closedBall (0:X) r := by
    ext y
    rw [e.image_eq_preimage_symm,mem_preimage]
    change R.symm y ∈ closedBall (0:X) r ↔ _
    simp [mem_closedBall]
  have hv : R v = w := Submodule.reflection_sub he
  have hi := change_vars μ e (closedBall (0:X) r) (fun x => ⟪w,x⟫^2)
  rw [hm,hdet,one_mul] at hi
  refine hi.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change ⟪w,R x⟫^2 = ⟪v,x⟫^2
  rw [← hv,R.inner_map_map]

theorem isotropic [Nontrivial X] (μ : Measure X) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : X, (∫ x in closedBall (0:X) r, ⟪v,x⟫^2 ∂μ) = κ * ‖v‖^2 := by
  obtain ⟨u,hu⟩ := (show (sphere (0:X) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  refine ⟨_,moment_pos μ hr (norm_pos_iff.mp (zero_lt_one.trans_eq hu'.symm)),?_⟩
  intro v
  have ht : ‖‖v‖ • u‖ = ‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_norm,hu',mul_one]
  rw [same_moment μ r ht]
  simp only [real_inner_smul_left,mul_pow,integral_const_mul]
  exact mul_comm _ _

theorem odd_term (μ : Measure X) [μ.IsAddHaarMeasure] (r : ℝ) (a v : X) :
    (∫ x in closedBall (0:X) r, ⟪a,x⟫ * ⟪v,x⟫^2 ∂μ) = 0 := by
  let F := (closedBall (0:X) r).indicator (fun x => ⟪a,x⟫ * ⟪v,x⟫^2)
  have ho (x : X) : F (-x) = -F x := by
    by_cases h : ‖x‖ ≤ r <;> simp [F,mem_closedBall,inner_neg_right,h]
  have hi := integral_neg_eq_self F μ
  simp_rw [ho] at hi
  rw [integral_neg] at hi
  unfold F at hi
  rw [integral_indicator measurableSet_closedBall] at hi
  linarith

theorem curvature [Nontrivial X] (μ : Measure X) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ v : X, (∫ x in closedBall (0:X) r, ⟪v,x⟫^2 ∂μ) = κ * ‖v‖^2) ∧
      ∀ D : Set X, IsCompact D → closedBall (0:X) r ⊆ D →
        ∀ a v, κ * ‖v‖^2 ≤ ⟪v,hess μ D a v⟫ := by
  obtain ⟨κ,hκ,h⟩ := isotropic μ hr
  refine ⟨κ,hκ,h,?_⟩
  intro D hd hs a v
  let b := closedBall (0:X) r
  have hb : IsCompact b := isCompact_closedBall _ _
  have hc : Continuous (fun x => ⟪v,x⟫^2) := (continuous_const.inner continuous_id).pow 2
  have hc' : Continuous (fun x => ⟪a,x⟫ * ⟪v,x⟫^2) :=
    (continuous_const.inner continuous_id).mul hc
  have hi := wt_int μ hd a hc
  rw [hess_quad μ hd,← h]
  apply le_trans _ (setIntegral_mono_set hi (Eventually.of_forall fun x =>
    mul_nonneg (weight_pos _ _).le (sq_nonneg _)) (Eventually.of_forall hs))
  have h₁ := hc'.continuousOn.integrableOn_compact (μ:=μ) hb
  have h₂ := hc.continuousOn.integrableOn_compact (μ:=μ) hb
  have hle : (∫ x in b, ⟪a,x⟫ * ⟪v,x⟫^2 + ⟪v,x⟫^2 ∂μ) ≤
      ∫ x in b, weight a x * ⟪v,x⟫^2 ∂μ := by
    apply integral_mono (h₁.add h₂) (IntegrableOn.mono_set hi hs)
    intro x
    change ⟪a,x⟫ * ⟪v,x⟫^2 + ⟪v,x⟫^2 ≤ _
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)
  rw [integral_add h₁ h₂,odd_term μ r a v,zero_add] at hle
  exact hle

end Laplace

end Paper
end
