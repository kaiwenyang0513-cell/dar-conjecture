module

public import Paper.CutEnergy

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## The integrated estimate with boundary weight -/

omit [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem test_end (P : Patch F U M τ) (H : Defining U h)
    (hx : x ∈ U) (p : ℕ) (d : X → ℝ) (a : X → Total I) :
    ∀ᶠ n in atTop, F.testValue p (cut U h n) d (recover τ a) x =
      (p:ℝ)*variation F M d a x := by
  filter_upwards [H.eventually_one hx] with n hn
  have hg : F.gradient (cut U h n) x = 0 := by
    ext i
    simp [gradient,part,hn.fderiv_eq]
  simp [test_recover P hx,hg,eval,hn.eq_of_nhds]

omit [Nonempty I] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem test_measurable (P : Patch F U M τ) (H : Defining U h)
    (ha : MemLp a 2 (μ.restrict U)) (hv : IntegrableOn (variation F M d a) U μ)
    (n p : ℕ) :
    AEStronglyMeasurable (F.testValue p (cut U h n) d (recover τ a)) (μ.restrict U) := by
  have hh : ContinuousOn (fun x => 2*eval (F.co x) (F.gradient (cut U h n) x)) U :=
    continuousOn_const.mul (fun x hx =>
      ((P.valid x hx).smooth_cut (H.cutoff_smooth n).contDiffAt).continuousAt.continuousWithinAt)
  have hc : Continuous (fun x => (p:ℝ) * cut U h n x^2) :=
    continuous_const.mul ((H.cutoff_smooth n).continuous.pow 2)
  have hq : IntegrableOn (base M a) U μ := P.uniform.integrable ha ha
  apply ((hc.aestronglyMeasurable.mul hv.aestronglyMeasurable).sub
    ((hh.aestronglyMeasurable H.opened.measurableSet).mul hq.aestronglyMeasurable)).congr
  filter_upwards [ae_restrict_mem H.opened.measurableSet] with x hx
  exact (test_recover P hx _ _ _ _).symm

omit [Nonempty I] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem cut_converges (P : Patch F U M τ) (H : Defining U h) (he : 0 < ε)
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ F.co x) (ha : MemLp a 2 (μ.restrict U))
    (hv : IntegrableOn (variation F M d a) U μ)
    (hq : IntegrableOn (fun x => slope ε (h x) * base M a x) U μ) (p : ℕ) :
    Tendsto (fun n => ∫ x in U, F.testValue p (cut U h n) d (recover τ a) x ∂μ)
      atTop (𝓝 ((p:ℝ) * ∫ x in U, variation F M d a x ∂μ)) := by
  obtain ⟨C,hC,hb⟩ := cost_bound H he hf
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence _ (fun n => test_measurable P H ha hv n p)
    ((hv.norm.const_mul (p:ℝ)).add (hq.norm.const_mul C))
  · intro n
    filter_upwards [ae_restrict_mem H.opened.measurableSet] with x hx
    rw [test_recover P hx]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hu : |cut U h n x| ≤ 1 := by
        rw [(H.near n hx).eq_of_nhds,Function.comp_apply,abs_of_nonneg (profile_range _ _).1]
        exact (profile_range _ _).2
      rw [norm_mul,norm_mul,norm_pow,Real.norm_natCast,Real.norm_eq_abs (cut U h n x)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) hu)) (norm_nonneg _)
    rw [norm_mul,Real.norm_eq_abs (2*_)]
    change _ ≤ C * ‖_ * _‖
    rw [norm_mul,Real.norm_eq_abs (slope ε (h x)),abs_of_pos (slope_pos he (H.pos x hx)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb n x hx) (norm_nonneg _)
  filter_upwards [ae_restrict_mem H.opened.measurableSet] with x hx
  exact tendsto_const_nhds.congr' ((test_end P H hx p d a).mono fun _ he => he.symm)

theorem global_bound (P : Patch F U M τ) (H : Defining U h) (he : 0 < ε) (hp : 0 < p)
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ F.co x) (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ d x)
    (hb : ∀ x ∈ U, F.Barrier d x) (ha : MemLp a 2 (μ.restrict U))
    (hw : F.WeakLocal μ U p (recover τ a)) (hv : IntegrableOn (variation F M d a) U μ)
    (hq : IntegrableOn (fun x => slope ε (h x) * base M a x) U μ) :
    (∫ x in U, variation F M d a x ∂μ) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (Nat.cast_pos.mpr hp : (0:ℝ) < p)
  refine le_of_tendsto (cut_converges P H he hf ha hv hq p) (Eventually.of_forall fun n => ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=μ.restrict U)
    (fun _ hx => test_off F p (cut U h n) d (recover τ a) hx),
    Measure.restrict_restrict_of_subset (H.sub n)]
  exact weak_bound (H.compact_cut n) H.opened (H.sub n) P.valid
    (fun x hx => hd x (H.sub n hx)) (fun x hx => hb x (H.sub n hx))
    (H.cutoff_smooth n) Subset.rfl hw

end Minimum

end Bochner
end Paper
end
