module

public import Paper.BoundaryMoment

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
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {q : X → ℝ} {R : X → Op I}

/-! ## Removing the cutoff in the transport term -/

theorem variation_error (H : Defining U h) (he : 0 < ε)
    (hM : Uniform (μ.restrict U) M) (hr : ContinuousOn R (closure U)) (a : X → Total I) :
    ∃ D : ℝ, ∀ᵐ x ∂μ.restrict U, ∀ n : ℕ,
      ‖deriv (profile n) (h x) * base R a x‖ ≤ D * ‖moment ε h M a x‖ := by
  obtain ⟨C,hC,hb⟩ := profile_rate
  obtain ⟨c,hc,h₀⟩ := hM.positive
  have hh : ContinuousOn h (closure U) :=
    fun x hx => (H.regular x hx).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := H.compact.exists_bound_of_continuousOn (hh.smul hr)
  let D := (Fintype.card (Finset I):ℝ)
  have hp : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨C*D*|A|/(2*ε*c),?_⟩
  filter_upwards [h₀,ae_restrict_mem H.opened.measurableSet] with x hx hu n
  have hs := H.pos x hu
  have ht : ‖h x * base R a x‖ ≤ D*|A| * ‖a x‖^2 := by
    have hu' : h x * base R a x = base (h • R) a x := by
      change h x * (a x ⬝ᵥ R x (a x)) = a x ⬝ᵥ (h x • R x) (a x)
      rw [_root_.smul_apply,dotProduct_smul,smul_eq_mul]
    rw [hu']
    exact (base_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hA x (subset_closure hu)).trans (le_abs_self A)) hp)
      (sq_nonneg _))
  have hm : c*‖a x‖^2 ≤ base M a x := hx _
  have hn : 0 ≤ base M a x := (by positivity : 0 ≤ c*‖a x‖^2).trans hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  calc
    _ = ‖h x * deriv (profile n) (h x)‖ * ‖h x * base R a x‖ := by
      simp only [norm_mul,Real.norm_eq_abs (h x),abs_of_pos hs]
      ring
    _ ≤ C * (D*|A| * ‖a x‖^2) := mul_le_mul (hb _ _) ht (norm_nonneg _) hC.le
    _ ≤ C * (D*|A| * (base M a x / c)) := by
      gcongr
      exact (le_div_iff₀' hc).mpr hm
    _ = _ := by
      rw [moment,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (slope_pos he hs).le hn)]
      unfold Paper.Barrier.slope
      field_simp

theorem variation_limit (H : Defining U h) (he : 0 < ε)
    (hM : Uniform (μ.restrict U) M) (hr : ContinuousOn R (closure U))
    (hm : IntegrableOn (moment ε h M a) U μ) (hd : IntegrableOn d U μ)
    {r : ℕ → X → ℝ} (hi : ∀ n, IntegrableOn (r n) U μ)
    (heq : ∀ n x, x ∈ U → r n x = cut U h n x * d x +
      deriv (profile n) (h x) * base R a x) :
    Tendsto (fun n => ∫ x in U, r n x ∂μ) atTop (𝓝 (∫ x in U, d x ∂μ)) := by
  obtain ⟨D,hD⟩ := variation_error H he hM hr a
  apply tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable)
    (hd.norm.add (hm.norm.const_mul D))
  · intro n
    filter_upwards [hD,ae_restrict_mem H.opened.measurableSet] with x hx hu
    rw [heq _ _ hu]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hx n))
    rw [norm_mul,Real.norm_eq_abs (cut U h n x),(H.near n hu).eq_of_nhds,
      Function.comp_apply,abs_of_nonneg (profile_range _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (profile_range _ _).2
  filter_upwards [ae_restrict_mem H.opened.measurableSet] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [profile_end (H.pos _ hx),H.eventually_one hx] with n hn he'
  rw [heq _ _ hx,he'.eq_of_nhds,hn.deriv_eq,deriv_const',zero_mul,one_mul,add_zero]

end Minimum

end Bochner
end Paper
end
