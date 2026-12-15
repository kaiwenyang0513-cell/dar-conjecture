module

public import Paper.Isotropy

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

/-! ## Coercivity and the quadratic tangent at an arbitrary tilt -/

namespace Laplace
open Metric

theorem integrate_twice {f g h : ℝ → ℝ} {κ : ℝ}
    (h₁ : ∀ t, HasDerivAt f (g t) t) (h₂ : ∀ t, HasDerivAt g (h t) t)
    (hle : ∀ t, κ ≤ h t) : f 0 + g 0 + κ/2 ≤ f 1 := by
  let F := fun t => f t - g 0 * t - (κ/2)*(t*t)
  let G := fun t => g t - κ*t
  have hg (t : ℝ) : HasDerivAt G (h t-κ) t := by
    simpa only [mul_one] using! (h₂ t).sub ((hasDerivAt_id' t).const_mul κ)
  have hmono := monotone_of_hasDerivAt_nonneg hg (fun t => sub_nonneg.mpr (hle t))
  have hf (t : ℝ) : HasDerivAt F (G t - g 0) t := by
    have hi := hasDerivAt_id' t
    convert ((h₁ t).sub (hi.const_mul (g 0))).sub ((hi.mul hi).const_mul (κ/2)) using 1
    unfold G
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hf t).deriv]
    have he := hmono (show 0 ≤ t from interior_subset ht)
    exact sub_nonneg.mpr (by simpa [G] using he)
  have h' := hm (mem_Ici.mpr le_rfl : (0:ℝ) ∈ Ici 0) (mem_Ici.mpr zero_le_one) zero_le_one
  unfold F at h'
  linarith

def Strong (μ : Measure X) (D : Set X) (κ : ℝ) : Prop :=
  ∀ a v : X, κ*‖v‖^2 ≤ ⟪v,hess μ D a v⟫

variable {κ : ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem line (a v : X) (t : ℝ) : HasDerivAt (fun u : ℝ => a+u • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a

theorem tangent (hd : IsCompact D) (h : Strong μ D κ) (a v : X) :
    Tilt.mass μ D a + ⟪grad μ D a,v⟫ + (κ/2)*‖v‖^2 ≤ Tilt.mass μ D (a+v) := by
  let F := fun t : ℝ => a+t • v
  have h₁ (t : ℝ) : HasDerivAt (fun t => Tilt.mass μ D (F t)) ⟪grad μ D (F t),v⟫ t :=
    (gradient μ hd _).comp_hasDerivAt t (line a v t)
  have h₂ (t : ℝ) : HasDerivAt (fun t => ⟪grad μ D (F t),v⟫) ⟪v,hess μ D (F t) v⟫ t := by
    have hi : HasDerivAt (fun t => grad μ D (F t)) (hess μ D (F t) v) t :=
      (hessian μ hd _).comp_hasDerivAt t (line a v t)
    rw [show (fun t : ℝ => ⟪grad μ D (F t),v⟫) = fun t => ⟪v,grad μ D (F t)⟫
      from funext fun _ => real_inner_comm _ _]
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hi
  have he := integrate_twice h₁ h₂ (κ:=κ*‖v‖^2) (fun t => h _ _)
  simp only [F,zero_smul,add_zero,one_smul] at he
  linarith only [he]

theorem error (hd : IsCompact D) (h : Strong μ D κ) (hκ : 0 < κ) (a : X) :
    0 ≤ Tilt.mass μ D a - psi μ D ∧
    Tilt.mass μ D a - psi μ D ≤ ‖grad μ D a‖^2/(2*κ) := by
  refine ⟨sub_nonneg.mpr (le_tilt _ _ _),?_⟩
  apply sub_le_comm.mp
  apply le_ciInf
  intro b
  apply sub_le_comm.mpr
  let v := b - a
  have h₁ := tangent hd h a v
  rw [show a+v = b by unfold v;abel] at h₁
  change Tilt.mass μ D a - Tilt.mass μ D b ≤ _
  have hi := (abs_le.mp (abs_real_inner_le_norm (grad μ D a) v)).1
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hκ.le,mul_le_mul_of_nonneg_left hi hκ.le,
    sq_nonneg (‖grad μ D a‖-κ*‖v‖)]

theorem uniform_strong [Nontrivial X] (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ K : Set X, IsCompact K → D ⊆ K → Strong μ K κ := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hd.zero)
  obtain ⟨κ,hκ,_,he⟩ := curvature μ (half_pos hr)
  exact ⟨κ,hκ,fun K hk hs => he K hk ((closedBall_subset_ball (half_lt_self hr)).trans (hh.trans hs))⟩

theorem strict_convex [Nontrivial X] (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D) :
    StrictConvexOn ℝ univ (Tilt.mass μ D) := by
  obtain ⟨κ,hκ,h⟩ := uniform_strong μ hd
  have h₀ := h _ hd.compact Subset.rfl
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  let z := a • x + b • y
  have hx := tangent hd.compact h₀ z (x-z)
  have hy := tangent hd.compact h₀ z (y-z)
  rw [add_sub_cancel] at hx hy
  have he : a • (x-z) + b • (y-z) = (0:X) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    exact sub_self z
  have hi := congrArg (fun w => ⟪grad μ D z,w⟫) he
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at hi
  have hpos : 0 < a * (κ/2*‖x-z‖^2) + b * (κ/2*‖y-z‖^2) := by
    by_cases hn : x = z
    · have hn' : y-z ≠ 0 := sub_ne_zero.mpr (by rw [← hn];exact hxy.symm)
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    have hn' := sub_ne_zero.mpr hn
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  change Tilt.mass μ D z < a*Tilt.mass μ D x+b*Tilt.mass μ D y
  linarith only [mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hy hb.le,
    hi,hpos,congrArg (fun c => c*Tilt.mass μ D z) hab]

end Laplace

end Paper
end
