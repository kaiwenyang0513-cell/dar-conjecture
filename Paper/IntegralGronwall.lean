module

public import Paper.LineAverages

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

/-! ## The integral zero-initial-value argument -/

variable {f : ℝ → ℝ} {C : ℝ}

theorem short_zero (hf : IntegrableOn f (Ioc (0:ℝ) 1)) (hp : ∀ x, 0 ≤ f x) (hc : 0 ≤ C)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      f s ≤ C * ∫ x in Ioc (0:ℝ) s, f x)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hd : (t-s)*C < 1)
    (hz : (∫ x in Ioc (0:ℝ) s, f x) = 0) : (∫ x in Ioc (0:ℝ) t, f x) = 0 := by
  let F := ∫ x in Ioc (0:ℝ) t, f x
  have h₁ := hf.mono_set (Ioc_subset_Ioc le_rfl (hst.trans ht))
  have h₂ := hf.mono_set (Ioc_subset_Ioc hs ht)
  have h₃ := hf.mono_set (Ioc_subset_Ioc le_rfl ht)
  have he : F = ∫ x in Ioc s t, f x := by
    unfold F
    rw [← Ioc_union_Ioc_eq_Ioc hs hst,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc h₁ h₂,hz,zero_add]
  have hu : F ≤ (t-s)*C*F := by
    have hi : IntegrableOn (fun _ => C*F) (Ioc s t) volume := (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hh : f ≤ᵐ[volume.restrict (Ioc s t)] (fun _ => C*F) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        hb.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc hs ht)))] with y hy hy'
      exact hy'.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set h₃
        (Eventually.of_forall hp) (Eventually.of_forall fun _ hx => Ioc_subset_Ioc le_rfl hy.2 hx)) hc)
    have hl := integral_mono_ae h₂ hi hh
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul,← mul_assoc] at hl
    exact he.le.trans hl
  have hn : 0 ≤ F := integral_nonneg hp
  exact hn.antisymm' (le_of_not_gt (fun h => hu.not_gt (mul_lt_of_lt_one_left h hd)))

theorem gronwall_zero (hf : IntegrableOn f (Ioc (0:ℝ) 1)) (hp : ∀ x, 0 ≤ f x) (hc : 0 ≤ C)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      f s ≤ C * ∫ x in Ioc (0:ℝ) s, f x) :
    (∫ x in Ioc (0:ℝ) 1, f x) = 0 := by
  let r := 1/(C+1)
  have hr : 0 < r := by unfold r; positivity
  have hh : r*C < 1 := by
    rw [show r = 1/(C+1) from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have h (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (he : t ≤ n*r) :
      (∫ x in Ioc (0:ℝ) t, f x) = 0 := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at he
      simp [Ioc_eq_empty_of_le he]
    | succ n ih =>
      by_cases hl : t ≤ n*r
      · exact ih t ht hl
      have hs : 0 ≤ (n:ℝ)*r := by positivity
      have hst := (not_le.mp hl).le
      refine short_zero hf hp hc hb hs hst ht.2 ?_
        (ih _ ⟨hs,hst.trans ht.2⟩ le_rfl)
      rw [Nat.cast_succ,add_mul,one_mul] at he
      exact (mul_le_mul_of_nonneg_right (by linarith : t-n*r ≤ r) hc).trans_lt hh
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  exact h n 1 (right_mem_Icc.mpr zero_le_one) ((div_lt_iff₀ hr).mp hn).le

end Sweep
end Paper
end
