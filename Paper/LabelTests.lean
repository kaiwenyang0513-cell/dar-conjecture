module

public import Paper.Labels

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

/-! ## Input and output roots with a common normal multiplier -/

open Side
variable {w : X → ℝ}

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem value_cont (s : ℝ) (o : Side) (m : ℕ) :
    Continuous (fun p : Family X m × X => value s o p.1 p.2) := by
  apply Continuous.finset_sup'_apply
  intro i _
  cases o <;> simp only [logValue,shift] <;> fun_prop

theorem root_cont (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    Continuous (rooted s j o F) := by
  apply Continuous.finset_sup'_apply
  intro i _
  simp only [logRoot,logValue]
  fun_prop

theorem log_affine (s : ℝ) (j : ℕ) (o : Side) (A : Atom X) (x y : X)
    {a b : ℝ} (h : a+b = 1) :
    logRoot s j o A (a • x+b • y) = a*logRoot s j o A x + b*logRoot s j o A y := by
  simp only [logRoot,logValue,map_add,map_smul,smul_eq_mul]
  rw [show b = 1-a from by linarith]
  ring

theorem root_convex (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    ConvexOn ℝ univ (rooted s j o F) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb he => ?_⟩
  apply Finset.sup'_le
  intro i hi
  rw [log_affine s j o (F i) x y he]
  exact (convexOn_exp.2 (mem_univ (logRoot s j o (F i) x)) (mem_univ (logRoot s j o (F i) y))
    ha hb he).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => exp (logRoot s j o (F k) x)) hi) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => exp (logRoot s j o (F k) y)) hi) hb))

def test (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (hc : Continuous w)
    (hn : ∀ u, 0 ≤ w u) : Test X where
  val u x := root (j+1) (w u) * rooted s j o F x
  cont := by
    have h : Continuous (fun u => root (j+1) (w u)) :=
      hc.rpow_const (fun _ => Or.inr (by positivity))
    exact (h.comp (continuous_subtype_val.comp continuous_fst)).mul ((root_cont s j o F).comp continuous_snd)
  convex u _ := (root_convex s j o F).smul (show 0 ≤ root (j+1) (w u) from Real.rpow_nonneg (hn u) _)
  sign u _ := Or.inl fun x => mul_nonneg (Real.rpow_nonneg (hn u) _) (rooted_pos s j o F x).le

theorem test_nonneg (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (hc : Continuous w)
    (hn : ∀ u, 0 ≤ w u) : (test s j o F hc hn).Nonneg :=
  fun u _ x => mul_nonneg (Real.rpow_nonneg (hn u) _) (rooted_pos s j o F x).le

theorem test_pow (hs : 1 < s) (j : ℕ) (o : Side) (F : Family X m) (hc : Continuous w)
    (hn : ∀ u, 0 ≤ w u) (u x : X) :
    test s j o F hc hn u x ^ (j+1) = w u * (base s j o * value s o F x) := by
  change (root (j+1) (w u) * rooted s j o F x) ^ (j+1) = _
  rw [mul_pow,root_pow (Nat.succ_ne_zero _) (hn _),root_power hs]

theorem compatible (hs : 1 < s) (j : ℕ) (F : Family X m) (hc : Continuous w)
    (hn : ∀ u, 0 ≤ w u) :
    Test.Compatible K L (test s j left F hc hn) (test s j right F hc hn) (test s j total F hc hn) := by
  intro u _ x _ y _
  simp only [test,← mul_add]
  exact mul_le_mul_of_nonneg_left (root_le hs j F x y) (Real.rpow_nonneg (hn _) _)

end

theorem projected [Nontrivial X] {p q l : ℝ} {O : Set X}
    (h : ProjectionInequality p q l j K L O) (hs : 1 < s) (F : Family X m) (hc : Continuous w)
    (hn : ∀ u, 0 ≤ w u) :
    surface volume (K+L) (fun u x => w u * (base s j total * value s total F x)) +
      l * surface volume K (fun u => O.indicator (fun x => w u * (base s j left * value s left F x))) ≤
    1/p * surface volume K (fun u x => w u * (base s j left * value s left F x)) +
      1/q * surface volume L (fun u x => w u * (base s j right * value s right F x)) := by
  have hi := h _ _ _ (test_nonneg _ _ _ F hc hn) (test_nonneg _ _ _ F hc hn)
    (test_nonneg _ _ _ F hc hn) (compatible hs j F hc hn)
  simpa only [test_pow hs] using hi

end Label

end Paper
end
