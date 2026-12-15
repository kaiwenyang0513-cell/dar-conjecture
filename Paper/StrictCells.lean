module

public import Paper.Cancellation

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

/-! ## Strict cells of a finite maximum of affine functions -/

def cell (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (i : ι) : Set E :=
  {x | ∀ j, j ≠ i → L j x + a j < L i x + a i}

theorem pairwise (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) :
    Set.univ.PairwiseDisjoint (cell L a) := by
  intro i _ j _ h
  exact Set.disjoint_left.mpr fun _ hx hy => (hx j h.symm).not_ge (hy i h).le

theorem convex (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (i : ι) : Convex ℝ (cell L a i) := by
  intro x hx y hy r s hr hs hrs j hj
  have h : ∀ z ∈ cell L a i, (L j - L i) z < a i - a j := by
    intro z hz
    rw [_root_.sub_apply]
    linarith only [hz j hj]
  have ht := convex_halfSpace_lt (L j - L i).isLinear (a i-a j) (h x hx) (h y hy) hr hs hrs
  change (L j - L i) _ < _ at ht
  rw [_root_.sub_apply] at ht
  linarith

theorem isOpen_cell [Finite ι] (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (i : ι) :
    IsOpen (cell L a i) := by
  unfold cell
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)

theorem add (hx : x ∈ cell L a i) (hy : y ∈ cell L b i) : x+y ∈ cell L (a+b) i := by
  intro j hj
  rw [map_add,map_add,Pi.add_apply,Pi.add_apply]
  linarith only [hx j hj,hy j hj]

theorem combine (hx : x ∈ cell L a i) (hy : y ∈ cell L b i) (hr : 0 < r) (hs : 0 < s) :
    r • x+s • y ∈ cell L (r • a+s • b) i := by
  intro j hj
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left (hx j hj) hr,mul_lt_mul_of_pos_left (hy j hj) hs]

variable [Fintype ι] [Nonempty ι]

/-- A scaled exponential of the maximum. The four choices of intercept
are kept separate so that the same lemmas work for all transported cells. -/
def peak (r : ℝ) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (x : E) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => exp (r*(L i x+a i))

theorem peak_ge (r : ℝ) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (x : E) (i : ι) :
    exp (r*(L i x+a i)) ≤ peak r L a x :=
  Finset.le_sup' (fun j => exp (r*(L j x+a j))) (Finset.mem_univ i)

theorem peak_pos (r : ℝ) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (x : E) :
    0 < peak r L a x := (exp_pos _).trans_le (peak_ge r L a x (Classical.arbitrary ι))

theorem at_peak (hr : 0 < r) (hx : x ∈ cell L a i) :
    peak r L a x = exp (r*(L i x+a i)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) (peak_ge _ _ _ _ _)
  by_cases h : j = i
  · rw [h]
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx _ h).le hr.le)

theorem log_at_peak (hr : 0 < r) (hx : x ∈ cell L a i) :
    log (peak r L a x) = r*(L i x+a i) := by rw [at_peak hr hx,log_exp]

theorem peak_cont (r : ℝ) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) :
    Continuous (peak r L a) := by
  unfold peak
  apply Continuous.finset_sup'_apply
  intro i _
  fun_prop

theorem label_bound (hs : s ∈ Ioo (1:ℝ) 2) (hx : x ∈ cell L a i) (hy : y ∈ cell L b i)
    (z : E) :
    Growth.balance s 0 (peak 1 L a x) (peak (s-1) L b y)
      (peak ((s-1)/s) L (a+b) (x+y)) (peak 1 L a z) ≤ (2-s)*L i (x-z) := by
  have hr := sub_pos.mpr hs.1
  have ht := zero_lt_one.trans hs.1
  have he := log_le_log (exp_pos _) (peak_ge 1 L a z i)
  rw [log_exp,one_mul] at he
  rw [Growth.balance,log_at_peak zero_lt_one hx,log_at_peak hr hy,
    log_at_peak (div_pos hr ht) (add hx hy),map_add,Pi.add_apply,map_sub,
    ← mul_assoc s,mul_div_cancel₀ _ ht.ne',Nat.cast_zero]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs.2.le)]

end Cells
end Paper
end
