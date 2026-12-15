module

public import Paper.Rate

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

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## Transferring a violation to large primes -/

open Scalar
variable {s : ℝ}

def ratioRoot (K L : Set X) (s : ℝ) (n : ℕ) :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    root n (ratio volume s (flat n K) (flat n L))

theorem ratioRoot_eq (K L : Set X) (s : ℝ) (N : ℕ) [NeZero N] :
    ratioRoot K L s N = root N (ratio volume s (flat N K) (flat N L)) :=
  dite_eq_right (NeZero.ne N)

def upper (K L : Set X) (s : ℝ) (n : ℕ) :=
  sectionRoot (K+L) n ^ s * sectionRoot (K ∩ L) n ^ (2-s) /
    ((coeff s^d / root n (coeff s^d)) * sectionRoot K n * sectionRoot L n)

def tiltRatio (K L : Set X) (s : ℝ) :=
  psi volume (K+L)^s * psi volume (K ∩ L)^(2-s) /
    (coeff s^d * psi volume K * psi volume L)

theorem root_pow_comm (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    root m (x^s) = root m x ^ s := by
  rw [root,root,← Real.rpow_mul hx,← Real.rpow_mul hx,mul_comm]

theorem coeff_root (m N : ℕ) [NeZero N] (hs : 1 < s) :
    root N (coeff s^(m*(N-1))) = coeff s^m / root N (coeff s^m) := by
  have hp := coeff_pos hs
  apply (eq_div_iff (root_pos N (pow_pos hp m)).ne').mpr
  rw [← root_mul N (by positivity) (by positivity),← pow_add,← Nat.mul_succ,
    show (N-1).succ = N by have := NeZero.pos N; omega,pow_mul,pow_root (NeZero.ne N) (pow_nonneg hp.le _)]

theorem below_upper (N : ℕ) [NeZero N] (hs : s ∈ Ioo (1:ℝ) 2)
    (hk : Window K) (hl : Window L) : ratioRoot K L s N ≤ upper K L s N := by
  have hp := coeff_pos hs.1
  have hV : volume.real (flat N K + flat N L) ≤ volume.real (flat N (K+L)) :=
    measureReal_mono (flat_sum N K L) (flat_window N (hk.add hl)).compact.measure_lt_top.ne
  have hP := (flat_window N hk).pos volume
  have hQ := (flat_window N hl).pos volume
  have hI := (flat_window N (hk.inter hl)).pos volume
  have h₁ := root_mono N measureReal_nonneg hV
  unfold upper
  simp only [ratioRoot_eq,ratio,rank,flat_inter,sectionRoot_eq]
  rw [show ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → root N (x/y) = root N x / root N y
    from fun _ _ h₁ h₂ => Real.div_rpow h₁ h₂ _]
  · rw [root_mul _ (Real.rpow_nonneg measureReal_nonneg _) (by positivity),
      root_pow_comm _ measureReal_nonneg,root_pow_comm _ hI.le,root_mul _ (by positivity) hQ.le,
      root_mul _ (by positivity) hP.le,coeff_root _ _ hs.1]
    have ho : 0 ≤ root N (volume.real (flat N K + flat N L)) :=
      Real.rpow_nonneg measureReal_nonneg _
    have ha := root_pos N hP
    have hb := root_pos N hQ
    have hc := root_pos N (pow_pos hp d)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ho h₁ (zero_lt_one.trans hs.1).le)
        (Real.rpow_nonneg (root_pos N hI).le _)) (by positivity)
  · exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (by positivity)
  positivity

variable [Nontrivial X]

theorem upper_limit (hs : 1 < s) (hk : Window K) (hl : Window L) :
    Tendsto (upper K L s) atTop (𝓝 (tiltRatio K L s)) := by
  have hp := coeff_pos hs
  have hc := pow_pos hp d
  have hK := psi_pos volume hk
  have hL := psi_pos volume hl
  have h₁ := (rate (hk.add hl)).rpow_const (p:=s)
    (Or.inl (psi_pos volume (hk.add hl)).ne')
  have h₂ := (rate (hk.inter hl)).rpow_const (p:=2-s)
    (Or.inl (psi_pos volume (hk.inter hl)).ne')
  have h₃ := (((tendsto_const_nhds (x:=coeff s^d)).div (constant_root hc)
    one_ne_zero).mul (rate hk)).mul (rate hl)
  unfold upper tiltRatio
  simpa only [div_one,Pi.div_def,Pi.mul_def] using (h₁.mul h₂).div h₃ (by positivity)

theorem ratio_limsup (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L) :
    limsup (ratioRoot K L s) atTop ≤ tiltRatio K L s := by
  have hv := upper_limit hs.1 hk hl
  rw [← hv.limsup_eq]
  apply limsup_le_limsup _ _ hv.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact below_upper n hs hk hl
  apply IsBoundedUnder.isCoboundedUnder_le
  apply isBoundedUnder_of_eventually_ge (a:=0)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [ratioRoot_eq]
  exact (root_pos n (ratio_pos volume hs.1 (flat_window n hk) (flat_window n hl))).le

theorem eventual_violation (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L)
    (h : ¬Fixed volume s K L) : ∀ᶠ n in atTop, ratioRoot K L s n < 1 := by
  have he : tiltRatio K L s < 1 := (div_lt_one
    (mul_pos (mul_pos (pow_pos (coeff_pos hs.1) _) (psi_pos volume hk))
      (psi_pos volume hl))).mpr (not_le.mp h)
  filter_upwards [(upper_limit hs.1 hk hl).eventually (gt_mem_nhds he),
    eventually_gt_atTop 0] with n hn hpos
  let : NeZero n := ⟨hpos.ne'⟩
  exact lt_of_le_of_lt (below_upper n hs hk hl) hn

theorem prime_violation (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L)
    (h : ¬Fixed volume s K L) :
    ∃ (n : ℕ) (_ : n.Prime) (_ : 5 ≤ n), ratioRoot K L s n < 1 := by
  obtain ⟨k,hk'⟩ := eventually_atTop.mp (eventual_violation hs hk hl h)
  obtain ⟨n,hn,hp⟩ := Nat.exists_infinite_primes (max 5 k)
  exact ⟨n,hp,(le_max_left _ _).trans hn,hk' n ((le_max_right _ _).trans hn)⟩

end SectionSpace

end Paper
end
