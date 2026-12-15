module

public import Paper.Attainment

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

/-! ## Non-containment and the coefficients in the projection inequality -/

open Scalar
variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}

theorem ordinary_bm (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0)
    (hk : Solid K) (hl : Solid L) :
    root d (μ.real K) + root d (μ.real L) ≤ root d (μ.real (K+L)) := by
  have h := Brunn.compact_bm μ hd zero_lt_one zero_lt_one hk.compact hl.compact hk.ne hl.ne
  rw [one_mul,one_mul,image_mix,one_smul,one_smul] at h
  exact h

theorem Extremal.strict_overlap (h : Extremal U s K L) :
    volume.real (K ∩ L) < volume.real K ∧ volume.real (K ∩ L) < volume.real L := by
  have hd : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) h.dim)
  have ht := violation volume hd h.exponent h.windows.1 h.windows.2 h.below
  have he := (ordinary_bm volume hd h.left h.right).trans_lt ht
  have hz := rhs_gain d (h.left.pos volume) (h.right.pos volume)
    ((h.windows.1.inter h.windows.2).pos volume)
  have h₁ := measureReal_mono (μ:=volume) (inter_subset_left (s:=K) (t:=L))
    h.left.compact.measure_lt_top.ne
  have h₂ := measureReal_mono (μ:=volume) (inter_subset_right (s:=K) (t:=L))
    h.right.compact.measure_lt_top.ne
  refine ⟨h₁.lt_of_ne ?_,h₂.lt_of_ne ?_⟩
  · intro heq
    rw [heq] at he hz
    rw [sub_self,zero_mul,zero_div] at hz
    linarith
  intro heq
  rw [heq] at he hz
  rw [sub_self,mul_zero,zero_div] at hz
  linarith

theorem Extremal.no_translate (h : Extremal U s K L) (x : X) :
    ¬ (x +ᵥ K) ⊆ L ∧ ¬ (x +ᵥ L) ⊆ K := by
  have hd : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) h.dim)
  have hb (y : X) : volume.real (K ∩ (y +ᵥ L)) ≤ volume.real (K ∩ L) := by
    rw [← h.toCandidate.maximal hd]
    exact (aligned_max volume h.left h.right).2.2.2 ⟨y,rfl⟩
  obtain ⟨hk,hl⟩ := h.strict_overlap
  constructor
  · intro hx
    have hm := hb (-x)
    have hs : K ⊆ -x +ᵥ L := by
      simpa only [vadd_vadd,neg_add_cancel,zero_vadd] using vadd_set_mono (a:=-x) hx
    rw [inter_eq_self_of_subset_left hs] at hm
    exact hk.not_ge hm
  intro hx
  have hm := hb x
  rw [inter_eq_self_of_subset_right hx,vol_translate] at hm
  exact hl.not_ge hm

def p₀ (s : ℝ) (K L : Set X) := s * volume.real K / volume.real (K+L)
def q₀ (s : ℝ) (K L : Set X) := s * volume.real L / volume.real (K+L)
def L₀ (s : ℝ) (K L : Set X) := (2-s) * volume.real (K+L) / (s * volume.real (K ∩ L))

theorem pos_coefficients (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L) :
    0 < p₀ s K L ∧ 0 < q₀ s K L ∧ 0 < L₀ s K L := by
  have hv := (hk.add hl).pos volume
  have hm := (hk.inter hl).pos volume
  have hp := zero_lt_one.trans hs.1
  exact ⟨div_pos (mul_pos hp (hk.pos volume)) hv,div_pos (mul_pos hp (hl.pos volume)) hv,
    div_pos (mul_pos (sub_pos.mpr hs.2) hv) (mul_pos hp hm)⟩

theorem ratio_identity (hd : d ≠ 0) (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L) :
    coeff s^(d-1) * p₀ s K L * q₀ s K L * L₀ s K L^(2-s) /
      ((2-s)^(2-s)*(s-1)^(s-1)) = (ratio volume s K L)⁻¹ := by
  have hv := (hk.add hl).pos volume
  have hm := (hk.inter hl).pos volume
  have hp := zero_lt_one.trans hs.1
  have hc := sub_pos.mpr hs.2
  have hr := sub_pos.mpr hs.1
  have he : coeff s^d = coeff s^(d-1) * (s^s/(s-1)^(s-1)) := by
    rw [← show coeff s = s^s/(s-1)^(s-1) from rfl,← pow_succ,Nat.sub_one_add_one hd]
  rw [p₀,q₀,L₀,ratio,he,Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hc.le hv.le,Real.mul_rpow hp.le hm.le,Real.rpow_sub hv,Real.rpow_two,
    Real.rpow_sub hp,Real.rpow_two,inv_div]
  field_simp

theorem Extremal.parameters (h : Extremal U s K L) :
    1 < coeff s^(d-1) * p₀ s K L * q₀ s K L * L₀ s K L^(2-s) /
      ((2-s)^(2-s)*(s-1)^(s-1)) := by
  rw [ratio_identity (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) h.dim))
    h.exponent h.windows.1 h.windows.2]
  exact one_lt_inv₀ (ratio_pos volume h.exponent.1 h.windows.1 h.windows.2) |>.mpr h.below

end Paper
end
