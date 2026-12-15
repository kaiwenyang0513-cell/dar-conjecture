module

public import Paper.Energy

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

/-! ## Scaling the sum to volume one and excluding collapse -/

open Scalar
variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}

theorem ratio_scale (K L : Set X) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ratio volume s (a • K) (a • L) = ratio volume s K L := by
  have hp := pow_pos ha d
  rw [ratio,ratio,← smul_add_sets,← smul_set_inter₀ ha.ne']
  simp only [scaled_volume volume _ ha.le,Real.mul_rpow hp.le measureReal_nonneg]
  have h : (a^d)^s*(a^d)^(2-s) = (a^d)^2 := by
    rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_two]
  rw [mul_mul_mul_comm,h,show coeff s^d * (a^d * volume.real K) * (a^d * volume.real L) =
      (a^d)^2 * (coeff s^d * volume.real K * volume.real L) by ring,
    mul_div_mul_left _ _ (pow_pos hp 2).ne']

theorem Candidate.smul (h : Candidate U K L) {a : ℝ} (ha : 0 < a) :
    Candidate U (a • K) (a • L) :=
  ⟨(h.windows.1.smul ha).toSolid,(h.windows.2.smul ha).toSolid,h.invL.smul a,h.invR.smul a⟩

theorem Candidate.normalize (hd : d ≠ 0) (h : Candidate U K L) (s : ℝ) :
    ∃ P Q : Set X, Candidate U P Q ∧ volume.real (P+Q) = 1 ∧
      ratio volume s P Q = ratio volume s K L := by
  have hp := (h.windows.1.add h.windows.2).pos volume
  have ha := root_pos d (inv_pos.mpr hp)
  refine ⟨_,_,h.smul ha,?_,ratio_scale K L s ha⟩
  rw [← smul_add_sets,scaled_volume volume _ ha.le,root_pow hd (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']

theorem Candidate.subsets (h : Candidate U K L) : K ⊆ K+L ∧ L ⊆ K+L := by
  exact ⟨fun x hx => ⟨x,hx,0,interior_subset h.windows.2.zero,add_zero x⟩,
    fun y hy => ⟨0,interior_subset h.windows.1.zero,y,hy,zero_add y⟩⟩

theorem power_cost {A B V M C : ℝ} (s : ℝ)
    (ha : 0 < A) (hb : 0 < B) (hv : 0 < V) (hm : 0 < M) (hc : 0 < C)
    (he : A*B ≤ V*M) :
    (V/M)^(s-1) ≤ C * (V^s * M^(2-s) / (C*A*B)) := by
  have h₁ : (V/M)^(s-1) * (V*M) = V^s * M^(2-s) := by
    rw [Real.div_rpow hv.le hm.le,Real.rpow_sub_one hv.ne',Real.rpow_sub_one hm.ne',
      Real.rpow_sub hm,Real.rpow_two]
    field_simp
  rw [show C * (V^s * M^(2-s) / (C*A*B)) = V^s * M^(2-s) / (A*B) by field_simp,
    le_div_iff₀ (mul_pos ha hb)]
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (by positivity) _)).trans_eq h₁

theorem Candidate.coercive (hd : d ≠ 0) (h : Candidate U K L) (hs : 1 < s) :
    (volume.real (K+L) / volume.real (K ∩ L))^(s-1) ≤ coeff s^d * ratio volume s K L :=
  power_cost s (h.left.pos volume) (h.right.pos volume)
    ((h.windows.1.add h.windows.2).pos volume) ((h.windows.1.inter h.windows.2).pos volume)
      (pow_pos (coeff_pos hs) _) (Energy.invariant hd h)

def floorVol (m : ℕ) (s : ℝ) := coeff s ^ (-(m:ℝ)/(s-1))

theorem floorVol_pos (m : ℕ) (hs : 1 < s) : 0 < floorVol m s :=
  Real.rpow_pos_of_pos (coeff_pos hs) _

theorem Candidate.lower (hd : d ≠ 0) (h : Candidate U K L) (hs : 1 < s)
    (hv : volume.real (K+L) = 1) (hr : ratio volume s K L < 1) :
    floorVol d s ≤ volume.real (K ∩ L) := by
  have hp := coeff_pos hs
  have hm := (h.windows.1.inter h.windows.2).pos volume
  have he := (h.coercive hd hs).trans (mul_le_of_le_one_right (pow_pos hp d).le hr.le)
  rw [hv,one_div,Real.inv_rpow hm.le] at he
  apply (Real.rpow_le_rpow_iff (floorVol_pos _ hs).le hm.le (sub_pos.mpr hs)).mp
  rw [floorVol,← Real.rpow_mul hp.le,div_mul_cancel₀ _ (sub_pos.mpr hs).ne',
    Real.rpow_neg hp.le,Real.rpow_natCast]
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
    (inv_pos.mpr (Real.rpow_pos_of_pos hm _)) he

theorem Candidate.bounds (hd : d ≠ 0) (h : Candidate U K L) (hs : 1 < s)
    (hv : volume.real (K+L) = 1) (hr : ratio volume s K L < 1) :
    floorVol d s ≤ volume.real (K ∩ L) ∧
    volume.real K ∈ Icc (volume.real (K ∩ L)) 1 ∧
    volume.real L ∈ Icc (volume.real (K ∩ L)) 1 := by
  have hsub := h.subsets
  have hc := (h.left.compact.add h.right.compact).measure_lt_top (μ:=volume)
  exact ⟨h.lower hd hs hv hr,
    ⟨measureReal_mono inter_subset_left h.left.compact.measure_lt_top.ne,
      (measureReal_mono hsub.1 hc.ne).trans_eq hv⟩,
    ⟨measureReal_mono inter_subset_right h.right.compact.measure_lt_top.ne,
      (measureReal_mono hsub.2 hc.ne).trans_eq hv⟩⟩

end Paper
end
