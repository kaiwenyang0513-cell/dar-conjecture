module

public import Paper.Body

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

section Numeric

variable {m : ℕ} {a b x y : ℝ}

theorem root_pos (m : ℕ) (hx : 0 < x) : 0 < root m x :=
  Real.rpow_pos_of_pos hx _

theorem root_mono (m : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) : root m x ≤ root m y :=
  Real.rpow_le_rpow hx hy (by positivity)

theorem root_strict (hm : m ≠ 0) (hx : 0 ≤ x) (hy : x < y) : root m x < root m y :=
  Real.rpow_lt_rpow hx hy (by positivity)

theorem root_pow (hm : m ≠ 0) (hx : 0 ≤ x) : root m x ^ m = x :=
  Real.rpow_inv_natCast_pow hx hm

theorem pow_root (hm : m ≠ 0) (hx : 0 ≤ x) : root m (x^m) = x :=
  Real.pow_rpow_inv_natCast hx hm

theorem root_mul (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    root m (x*y) = root m x * root m y := Real.mul_rpow hx hy

theorem rhs_expand (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    rhs m a b x = root m x + root m a * root m b / root m x := by
  rw [rhs,root,root,root,root,Real.div_rpow (mul_nonneg ha.le hb.le) hx.le,
    Real.mul_rpow ha.le hb.le]

/-- The exact gain (1.5). -/
theorem rhs_gain (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    rhs m a b x - root m a - root m b =
      (root m a-root m x) * (root m b-root m x) / root m x := by
  have h := root_pos m hx
  rw [rhs_expand m ha hb hx]
  field_simp
  ring

theorem rhs_strict (hm : m ≠ 0) (hx : 0 < x) (hxy : x < y) (ha : y ≤ a) (hb : y ≤ b) :
    rhs m a b y < rhs m a b x := by
  have hy := hx.trans hxy
  have hA := hy.trans_le ha
  have hB := hy.trans_le hb
  have hp := root_pos m hx
  have hq := root_pos m hy
  have ht := root_strict hm hx.le hxy
  have hu := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ht.trans_le (root_mono m hy.le ha))
    (root_mono m hy.le hb) hp.le (root_pos m hB)
  rw [rhs_expand m hA hB hy,rhs_expand m hA hB hx]
  field_simp
  nlinarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu)]

theorem rhs_anti (hm : m ≠ 0) (hx : 0 < x) (hxy : x ≤ y) (ha : y ≤ a) (hb : y ≤ b) :
    rhs m a b y ≤ rhs m a b x := by
  rcases hxy.eq_or_lt with rfl|ht
  · exact le_rfl
  · exact (rhs_strict hm hx ht ha hb).le

end Numeric

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem double_subset (K L : Set X) : (2:ℝ) • (K ∩ L) ⊆ K+L := by
  rintro x ⟨y,hy,rfl⟩
  change (2:ℝ) • y ∈ K+L
  rw [two_smul]
  exact add_mem_add hy.1 hy.2

end Paper
end
