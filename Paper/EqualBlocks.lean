module

public import Paper.Cylinder
public import Paper.EqualScore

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open WithLp

/-! ## Equality survives adjoining the two intervals -/

theorem interval_value (hs : 1 < s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a = (s-1)*b) :
    (a+b)^s * a^(2-s) = coeff s*a*b := by
  rw [← (first hs ha hb).2.mpr he,mul_right_comm _ b, mul_assoc (coeff s),
    ← rpow_add ha,show s-1+(2-s) = 1 by ring,rpow_one]

theorem Pair.blocks (h : Pair s K L) :
    Pair s (block K (s-1)) (block L 1) := by
  have hr := h.parameter.1
  have hp := zero_lt_one.trans h.exponent.1
  have hi := interval_value h.exponent.1 (show 0 < 2*(s-1) by positivity)
    (show (0:ℝ) < 2*1 by norm_num) (by ring)
  refine ⟨block_window h.left hr,block_window h.right zero_lt_one,h.exponent,?_⟩
  rw [block_add K L hr zero_lt_one,block_inter K L h.parameter.2.le,
    block_psi h.sum (add_pos hr zero_lt_one),block_psi h.inter hr,
    block_psi h.left hr,block_psi h.right zero_lt_one,tower_dim,pow_succ,
    mul_rpow (Tilt.nonneg _ _) (by positivity),mul_rpow (Tilt.nonneg _ _) (by positivity),
    mul_add (2:ℝ) (s-1),mul_mul_mul_comm,h.exact_value,hi]
  ring

def thin (D : Set X) (r : ℝ) (f : X → ℝ) (t : ℝ) : Set (Tower X) :=
  {p | p.fst ∈ D ∧ |p.snd| ≤ r*(1-t*f p.fst)}

section
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem thin_zero (D : Set X) (r : ℝ) (f : X → ℝ) : thin D r f 0 = block D r := by
  simp only [thin,block,zero_mul,sub_zero,mul_one]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem thin_subset (hr : 0 < r) (ht : 0 ≤ t) (hf : ∀ x ∈ D, 0 ≤ f x) :
    thin D r f t ⊆ block D r := by
  intro x hx
  exact ⟨hx.1,hx.2.trans (mul_le_of_le_one_right hr.le
    (sub_le_self _ (mul_nonneg ht (hf _ hx.1))))⟩

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem thin_inter (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) (hf : ∀ x ∈ K, 0 ≤ f x)
    (L : Set X) : thin K r f t ∩ block L 1 = thin (K ∩ L) r f t := by
  ext x
  constructor
  · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩
  intro h
  have hm : x ∈ thin K r f t := ⟨h.1.1,h.2⟩
  exact ⟨hm,h.1.2,((thin_subset hr.1 ht hf hm).2).trans hr.2.le⟩

end

end Equality

end Paper
end
