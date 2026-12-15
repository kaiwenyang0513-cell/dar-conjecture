module

public import Paper.Symmetry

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

namespace Nerve
variable {I E F G : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {s t : Finset I} {i j : I} {p n : ℕ}

/-! ## Oriented incidence numbers for the augmented complex of a finite cover -/

omit [Fintype I]

def sign (i : I) (s : Finset I) : ℝ := (-1:ℝ) ^ ((s.filter (· < i)).card)

theorem sign_sq (i : I) (s : Finset I) : sign i s * sign i s = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem sign_erase (h : i ≤ j) (s : Finset I) : sign i (s.erase j) = sign i s := by
  have hh : (s.erase j).filter (· < i) = s.filter (· < i) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun hx => ⟨hx.1.2,hx.2⟩,fun hx => ⟨⟨(hx.2.trans_le h).ne,hx.1⟩,hx.2⟩⟩
  rw [sign,sign,hh]

theorem sign_insert (h : i ≤ j) (s : Finset I) : sign i (insert j s) = sign i s := by
  simp [sign,Finset.filter_insert,not_lt.mpr h]

theorem sign_neg (h : i < j) (hi : i ∉ s) : sign j (insert i s) = -sign j s := by
  simp [sign,Finset.filter_insert,h,Finset.card_insert_of_notMem
    (show i ∉ s.filter (· < j) from fun h => hi (Finset.mem_filter.mp h).1),pow_succ]

theorem sign_remove (h : i < j) (hi : i ∈ s) : sign j (s.erase i) = -sign j s := by
  have hh := sign_neg h (Finset.notMem_erase i s)
  rw [Finset.insert_erase hi] at hh
  rw [hh,neg_neg]

def upAt (i : I) (f : Finset I → E) (s : Finset I) :=
  if i ∈ s then sign i s • f (s.erase i) else 0

def downAt (i : I) (f : Finset I → E) (s : Finset I) :=
  if i ∈ s then 0 else sign i s • f (insert i s)

theorem twice (i : I) (f : Finset I → E) (s : Finset I) :
    upAt i (upAt i f) s = 0 := by
  simp [upAt]

theorem anti_pair (h : i < j) (f : Finset I → E) (s : Finset I) :
    upAt i (upAt j f) s + upAt j (upAt i f) s = 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · have he : (s.erase i).erase j = (s.erase j).erase i := Finset.erase_right_comm
    simp [upAt,hi,hj,h.ne,h.ne',sign_remove h hi,sign_erase h.le,
      smul_smul,he,mul_comm (sign i s)]
  all_goals simp [upAt,hi,hj,h.ne,h.ne']

theorem anti (i j : I) (f : Finset I → E) (s : Finset I) :
    upAt i (upAt j f) s + upAt j (upAt i f) s = 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact anti_pair h f s
  · rw [twice,add_zero]
  rw [add_comm]
  exact anti_pair h f s

end Nerve

end Paper
end
