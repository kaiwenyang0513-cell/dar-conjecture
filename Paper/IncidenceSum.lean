module

public import Paper.Incidence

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

/-! ## Coboundary, boundary and contractions at a vertex -/

def up (f : Finset I → E) (s : Finset I) := ∑ i, upAt i f s
def lower (f : Finset I → E) (s : Finset I) := ∑ i, downAt i f s

omit [Fintype I] in
theorem mixed (i j : I) (f : Finset I → E) (s : Finset I) :
    upAt i (downAt j f) s + downAt j (upAt i f) s = if i = j then f s else 0 := by
  rcases eq_or_ne i j with rfl|h
  · by_cases hi : i ∈ s
    · simp [upAt,downAt,hi,sign_erase le_rfl,Finset.insert_erase hi,smul_smul,sign_sq]
    simp [upAt,downAt,hi,sign_insert le_rfl,Finset.erase_insert hi,smul_smul,sign_sq]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [upAt,downAt,hi,hj,h,h.symm]
    rcases lt_or_gt_of_ne h with h'|h'
    · simp [upAt,downAt,hi,hj,h,h.symm,Finset.erase_insert_of_ne h.symm,
        sign_remove h' hi,sign_insert h'.le,smul_smul,mul_comm (sign i s)]
    simp [upAt,downAt,hi,hj,h,h.symm,Finset.erase_insert_of_ne h.symm,
      sign_neg h' hj,sign_erase h'.le,smul_smul,mul_comm (sign i s)]
  simp [upAt,downAt,hi,h]

theorem up_up (f : Finset I → E) (s : Finset I) : up (up f) s = 0 := by
  have he (i) : upAt i (up f) s = ∑ j, upAt i (upAt j f) s := by
    by_cases h : i ∈ s <;> simp [upAt,h,up,Finset.smul_sum]
  rw [up]
  simp_rw [he]
  apply (show ∀ z : E, z + z = 0 → z = 0 from fun z h => by
    have hh : (2:ℝ) • z = 0 := by rw [two_smul,h]
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero)
  conv_lhs => arg 2;rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib,anti,Finset.sum_const_zero]

theorem contract_vertex (i : I) (f : Finset I → E) (s : Finset I) :
    up (downAt i f) s + downAt i (up f) s = f s := by
  have he : downAt i (up f) s = ∑ j, downAt i (upAt j f) s := by
    by_cases h : i ∈ s <;> simp [downAt,h,up,Finset.smul_sum]
  rw [he,up,← Finset.sum_add_distrib]
  simp [mixed]

theorem map_up (L : E →ₗ[ℝ] F) (f : Finset I → E) (s : Finset I) :
    L (up f s) = up (fun t => L (f t)) s := by
  simp only [up,map_sum,upAt,apply_ite,map_smul,map_zero]

theorem map_lower (L : E →ₗ[ℝ] F) (f : Finset I → E) (s : Finset I) :
    L (lower f s) = lower (fun t => L (f t)) s := by
  simp only [lower,map_sum,downAt,apply_ite,map_smul,map_zero]

end Nerve

end Paper
end
