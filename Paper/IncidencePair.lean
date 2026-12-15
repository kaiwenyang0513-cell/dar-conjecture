module

public import Paper.IncidenceSum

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

/-! ## Cancellation of the boundary of a boundary, and the incidence pairing -/

omit [Fintype I] in
theorem reduce_pair (h : i < j) (f : Finset I → E) (s : Finset I) :
    downAt i (downAt j f) s + downAt j (downAt i f) s = 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  all_goals simp [downAt,hi,hj,h.ne,h.ne']
  simp [sign_neg h hi,sign_insert h.le,smul_smul,Finset.insert_comm i j,
    mul_comm (sign i s)]

omit [Fintype I] in
theorem lower_anti (i j : I) (f : Finset I → E) (s : Finset I) :
    downAt i (downAt j f) s + downAt j (downAt i f) s = 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact reduce_pair h f s
  · simp [downAt]
  rw [add_comm]
  exact reduce_pair h f s

theorem lower_lower (f : Finset I → E) (s : Finset I) : lower (lower f) s = 0 := by
  have he (i) : downAt i (lower f) s = ∑ j, downAt i (downAt j f) s := by
    by_cases h : i ∈ s <;> simp [downAt,h,lower,Finset.smul_sum]
  rw [lower]
  simp_rw [he]
  apply (show ∀ z : E, z + z = 0 → z = 0 from fun z h => by
    have hh : (2:ℝ) • z = 0 := by rw [two_smul,h]
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero)
  conv_lhs => arg 2;rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib,lower_anti,Finset.sum_const_zero]

def switch (i : I) (s : Finset I) := if i ∈ s then s.erase i else insert i s

omit [Fintype I] in
theorem switch_twice (i : I) : Function.Involutive (switch i) := by
  intro s
  by_cases h : i ∈ s <;> simp [switch,h]

theorem adjoint (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : Finset I → E) (g : Finset I → F) :
    (∑ s, B (up f s) (g s)) = ∑ s, B (f s) (lower g s) := by
  simp only [up,lower,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun s i => B (f s) (downAt i g s))]
  apply Finset.sum_congr rfl
  intro i _
  let e := (switch_twice i).toPerm
  rw [← Equiv.sum_comp e (fun s => B (f s) (downAt i g s))]
  apply Finset.sum_congr rfl
  intro s _
  change B (upAt i f s) _ = B (f (switch i s)) (downAt i g (switch i s))
  by_cases h : i ∈ s <;> simp [upAt,downAt,switch,h,sign_erase le_rfl]

end Nerve

end Paper
end
