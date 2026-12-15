module

public import Paper.NerveCurrents
public import Paper.CechDifferentiation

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

open Metric
variable [Nonempty I] {N : ℕ} [NeZero N] {U : Rotation X N} {x y : X} {r : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

namespace Caps
variable (A : Caps X I)

open DeRham
open scoped ContDiff
variable {W : Set X} {a : Finset I → Smooth X k}
    {T : Finset I → Current X k}

/-! ## Descent preserves the pairing at every step -/

namespace Partition
variable {A} (P : A.Partition W)

omit [FiniteDimensional ℝ X] in
theorem same (hc : A.core ⊆ W) (ht : A.Supported (n+1) T) (ha : A.LocalCycle W a) :
    (∑ s, T s (a s)) = ∑ s, lower T s (P.shrink a s) := by
  rw [← adjoint_forms]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [ht.degree ∅ (by simp)]
    rfl
  apply (ht.bound s).congr
  exact fun x hx => (P.contract ha (hc (A.cell_core hs hx)) (A.cell_region s hx)).symm

theorem pair_next (hc : A.core ⊆ W) (ht : A.Supported (n+2) T) (ha : A.LocalCycle W a) :
    (∑ s, T s (a s)) = ∑ s, A.advance T s (raise (P.shrink a) s) := by
  rw [P.same hc ht ha]
  exact Finset.sum_congr rfl fun s _ => (ht.boundary _ _).symm

omit [FiniteDimensional ℝ X] in
theorem pair_last (hc : A.core ⊆ W) (ht : A.Supported 1 T) (ha : A.LocalCycle W a) :
    (∑ s, T s (a s)) = lower T ∅ (P.shrink a ∅) := by
  rw [P.same hc (n:=0) ht ha]
  apply Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)
  intro s _ hs
  rw [ht.grade _ (by simpa using hs)]
  rfl

end Partition

end Caps

end Nerve

end Paper
end
