module

public import Paper.CurrentPairing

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

/-! ## Dual descent along the convex carriers -/

structure Supported (n : ℕ) (T : Finset I → Current X k) : Prop where
  degree : ∀ s, s.card ≠ n → T s = 0
  off : ∀ s ∉ A.complex.faces, T s = 0
  bound : ∀ s, (T s).BoundedOn (A.cell s)
  cycle : ∀ s, (lower T s).Cycle

namespace Supported
variable {A} {m : ℕ}
omit [FiniteDimensional ℝ X]

theorem grade (h : A.Supported (m+1) T) (s : Finset I) (hs : s.card ≠ m) :
    lower T s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [downAt,hi]
  have hh : (insert i s).card ≠ m+1 := by rwa [Finset.card_insert_of_notMem hi,Nat.succ_ne_succ_iff]
  simp [downAt,hi,h.degree _ hh]

theorem outside (h : A.Supported n T) (s : Finset I) (hs : s ∉ A.complex.faces) :
    lower T s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hh : insert i s ∉ A.complex.faces :=
    fun ht => hs (A.complex.closed (Finset.subset_insert _ _) ht)
  simp [downAt,h.off _ hh]

theorem carrier (h : A.Supported n T) (s : Finset I) :
    (lower T s).BoundedOn (A.cell s) :=
  bound_lower fun i _ => (h.bound _).mono (A.cell_mono (Finset.subset_insert i s))

theorem terminal (h : A.Supported 1 T) :
    (lower T ∅).BoundedOn A.core := by
  apply bound_lower
  intro i _
  exact (h.bound _).mono (A.cell_core (Finset.insert_nonempty _ _))

end Supported

def advance (T : Finset I → Current X k) (s : Finset I) :=
  Current.fill (A.node s) (lower T s)

namespace Supported
variable {A}

theorem boundary (h : A.Supported n T) (s : Finset I) (a : Smooth X k) :
    A.advance T s (exterior a) = lower T s a := Current.fill_boundary (h.cycle _) _ _

theorem advance (h : A.Supported (n+2) T) : A.Supported (n+1) (A.advance T) := by
  constructor
  · intro s hs
    rw [Caps.advance,h.grade s hs,Current.fill_zero]
  · intro s hs
    rw [Caps.advance,h.outside s hs,Current.fill_zero]
  · intro s
    by_cases hz : s.card = n+1
    · by_cases hh : s ∈ A.complex.faces
      · have hn : s.Nonempty := Finset.card_pos.mp (by omega)
        exact Current.fill_bound (h.carrier _) (A.cell_compact _) (A.cell_convex _) (A.node_cell hh hn)
      rw [Caps.advance,h.outside s hh,Current.fill_zero]
      exact Current.zero _
    rw [Caps.advance,h.grade s hz,Current.fill_zero]
    exact Current.zero _
  exact next_cycle h.boundary

end Supported

end Caps

end Nerve

end Paper
end
