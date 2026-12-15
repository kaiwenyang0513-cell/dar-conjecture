module

public import Paper.ReducedWitness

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

namespace Complex
open scoped Classical
variable {K : Complex I} {k : ℕ} {f : Finset I → ℝ}

/-! ## The Euler obstruction for a free prime-order action on a finite complex -/

variable {N : ℕ} [NeZero N]

structure Motion (K : Complex I) (N : ℕ) [NeZero N] where
  act : ZMod N → Finset I → Finset I
  zero : ∀ s, act 0 s = s
  add : ∀ i j s, act (i+j) s = act i (act j s)
  card : ∀ i s, (act i s).card = s.card
  mem : ∀ i s, s ∈ K.faces → act i s ∈ K.faces
  fixed : ∀ s ∈ K.faces, (∀ i, act i s = s) → s = ∅

namespace Motion

variable (M : K.Motion N)
omit [Fintype I] [LinearOrder I]

def onSide (k : ℕ) (i : ZMod N) (s : K.side k) : K.side k :=
  ⟨M.act i s, M.mem i _ s.property.1,(congrArg (· % 2) (M.card i s)).trans s.property.2⟩

theorem still (s : K.side k) (h : ∀ i, M.onSide k i s = s) : s.val = ∅ :=
  M.fixed _ s.property.1 (fun i => congrArg Subtype.val (h i))

theorem only_empty :
    Nat.card {s : K.side 0 | ∀ i, M.onSide 0 i s = s} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · exact ⟨fun s t => Subtype.ext (Subtype.ext ((M.still _ s.property).trans
      (M.still _ t.property).symm))⟩
  refine ⟨⟨⟨∅,K.empty,rfl⟩,fun i => Subtype.ext ?_⟩⟩
  exact Finset.card_eq_zero.mp (M.card i ∅)

theorem no_odd :
    Nat.card {s : K.side 1 | ∀ i, M.onSide 1 i s = s} = 0 := by
  let : IsEmpty {s : K.side 1 | ∀ i, M.onSide 1 i s = s} := ⟨fun s => by
    have hp := s.val.property.2
    rw [M.still _ s.property] at hp
    simp at hp⟩
  simp

end Motion

theorem euler (hN : N.Prime) (M : K.Motion N) : ∃ p f, K.Witness p f := by
  have hh (k) := mod_card hN (M.onSide k)
    (fun s => Subtype.ext (M.zero _)) (fun i j s => Subtype.ext (M.add i j _))
  have he := hh 0
  have ho := hh 1
  rw [M.only_empty] at he
  rw [M.no_odd] at ho
  have ht : Fintype.card (K.side 0) ≠ Fintype.card (K.side 1) := by
    intro h
    rw [h] at he
    have hd := Nat.modEq_zero_iff_dvd.mp (he.symm.trans ho)
    exact hN.ne_one (Nat.dvd_one.mp hd)
  rcases lt_or_gt_of_ne ht with h|h
  · obtain ⟨f,hf⟩ := K.nontrivial (k:=1) le_rfl h
    exact hf.witness
  obtain ⟨f,hf⟩ := K.nontrivial (k:=0) zero_le_one h
  exact hf.witness

end Complex

end Nerve

end Paper
end
