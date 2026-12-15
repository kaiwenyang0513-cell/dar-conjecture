module

public import Paper.CechPairing
public import Paper.CechConstants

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

namespace DeRham

/-- A smooth closed representative and a compactly carried reduced cycle
with strictly positive pairing. Exact forms, and constants in degree
zero, have zero pairing. -/
def Detected (p : ℕ) (S W : Set X) : Prop :=
  ∃ (a : Smooth X p) (T : Current X p),
    ClosedOn a W ∧ T.Cycle ∧ T.BoundedOn S ∧ 0 < T a

end DeRham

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

/-! ## An explicit de Rham class from the Euler obstruction -/

namespace Partition
variable {A} (P : A.Partition W)
include P

theorem descend (hc : A.core ⊆ W) (hw : IsOpen W) (ht : A.Supported (n+1) T)
    (ha : A.LocalCycle W a) (hd : ∀ s, exterior (a s) = 0) (he : 0 < ∑ s, T s (a s))
    (hp : k+n = p) : Detected p A.core W := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at hp
    subst p
    exact ⟨P.shrink a ∅,lower T ∅,P.closed ha hw hd,ht.cycle _,ht.terminal,
      he.trans_eq (P.pair_last hc ht ha)⟩
  | succ n ih =>
    exact ih ht.advance (P.next ha hw hd) (fun s => DeRham.twice (P.shrink a s))
      (he.trans_eq (P.pair_next hc ht ha)) (by omega)

end Partition

theorem detect {S : Set X} (hs : IsCompact S) (hi : S ⊆ A.space)
    {f : Finset I → ℝ} (h : A.complex.Witness p f) :
    ∃ W, IsOpen W ∧ S ⊆ W ∧ A.core ⊆ W ∧ Detected p A.core W := by
  obtain ⟨W,hw,hk,_,⟨P⟩⟩ := A.partition (hs.union A.compact) (union_subset hi A.sub_space)
  have hc := (subset_union_right (s:=S) (t:=A.core)).trans hk
  refine ⟨W,hw,subset_union_left.trans hk,hc,?_⟩
  exact P.descend hc hw (A.supported h) (A.start h W) (fun s => closed_constants _)
    (A.pair_pos h) (zero_add p)

theorem equivariant {S : Set X} (hs : IsCompact S) (hi : S ⊆ A.space)
    (U : Rotation X N) (e : ZMod N → I ↪ I)
    (he : ∀ g i, A.c (e g i) = U.move g (A.c i)) :
    ∃ p W, IsOpen W ∧ S ⊆ W ∧ A.core ⊆ W ∧ Detected p A.core W := by
  obtain ⟨p,f,h⟩ := A.witness U e he
  exact ⟨p,A.detect hs hi h⟩

end Caps

end Nerve

end Paper
end
