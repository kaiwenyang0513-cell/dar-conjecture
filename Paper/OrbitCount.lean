module

public import Paper.Symmetry
public import Mathlib.GroupTheory.PGroup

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

/-! ## Orbit counts for a prime-order action -/

variable {N : ℕ} [NeZero N]

theorem mod_card (hN : N.Prime) {J : Type*} [Fintype J] (a : ZMod N → J → J)
    (hz : ∀ x, a 0 x = x) (ha : ∀ i j x, a (i+j) x = a i (a j x)) :
    Fintype.card J ≡ Nat.card {x : J | ∀ i, a i x = x} [MOD N] := by
  let G := Multiplicative (ZMod N)
  let : MulAction G J := { smul := fun g x => a g.toAdd x
                           one_smul := hz
                           mul_smul := fun g k => ha g.toAdd k.toAdd }
  let : Fact N.Prime := ⟨hN⟩
  have hp : IsPGroup N G := by
    apply IsPGroup.of_card_dvd_pow (n:=1)
    change Nat.card (Multiplicative (ZMod N)) ∣ _
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod N) ≃ ZMod N),
      Nat.card_eq_fintype_card,ZMod.card,pow_one]
  have hh := hp.card_modEq_card_fixedPoints J
  rw [Nat.card_eq_fintype_card] at hh
  exact hh

end Nerve

end Paper
end
