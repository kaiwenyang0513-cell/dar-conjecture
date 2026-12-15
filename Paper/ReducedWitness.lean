module

public import Paper.ParityKernel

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

/-! ## A single degree in the reduced complex -/

structure Witness (K : Complex I) (p : ℕ) (f : Finset I → ℝ) : Prop extends K.Harmonic f where
  degree : ∀ s, s.card ≠ p+1 → f s = 0

theorem Harmonic.positive_degree (hf : K.Harmonic f) : f ∅ = 0 := by
  obtain ⟨i,hi⟩ := K.vertex
  have h := hf.cocycle _ hi
  simpa [up,upAt,sign] using h

theorem Harmonic.cut (hf : K.Harmonic f) (n : ℕ) (s : Finset I)
    (hs : f s ≠ 0) (hc : s.card = n+1) :
    K.Witness n (fun t => if t.card = n+1 then f t else 0) := by
  constructor
  · constructor
    · intro t ht
      simp [hf.carried _ ht]
    · intro t ht
      by_cases h : t.card-1 = n+1
      · refine Eq.trans ?_ (hf.cocycle t ht)
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ t
        · simp [upAt,hi,Finset.card_erase_of_mem hi,h]
        simp [upAt,hi]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ t
      · simp [upAt,hi,Finset.card_erase_of_mem hi,h]
      simp [upAt,hi]
    · intro t
      by_cases h : t.card = n
      · refine Eq.trans ?_ (hf.cycle t)
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ t
        · simp [downAt,hi]
        simp [downAt,hi,Finset.card_insert_of_notMem hi,h]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ t
      · simp [downAt,hi]
      simp [downAt,hi,Finset.card_insert_of_notMem hi,h]
    · intro he
      exact hs (by simpa [hc] using congrFun he s)
  intro t ht
  simp [ht]

theorem Harmonic.witness (hf : K.Harmonic f) : ∃ p g, K.Witness p g := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hf.ne
  have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    rintro rfl;exact hs hf.positive_degree)
  exact ⟨s.card-1,_,hf.cut _ s hs (by have := Finset.card_pos.mpr hn;omega)⟩

theorem Witness.nonzero_sum (hf : K.Witness p f) : 0 < ∑ s, (f s)^2 := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hf.ne
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨s,Finset.mem_univ s,sq_pos_of_ne_zero hs⟩

end Complex

end Nerve

end Paper
end
