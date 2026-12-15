module

public import Paper.ParitySpaces
public import Paper.IncidencePair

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

/-! ## The kernel of the parity-changing incidence map -/

def Carried (K : Complex I) (f : Finset I → ℝ) := ∀ s ∉ K.faces, f s = 0

structure Harmonic (K : Complex I) (f : Finset I → ℝ) : Prop where
  carried : K.Carried f
  cocycle : ∀ s ∈ K.faces, up f s = 0
  cycle : ∀ s, lower f s = 0
  ne : f ≠ 0

omit [LinearOrder I] [Fintype I] in
theorem embed_carried (a : K.side k → ℝ) : K.Carried (K.embed k a) :=
  fun _ hs => K.embed_zero a (fun h => hs h.1)

theorem Carried.lower_zero (hf : K.Carried f) (hs : s ∉ K.faces) : lower f s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hh : insert i s ∉ K.faces := fun h => hs (K.closed (Finset.subset_insert _ _) h)
  simp [downAt,hf _ hh]

theorem orthogonal (f : Finset I → ℝ) : (∑ s, up f s * lower f s) = 0 := by
  have he := adjoint (LinearMap.mul ℝ ℝ) (up f) f
  simp only [up_up,map_zero,LinearMap.zero_apply,Finset.sum_const_zero] at he
  exact he.symm

theorem harmonic_of_sum (hf : K.Carried f) (hn : f ≠ 0)
    (h : ∀ s ∈ K.faces, up f s + lower f s = 0) : K.Harmonic f := by
  have hs : ∑ s, (lower f s)^2 = 0 := by
    rw [← neg_zero,← orthogonal f,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases he : s ∈ K.faces
    · rw [eq_neg_of_add_eq_zero_left (h s he),neg_mul,neg_neg,sq]
    simp [hf.lower_zero he]
  have hl (s) : lower f s = 0 := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (lower f s))).mp hs s (Finset.mem_univ _))
  exact ⟨hf,fun s hs => by simpa only [hl,add_zero] using h s hs,hl,hn⟩

theorem nontrivial (hk : k ≤ 1) (hn : Fintype.card (K.side (1-k)) < Fintype.card (K.side k)) :
    ∃ f, K.Harmonic f := by
  have hi : ¬Function.Injective (K.odd_map k) := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_pi] at hh
    exact hn.not_ge hh
  rw [Function.Injective] at hi
  push Not at hi
  obtain ⟨b,c,he,hne⟩ := hi
  let a := b-c
  have ha : K.odd_map k a = 0 := by unfold a; rw [map_sub,he,sub_self]
  have hf : K.embed k a ≠ 0 := by
    intro hh
    apply hne
    apply sub_eq_zero.mp
    funext s
    exact (K.embed_eq a s.property).symm.trans (congrFun hh s.val)
  refine ⟨_,harmonic_of_sum (embed_carried a) hf ?_⟩
  intro s hs
  by_cases hm : s.card % 2 = 1-k
  · exact congrFun ha ⟨s,hs,hm⟩
  have hu : up (K.embed k a) s = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · have h₁ := Finset.card_pos.mpr ⟨i,hi⟩
      have h₂ : s.erase i ∉ K.side k := fun hh => by
        have h₃ := hh.2
        rw [Finset.card_erase_of_mem hi] at h₃
        omega
      simp [upAt,K.embed_zero a h₂]
    simp [upAt,hi]
  rw [hu,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [downAt,hi]
  have h₂ : insert i s ∉ K.side k := fun hh => by
    have h₃ := hh.2
    rw [Finset.card_insert_of_notMem hi] at h₃
    omega
  simp [downAt,K.embed_zero a h₂]

end Complex

end Nerve

end Paper
end
