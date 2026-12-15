module

public import Paper.NerveCarriers
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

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

/-! ## A smooth partition of unity near a prescribed compact part of the cover -/

open scoped ContDiff

structure Partition (A : Caps X I) (W : Set X) where
  ρ : I → X → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ρ i)
  sub : ∀ i x, ρ i x ≠ 0 → x ∈ ball (A.c i) A.r
  total : ∀ x ∈ W, ∑ i, ρ i x = 1

omit [LinearOrder I] [Fintype I] [Nonempty I] in
theorem cut {U : Set X} (hu : IsOpen U) :
    ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, f x ≠ 0 ↔ x ∈ U := by
  obtain ⟨f,he,hh,hb⟩ := hu.exists_contDiff_support_eq (n:=⊤)
  exact ⟨f,hh,fun x => (hb (mem_range_self x)).1,fun x => Iff.of_eq (congrArg (x ∈ ·) he)⟩

omit [LinearOrder I] [Nonempty I] in
theorem partition {S : Set X} (hs : IsCompact S) (hu : S ⊆ A.space) :
    ∃ W : Set X, IsOpen W ∧ S ⊆ W ∧ W ⊆ A.space ∧ Nonempty (A.Partition W) := by
  obtain ⟨K,hk,hi,hK⟩ := exists_compact_between hs A.open_space hu
  choose f hf h₀ he using fun i => cut (isOpen_ball (x:=A.c i) (ε:=A.r))
  obtain ⟨g,hg,hg₀,he'⟩ := cut hk.isClosed.isOpen_compl
  let L := fun x => g x + ∑ i, f i x
  have hc : ContDiff ℝ ∞ L := hg.add (ContDiff.sum fun i _ => hf i)
  have hl (x) : 0 < L x := by
    by_cases hx : x ∈ K
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hK hx)
      exact add_pos_of_nonneg_of_pos (hg₀ _) (Finset.sum_pos' (fun j _ => h₀ j x)
        ⟨i,Finset.mem_univ _,(h₀ i x).lt_of_ne ((he i x).mpr hi).symm⟩)
    exact add_pos_of_pos_of_nonneg ((hg₀ x).lt_of_ne ((he' x).mpr hx).symm)
      (Finset.sum_nonneg fun i _ => h₀ i x)
  refine ⟨interior K,isOpen_interior,hi,interior_subset.trans hK,
    ⟨fun i x => f i x / L x,fun i => (hf i).div hc (fun x => (hl x).ne'),?_,?_⟩⟩
  · intro i x h
    apply (he i x).mp
    intro heq
    exact h (by rw [heq,zero_div])
  intro x hx
  have hz : g x = 0 := by
    by_contra h
    exact (he' x).mp h (interior_subset hx)
  rw [← Finset.sum_div]
  exact (div_eq_one_iff_eq (hl x).ne').mpr (by simp [L,hz])

end Caps

end Nerve

end Paper
end
