module

public import Paper.LevelShift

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

namespace Cuts
variable {r₁ r₂ : ℝ}

/-! ## Recovering the support and the one-dimensional distribution -/

theorem ordinate_full (hd : Solid D) (hu : u ≠ 0) :
    ordinate D u t = size D ↔ ht D u ≤ t := by
  refine ⟨fun he => ?_,fun h => by rw [ordinate,full hd h];rfl⟩
  by_contra! hn
  have hz := zero_level hd (neg_ne_zero.mpr hu)
  rw [neg_neg] at hz
  obtain ⟨x,hx,hx'⟩ := hd.attains u
  have hi : (below D (-u) (-ht D u)).Nonempty :=
    ⟨x,hx,show ⟪-u,x⟫ ≤ -ht D u by rw [inner_neg_left,hx']⟩
  have hp := increase hd hi (hz.trans_lt (size_pos hd)) (neg_lt_neg hn)
  rw [hz] at hp
  have hh := complement hd hu t
  rw [← ordinate_pow,he,size,root_pow Module.finrank_pos.ne' measureReal_nonneg] at hh
  have h₀ : volume.real (below D (-u) (-t)) = 0 := by linarith only [hh]
  rw [ordinate,h₀,root,Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))] at hp
  exact lt_irrefl _ hp

omit [Nontrivial X] in
theorem ordinate_nonneg (D : Set X) (u : X) (t : ℝ) : 0 ≤ ordinate D u t :=
  Real.rpow_nonneg measureReal_nonneg _

theorem level_ext {p q v : ℝ} (hp : p ∈ Icc 0 v) (hq : q ∈ Icc 0 v)
    (he : ∀ r ∈ Ioo 0 v, r ≤ p ↔ r ≤ q) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · obtain ⟨r,hr,hr'⟩ := exists_between h
    exact ((not_le.mpr hr) ((he _ ⟨hp.1.trans_lt hr,hr'.trans_le hq.2⟩).mpr hr'.le)).elim
  · exact h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  exact ((not_le.mpr hr) ((he _ ⟨hq.1.trans_lt hr,hr'.trans_le hp.2⟩).mp hr'.le)).elim

theorem MidCase.distribution (h : MidCase K L D) (hu : u ≠ 0) :
    ∃ c : ℝ, ht K u = ht L u + c ∧ ∀ t, volume.real (below K u t) =
      volume.real (below L u (t-c)) := by
  obtain ⟨c,hc⟩ := h.difference hu
  have hh (t) : ordinate K u t = ordinate L u (t-c) := by
    refine level_ext (v:=size K) ⟨ordinate_nonneg _ _ _,ordinate_le h.left _ _⟩
      ⟨ordinate_nonneg _ _ _,(ordinate_le h.right _ _).trans_eq h.sizes.1.symm⟩ ?_
    intro r hr
    rw [← level_le h.left hu hr,← level_le h.right hu
      (show r ∈ Ioo 0 (size L) by rwa [← h.sizes.1]),hc r hr,le_sub_iff_add_le]
  have hi (t : ℝ) : ht K u ≤ t ↔ ht L u + c ≤ t := by
    rw [← ordinate_full h.left hu,hh,h.sizes.1,ordinate_full h.right hu,le_sub_iff_add_le]
  refine ⟨c,((hi _).mpr le_rfl).antisymm ((hi _).mp le_rfl),fun t => ?_⟩
  rw [← ordinate_pow,← ordinate_pow,hh]

end Cuts

end Area

end Paper
end
