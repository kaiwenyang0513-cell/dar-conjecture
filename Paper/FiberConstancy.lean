module

public import Paper.FiberDomain

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Chords
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {x y z v : E} {f g : E → ℝ≥0∞} {s t δ : ℝ}

open Sweep Compound Matrix
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {T : ℝ}
    {J : Type*} [LinearOrder J] [Fintype J] {e : OrthonormalBasis J ℝ Y} {p : ℕ}
    {β : Y → Idx J p → ℝ} {k : ℕ → ℕ} {W : Y → ℝ≥0∞} {F : E → Y}

/-! ## Almost everywhere constancy on a convex fiber -/

namespace Fiber
variable (h : Fiber K L T U F) (H : Estimates e K L T β k W)
include h H

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem equal (hx : x ∈ U) (hy : y ∈ U) (hx' : W (F x) ≠ ⊤) (hy' : W (F y) ≠ ⊤)
    (ht : trace (W ∘ F) x (y-x) ≠ ⊤) :
    Sweep.sharp e K L β (F x) = Sweep.sharp e K L β (F y) := by
  obtain ⟨δ,hδ⟩ := h.line hx hy
  have he : along (F x) (F y-F x) 1 = F y := by simp [along]
  have hh : Sample e K L T β k W (F x) (F y-F x) δ := by
    refine ⟨H,hδ,hx',by rw [he]; exact hy',?_⟩
    refine Ne.symm (Ne.trans_eq (Ne.symm ht) ?_)
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht'
    exact congrArg W (h.affine _ hx _ hy t (h.convex.add_smul_sub_mem hx hy
      (Ioc_subset_Icc_self ht')))
  exact hh.sharp_eq.trans (congrArg (Sweep.sharp e K L β) he)

theorem constant (hF : Measurable F)
    (hi : ∀ S : Set E, IsCompact S → S ⊆ U → (∫⁻ z in S, W (F z) ∂μ) ≠ ⊤) :
    ∃ b, ∀ᵐ x ∂μ.restrict U,
      Sweep.sharp e K L β (F x) = b ∧ tensor e K L p (F x) *ᵥ b = β (F x) := by
  by_cases hz : μ.restrict U = 0
  · exact ⟨0,by simp [hz]⟩
  have : NeZero (μ.restrict U) := ⟨hz⟩
  have ht := local_pairs h.opened h.convex (H.measurable.comp hF) hi
  obtain ⟨x,hx,hx',hh⟩ := ((ae_restrict_mem h.opened.measurableSet).and ht).exists
  refine ⟨Sweep.sharp e K L β (F x),?_⟩
  filter_upwards [ae_restrict_mem h.opened.measurableSet,hh] with y hy hh'
  have he := h.equal H hx hy hx' hh'.1 hh'.2
  rw [he]
  exact ⟨rfl,(H.sharp_at (h.inside hy) hh'.1).1⟩

end Fiber

end Chords
end Paper
end
