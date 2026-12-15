module

public import Paper.PatchDensity

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

/-! ## Simultaneous normalization of all open cells -/

def tilted (f : E → ℝ) (r : ℝ) (L : ι → E →L[ℝ] ℝ) [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (x : E) := f x * peak r L a x

def normalized (S : Set E) [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) (x : E) :=
  f x / (∫ z in S, f z ∂μ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Patch.tilt [Fintype ι] [Nonempty ι] (h : Patch S f)
    (r : ℝ) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) :
    Patch S (tilted f r L a) := h.times (peak_cont r L a) (peak_pos _ _ _)

theorem Patch.normalize (h : Patch S f) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Patch S (normalized S μ f) := h.divide (h.total_pos μ)

theorem Patch.unit_mass (h : Patch S f) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∫ x in S, normalized S μ f x ∂μ = 1 := by
  unfold normalized
  rw [integral_div,div_self (h.total_pos μ).ne']

namespace Partition

variable (P : Partition μ J φ η m)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem source (hf : Patch J f) (i : Fin (m+1)) : Patch (P.part i) f :=
  hf.cut (P.open_part i) (P.convex_part i) (P.nonempty i) ((P.sub i).trans inter_subset_left)

theorem match_target (hf : Patch J f) (hg : Patch F g) (hr : 0 < r) :
    ∃ a : Fin (m+1) → ℝ, ∀ i,
      let Y := F ∩ cell P.L a i
      let G := tilted g r P.L a
      Patch Y (normalized F μ G) ∧
      (∫ x in P.part i, normalized J μ f x ∂μ) = ∫ x in Y, normalized F μ G x ∂μ := by
  let T := normalized J μ f
  let w i := ∫ x in P.part i, T x ∂μ
  have ht : Patch J T := hf.normalize μ
  have hp (i) : 0 < w i := (P.source ht i).total_pos μ
  have hw : ∑ i, w i = 1 := (P.sum_integrals hf.open_set.measurableSet
    (ht.integrable μ)).trans (hf.unit_mass μ)
  have hi := hg.law_integrable μ (peak_cont r P.L 0) (peak_pos _ _ _)
  have hc (a) : ∀ᵐ x ∂Patch.law μ F g, ∃ i, x ∈ cell P.L a i :=
    (withDensity_absolutelyContinuous _ _).ae_le (cover_on μ P.injective a F)
  obtain ⟨a,ha⟩ := match_masses hr (hg.law_ne μ) hi hc hp hw
  refine ⟨a,fun i => ?_⟩
  let Y := F ∩ cell P.L a i
  let G := tilted g r P.L a
  have h₁ := hg.tilt r P.L a
  have h₂ : 0 < ∫ x in F, G x ∂μ := h₁.total_pos μ
  have he := ha i
  rw [hg.law_set μ (isOpen_cell _ _ _).measurableSet,mass,hg.law_int] at he
  change ∫ x in Y, G x ∂μ = w i*(∫ x in F, G x ∂μ) at he
  have hn : Y.Nonempty := by
    by_contra he'
    rw [not_nonempty_iff_eq_empty.mp he',setIntegral_empty] at he
    exact (mul_pos (hp i) h₂).ne he
  refine ⟨(h₁.normalize μ).cut (hg.open_set.inter (isOpen_cell _ _ _))
    (hg.convex.inter (Cells.convex _ _ _)) hn inter_subset_left,?_⟩
  change w i = ∫ x in Y, G x / (∫ z in F, G z ∂μ) ∂μ
  rw [integral_div,he,mul_div_cancel_right₀ _ h₂.ne']

end Partition

end Cells
end Paper
end
