module

public import Paper.ExhaustedBochner

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Barrier
open Bochner Real
open scoped ContDiff
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {c : ℝ}

/-! ## A one-sided integral limit including finiteness at the endpoint -/

theorem lower_limit {a : ℕ → X → ℝ}
    (hi : ∀ n, Integrable (a n) μ) (h₀ : ∀ n, ∀ᵐ x ∂μ, 0 ≤ a n x)
    (hb : ∀ n, ∫ x, a n x ∂μ ≤ c)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable) ht
  have hp : 0 ≤ᵐ[μ] f := by
    filter_upwards [ht,ae_all_iff.mpr h₀] with x hx hp
    exact ge_of_tendsto hx (Eventually.of_forall hp)
  have hc : 0 ≤ c := (integral_nonneg_of_ae (h₀ 0)).trans (hb 0)
  let k := fun n x => ENNReal.ofReal (a n x)
  have hk (n : ℕ) : AEMeasurable (k n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal c := by
    calc
      _ = ∫⁻ x, liminf (fun n => k n x) atTop ∂μ := lintegral_congr_ae
        (ht.mono fun x hx => (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' hk
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hw => by
        obtain ⟨n,hn⟩ := hw.exists
        have he := ofReal_integral_eq_lintegral_ofReal (hi n) (h₀ n)
        exact hn.trans (he.symm.le.trans (ENNReal.ofReal_le_ofReal (hb n)))
  have hl : Integrable f μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal hp).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hl hp,ENNReal.ofReal_le_ofReal_iff hc] at hle
  exact ⟨hl,hle⟩

theorem upper_limit {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a : ι → X → ℝ} (hg : Integrable g μ)
    (hi : ∀ᶠ i in l, Integrable (a i) μ ∧ c ≤ ∫ x, a i x ∂μ ∧ ∀ᵐ x ∂μ, a i x ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => a i x) l (𝓝 (f x))) :
    Integrable f μ ∧ c ≤ ∫ x, f x ∂μ := by
  obtain ⟨u,hu,he⟩ := exists_seq_forall_of_frequently hi.frequently
  have h₁ := lower_limit (a:=fun n x => g x - a (u n) x) (f:=fun x => g x - f x)
    (c:=(∫ x, g x ∂μ) - c) (μ:=μ)
    (fun n => hg.sub (he n).1)
    (fun n => (he n).2.2.mono fun _ hx => sub_nonneg.mpr hx)
    (fun n => by
      rw [integral_sub hg (he n).1]
      exact sub_le_sub_left (he n).2.1 _)
    (ht.mono fun _ hx => tendsto_const_nhds.sub (hx.comp hu))
  have hf : Integrable f μ := by
    have hs : Integrable (g - (g - f)) μ := hg.sub h₁.1
    simpa using hs
  have hh := h₁.2
  rw [integral_sub hg hf] at hh
  exact ⟨hf,by linarith⟩

end Barrier
end Paper
end
