module

public import Paper.TriangularStep
public import Paper.LinearJacobian

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set E} {f g h : E → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## Transfer of the simultaneous substitution by a linear chart -/

open Coordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : E ≃L[ℝ] W)

theorem patch_image (hs : Patch S f) : Patch (e '' S) (f ∘ e.symm) := by
  obtain ⟨B,hB⟩ := hs.bound
  have he : MapsTo e.symm (e '' S) S := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨e.isOpenMap _ hs.open_set,hs.convex.linear_image e.toLinearEquiv.toLinearMap,
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hs.bounded,hs.nonempty.image _,
    hs.cont.comp e.symm.continuous.continuousOn he,
    fun _ hx => hs.pos _ (he hx),B,fun _ hx => hB _ (he hx)⟩

def pull (Y : Plan (e '' S) (e '' F) (f ∘ e.symm) (g ∘ e.symm) k) :
    Plan S F f g k where
  toFun := fun x => e.symm (Y.toFun (e x))
  diag := fun x => Y.diag (e x)
  into := by
    intro x hx
    obtain ⟨y,hy,he⟩ := Y.into (mem_image_of_mem e hx)
    dsimp only
    rwa [← he,e.symm_apply_apply]
  cont := fun _ hx => e.symm.continuous.continuousAt.comp'
    ((Y.cont _ (mem_image_of_mem e hx)).comp' e.continuous.continuousAt)
  dcont := fun _ hx => (Y.dcont _ (mem_image_of_mem e hx)).comp' e.continuous.continuousAt
  pos := fun _ hx => Y.pos _ (mem_image_of_mem e hx)
  change := fun _ hx => by
    simpa only [Function.comp_apply,e.symm_apply_apply] using Y.change _ (mem_image_of_mem e hx)

theorem mix_pull (Y : Plan (e '' S) (e '' F) (f ∘ e.symm) (g ∘ e.symm) k)
    (Z : Plan (e '' S) (e '' G) (f ∘ e.symm) (h ∘ e.symm) k)
    (a b c : ℝ) (x : E) :
    mix (pull e Y) (pull e Z) a b c x = e.symm (mix Y Z a b c (e x)) := by
  simp only [mix,pull,map_add,map_smul,e.symm_apply_apply]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ν : Measure W} [ν.IsAddHaarMeasure]

theorem scaled_mass (ν : Measure W) [ν.IsAddHaarMeasure] (S : Set E) (f : E → ℝ) :
    ∫ x in S, f x ∂μ = (factor μ ν e).toReal * ∫ z in e '' S, (f ∘ e.symm) z ∂ν := by
  simpa only [Function.comp_apply,e.symm_apply_apply] using
    integral_image μ ν e S (f ∘ e.symm)

theorem pull_substitute (Y : Plan (e '' S) (e '' F) (f ∘ e.symm) (g ∘ e.symm) k)
    (Z : Plan (e '' S) (e '' G) (f ∘ e.symm) (h ∘ e.symm) k)
    (hs : Substitute Y Z ν) : Substitute (pull e Y) (pull e Z) μ := by
  intro a b c ha hb hc hp H hH
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hi := preserving μ ν e
  have h₁ := hi.setLIntegral_comp_emb he
    (fun z => ENNReal.ofReal (jac Y Z a b c z) * (H ∘ e.symm) (mix Y Z a b c z)) S
  have h₂ := hi.lintegral_comp_emb he (H ∘ e.symm)
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul] at h₁
  rw [lintegral_smul_measure,smul_eq_mul] at h₂
  simp only [Function.comp_apply,e.symm_apply_apply] at h₂
  simp_rw [mix_pull]
  rw [h₂]
  exact h₁.le.trans (mul_le_mul_right
    (hs a b c ha hb hc hp _ (hH.comp e.symm.continuous.measurable)) _)

include e in
theorem transfer (h₀ : Couplings ν k) : Couplings μ k := by
  intro S F G f g h hs hf hg he he'
  rw [scaled_mass e μ ν,scaled_mass e μ ν] at he he'
  have hp := (positive μ ν e).ne'
  obtain ⟨Y,Z,hsub⟩ := h₀ (patch_image e hs) (patch_image e hf) (patch_image e hg)
    (mul_left_cancel₀ hp he) (mul_left_cancel₀ hp he')
  exact ⟨pull e Y,pull e Z,pull_substitute e μ Y Z hsub⟩

end Triangle
end Paper
end
