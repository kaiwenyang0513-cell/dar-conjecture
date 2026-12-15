module

public import Paper.ProjectedData

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace FaceGrowth
open Real Scalar Compound SectionData Cells
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G J : Set E} {x y z : E} {a b α β γ δ s t : ℝ} {p : ℕ}
    {I : Type*} [LinearOrder I] [Fintype I]
    {S : Set (ℝ × ℝ × E)} {ρ : (ℝ × ℝ × E) → ℝ} {A : (ℝ × ℝ × E) → Matrix I I ℝ}
    {ω : Idx I p → ℝ}

/-! ## Regularity needed for matching the cells -/

namespace Data

variable (h : Data S ρ A)

include h

theorem regular_weight (hp : p ≤ Fintype.card I) {X : ℝ × ℝ × E} (hx : X ∈ S) :
    ContDiffAt ℝ 2 (weighted ρ A ω) X := by
  obtain ⟨B,hB,he⟩ := h.smooth ω hp
  exact (hB.contDiffAt).congr_of_eventuallyEq
    (by filter_upwards [h.cone.isOpen.mem_nhds hx] with Y hy; exact (he hy).symm)

theorem regular_log (hp : p ≤ Fintype.card I) {X : ℝ × ℝ × E} (hx : X ∈ S)
    (hw : 0 < energy (A X) ω) : ContDiffAt ℝ 2 (logWeight A ω) X := by
  have he : (weighted ρ A ω / ρ) =ᶠ[𝓝 X] (fun Y => energy (A Y) ω) := by
    filter_upwards [h.cone.isOpen.mem_nhds hx] with Y hy
    rw [Pi.div_apply,weighted,mul_div_cancel_left₀ _ (h.positive Y hy).ne']
  exact (((h.regular_weight (ω:=ω) hp hx).div h.scalar.contDiffAt
    (h.positive _ hx).ne').congr_of_eventuallyEq he.symm).log hw.ne'

theorem direction_cont (hp : p ≤ Fintype.card I)
    (hw : ∀ X ∈ S, 0 < energy (A X) ω) (hF : MapsTo (point 1 0) F S) (G : Set E) :
    ContinuousOn (Function.uncurry (direction (weighted ρ A ω))) (F ×ˢ G) := by
  intro X hX
  have hx := hF hX.1
  have hd : ContDiffAt ℝ 2 (logMass (weighted ρ A ω)) (point 1 0 X.1) :=
    (h.regular_weight hp hx).log (mul_pos (h.positive _ hx) (hw _ hx)).ne'
  let u : E × E → ℝ × ℝ × E := fun y => point 1 0 y.1
  let v : E × E → ℝ × ℝ × E := fun y => point 0 1 y.2
  have hu : ContinuousAt u X := by unfold u point; fun_prop
  have hv : ContinuousAt v X := by unfold v point; fun_prop
  have h' : ContinuousAt (fun z => fderiv ℝ (logMass (weighted ρ A ω)) (u z)) X :=
    (hd.continuousAt_fderiv (by norm_num)).tendsto.comp hu.tendsto
  exact (h'.clm_apply hv).continuousWithinAt

theorem log_convex (hc : Convex ℝ F) (hF : MapsTo (point 1 0) F S)
    (hf : F.Nonempty) (hw : ∀ X ∈ S, 0 < energy (A X) ω) :
    ConvexOn ℝ F (alongFace (logWeight A ω) 1 0) := by
  obtain ⟨z,hz⟩ := hf
  have hv := (h.toRegular.weight_pos (hF hz) (hw _ (hF hz))).2
  refine ⟨hc,fun {x} hx {y} hy {a b} ha hb hab => ?_⟩
  have h₁ := hv.2 (hF hx) (hF hy) ha hb hab
  rw [combo _ _ _ _ hab] at h₁
  exact h₁

theorem log_smooth (hp : p ≤ Fintype.card I)
    (hw : ∀ X ∈ S, 0 < energy (A X) ω) (hF : MapsTo (point 1 0) F S) :
    ∀ x ∈ F, ContDiffAt ℝ 2 (alongFace (logWeight A ω) 1 0) x := by
  intro x hx
  exact (h.regular_log hp (hF hx) (hw _ (hF hx))).comp x
    (show ContDiffAt ℝ 2 (point 1 0) x by unfold point; fun_prop)

variable [FiniteDimensional ℝ E]

omit h in
theorem make_patch {q : ℝ × ℝ × E → ℝ} {B : ℝ × ℝ × E → ℝ}
    (ho : IsOpen F) (hc : Convex ℝ F) (hb : Bornology.IsBounded F) (hn : F.Nonempty)
    (hF : MapsTo (point a b) F S) (hB : Continuous B) (he : EqOn B q S)
    (hp : ∀ X ∈ S, 0 < q X) : Patch F (alongFace q a b) := by
  have ht : Continuous (alongFace B a b) :=
    hB.comp (show Continuous (point (E:=E) a b) by unfold point; fun_prop)
  have hq : EqOn (alongFace B a b) (alongFace q a b) F := fun _ hx => he (hF hx)
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨ho,hc,hb,hn,ht.continuousOn.congr hq.symm,fun x hx => hp _ (hF hx),M,fun x hx => ?_⟩
  rw [← hq hx]
  exact (le_abs_self _).trans (hM x (subset_closure hx))

theorem base_patch (ho : IsOpen F) (hc : Convex ℝ F) (hb : Bornology.IsBounded F)
    (hn : F.Nonempty) (hF : MapsTo (point a b) F S) :
    Patch F (alongFace ρ a b) :=
  make_patch ho hc hb hn hF h.scalar.continuous (fun _ _ => rfl) h.positive

theorem weighted_patch (hp : p ≤ Fintype.card I) (hw : ∀ X ∈ S, 0 < energy (A X) ω)
    (ho : IsOpen F) (hc : Convex ℝ F) (hb : Bornology.IsBounded F)
    (hn : F.Nonempty) (hF : MapsTo (point a b) F S) :
    Patch F (alongFace (weighted ρ A ω) a b) := by
  obtain ⟨B,hB,he⟩ := h.smooth ω hp
  exact make_patch ho hc hb hn hF hB.continuous he
    fun _ hx => mul_pos (h.positive _ hx) (hw _ hx)

end Data

end FaceGrowth
end Paper
end
