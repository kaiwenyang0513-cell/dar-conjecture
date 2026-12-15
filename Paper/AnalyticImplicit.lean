module

public import Paper.SeriesValue
public import Paper.Minimum
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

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

namespace Moments
open ConvexVol.Volumes

/-! ## Analytic implicit functions in finite dimension -/

section localInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_inverse {F : E → E} {p : E} (ha : AnalyticAt ℝ F p)
    (hi : Function.Injective (fderiv ℝ F p)) :
    ∃ G : E → E, AnalyticAt ℝ G (F p) ∧ G (F p) = p ∧ ∀ᶠ y in 𝓝 (F p), F (G y) = y := by
  let f := (fderiv ℝ F p).toLinearMap
  have hb : Function.Bijective f := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let i := (LinearEquiv.ofBijective f hb).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F i.toContinuousLinearMap p := ha.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph F
  have hp : p ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨R.symm,?_,R.left_inv hp,?_⟩
  · obtain ⟨a,ha'⟩ := ha
    refine (R.hasFPowerSeriesAt_symm hp ha' (i:=i) ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℝ E E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ha'.hasFDerivAt.fderiv.symm
  filter_upwards [R.open_target.mem_nhds (R.map_source hp)] with y hy
  exact R.right_inv hy

theorem implicit_function {g : ℝ × E → E} {a : E} {t : ℝ} (ha : AnalyticAt ℝ g (t,a))
    (hz : g (t,a) = 0) (hi : Function.Injective (fderiv ℝ (fun b => g (t,b)) a)) :
    ∃ b : ℝ → E, AnalyticAt ℝ b t ∧ b t = a ∧ ∀ᶠ s in 𝓝 t, g (s,b s) = 0 := by
  let F : ℝ × E → ℝ × E := fun p => (p.1,g p)
  have hf : AnalyticAt ℝ F (t,a) := analyticAt_fst.prod ha
  have hin : Function.Injective (fderiv ℝ F (t,a)) := by
    have hg := ha.differentiableAt.hasFDerivAt
    have hF : fderiv ℝ F (t,a) = (ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (t,a)) :=
      (hasFDerivAt_fst.prodMk hg).fderiv
    have he : fderiv ℝ (fun b => g (t,b)) a =
        (fderiv ℝ g (t,a)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (hg.comp a (hasFDerivAt_prodMk_right t a)).fderiv
    rw [hF,injective_iff_map_eq_zero]
    rw [he,injective_iff_map_eq_zero] at hi
    rintro ⟨u,v⟩ h
    have hu : u = 0 := congrArg Prod.fst h
    subst u
    have hv : v = 0 := hi _ (congrArg Prod.snd h)
    rw [hv]
    rfl
  obtain ⟨G,hG,he,hr⟩ := local_inverse hf hin
  have hF : F (t,a) = (t,0) := Prod.ext rfl hz
  rw [hF] at hG he hr
  let e : ℝ → ℝ × E := fun s => (s,0)
  have hh : AnalyticAt ℝ e t := analyticAt_id.prod analyticAt_const
  refine ⟨fun s => (G (e s)).2,analyticAt_snd.comp (hG.comp_of_eq hh rfl),congrArg Prod.snd he,?_⟩
  filter_upwards [hh.continuousAt.eventually hr] with s hs
  have hx : (G (e s)).1 = s := congrArg Prod.fst hs
  have hy : g ((G (e s)).1,(G (e s)).2) = 0 := congrArg Prod.snd hs
  rw [hx] at hy
  exact hy

end localInverse

end Moments

end Paper
end
