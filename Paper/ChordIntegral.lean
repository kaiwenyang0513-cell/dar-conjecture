module

public import Paper.FiberSharp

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

/-! ## Integrability along almost all chords, by translating the first endpoint -/

def trace (f : E → ℝ≥0∞) (x v : E) :=
  ∫⁻ t in Ioc (0:ℝ) 1, f (x+t • v)

theorem trace_meas (hf : Measurable f) :
    Measurable fun p : E × E => trace f p.1 p.2 := by
  have hh : Measurable (Function.uncurry (fun p : E × E => fun t : ℝ => f (p.1+t • p.2))) :=
    hf.comp (measurable_fst.fst.add (measurable_snd.smul measurable_fst.snd))
  exact hh.lintegral_prod_right (ν:=volume.restrict (Ioc 0 1))

theorem translated (hf : Measurable f) (hi : (∫⁻ x, f x ∂μ) ≠ ⊤) (v : E) :
    ∀ᵐ x ∂μ, trace f x v ≠ ⊤ := by
  have hm : Measurable (Function.uncurry (fun x : E => fun t : ℝ => f (x+t • v))) :=
    hf.comp (measurable_fst.add (measurable_snd.smul measurable_const))
  have hn : Measurable fun x => trace f x v := hm.lintegral_prod_right
  suffices (∫⁻ x, trace f x v ∂μ) ≠ ⊤ from (ae_lt_top hn this).mono fun _ hx => hx.ne
  unfold trace
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_add_right_eq_self,lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top hi (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)

theorem pairs (hf : Measurable f) (hi : (∫⁻ x, f x ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, trace f x (y-x) ≠ ⊤ := by
  have hh : ∀ᵐ x ∂μ, ∀ᵐ v ∂μ, trace f x v ≠ ⊤ :=
    (Measure.ae_ae_comm (p:=fun x v => trace f x v ≠ ⊤)
      (measurableSet_eq_fun (trace_meas hf) measurable_const).compl).mpr
      (Eventually.of_forall (translated hf hi))
  filter_upwards [hh] with x hx
  have he := measurePreserving_sub_right μ x
  rw [← he.map_eq] at hx
  exact ae_of_ae_map he.measurable.aemeasurable hx

end Chords
end Paper
end
