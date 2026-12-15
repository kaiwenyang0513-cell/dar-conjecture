module

public import Paper.RecordCutoff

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

open Area Side
variable {E : Frame X Y} {Z O : Set X} {p q l : ℝ} {w : X → ℝ}

open Exterior Zonoid DirectionsLemma
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {G : Frame Y W} {B : Set X} {e : Y} {b : ℝ} {g : X → ℝ}
local notation "mW" => Module.finrank ℝ W

/-! ## Accounting for the powers of the three segment lengths -/

variable [Nontrivial Y] {o : Side} {n : ℕ} {V : Fin (n+1) → X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem charge_power (s : ℝ) (o : Side) (j : ℕ) (F : Family X m) (O : Set X) (x : X) :
    charge s (j+1) o F O x = scale s o * charge s j o F O x := by
  by_cases hx : x ∈ O
  · simp only [charge,indicator_of_mem hx,base,pow_succ]
    ring
  simp [charge,hx]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem measured_power (E : Frame X Y) (s : ℝ) (o : Side) (j : ℕ)
    (F : Family X m) (O D Z : Set X) (w : X → ℝ) :
    measured E s (j+1) o F O D Z w = scale s o * measured E s j o F O D Z w := by
  simp only [measured,reading,observe,charge_power,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ X] in
theorem drop_lifts (hV : E.Generic D (scale s o) V)
    (h : G.Normal (‖E.proj (V 0)‖⁻¹ • E.proj (V 0))) (hr : mW+1 = mY) :
    G.Lifts (E.observed D (scale s o • poly (fun i => V i.succ))) := by
  have hc := (Frame.generic_step.mp hV).2
  exact h.lifts hr (hc.smul (inv_ne_zero (norm_ne_zero_iff.mpr hc.ne_zero)))

theorem measured_step [Nontrivial W] (hs : 1 < s) (hd : Window D)
    (hV : E.Generic D (scale s o) V) (h : G.Normal (‖E.proj (V 0)‖⁻¹ • E.proj (V 0)))
    (hr : mW+1 = mY) (hw : Continuous w) (ho : IsOpen O) (j : ℕ) (F : Family X m) :
    measured E s j o F O D (poly V) w =
      measured E s j o F O D (poly (fun i => V i.succ)) w +
      2*‖E.proj (V 0)‖*measured (E.next G) s (j+1) o F O D (poly (fun i => V i.succ)) w := by
  let T := fun i : Fin n => V i.succ
  have ha := scale_pos hs o
  obtain ⟨hT,hc⟩ := Frame.generic_step.mp hV
  have hi := hV.identifies hd ha
  rw [Frame.poly_step,smul_add_sets] at hi
  have hh := drop_lifts hV h hr
  have hj := hT.descend hd ha hh
  have he := E.normalized_strip hc.ne_zero ha
  have hz := (poly_rep T).compact.smul (scale s o)
  have hb := (rod_rep (V 0)).compact.smul (scale s o)
  have ht := charge_step hd (E.observed_shape hd _ T) hz hb
    (mul_pos ha (norm_pos_iff.mpr hc.ne_zero)) he (hT.identifies hd ha) hi
    h hr hh (hj.identifies hd ha) hw ho s j o F
  rw [measured_power,measured,Frame.poly_step,smul_add_sets,ht]
  unfold measured
  dsimp only [T]
  ring

theorem measured_endpoints [Subsingleton W] (hs : 1 < s) (hd : Window D)
    (hV : E.Generic D (scale s o) V) (h : G.Normal (‖E.proj (V 0)‖⁻¹ • E.proj (V 0)))
    (hr : mW+1 = mY) (hw : Continuous w) (ho : IsOpen O) (j : ℕ) (F : Family X m) :
    measured E s j o F O D (poly V) w =
      measured E s j o F O D (poly (fun i => V i.succ)) w := by
  let T := fun i : Fin n => V i.succ
  have ha := scale_pos hs o
  obtain ⟨hT,hc⟩ := Frame.generic_step.mp hV
  have hi := hV.identifies hd ha
  rw [Frame.poly_step,smul_add_sets] at hi
  have he := E.normalized_strip hc.ne_zero ha
  have hz := (poly_rep T).compact.smul (scale s o)
  have hb := (rod_rep (V 0)).compact.smul (scale s o)
  rw [measured,Frame.poly_step,smul_add_sets]
  exact charge_endpoints hd (E.observed_shape hd _ T) hz hb
    (mul_pos ha (norm_pos_iff.mpr hc.ne_zero)) he (hT.identifies hd ha) hi h hr hw ho s j o F

end Label

end Paper
end
