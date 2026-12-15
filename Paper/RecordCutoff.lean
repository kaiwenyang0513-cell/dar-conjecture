module

public import Paper.RecordArea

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

/-! ## The open mark on the recorded position -/

variable [Nontrivial Y]

def approximant (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (χ : X → ℝ) (x : X) :=
  χ x * (base s j o * value s o F x)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem approximant_cont (s : ℝ) (j : ℕ) (o : Side) (F : Family X m)
    {χ : X → ℝ} (h : Continuous χ) : Continuous (approximant s j o F χ) :=
  h.mul (continuous_const.mul (cont s o F))

theorem cutoff_reading (hd : Window D) (hz : IsCompact Z) (ha : Window (E.observed D Z))
    (hi : E.Identifies D Z) (hw : Continuous w) (s : ℝ) (j : ℕ) (o : Side) (F : Family X m)
    {χ : ℕ → X → ℝ} (hc : ∀ n, Continuous (χ n)) (hb : ∀ n x, χ n x ∈ Icc (0:ℝ) 1)
    (hn : ∀ n x, x ∉ O → χ n x = 0) (ho : ∀ x ∈ O, ∀ᶠ n in atTop, χ n x = 1) :
    Tendsto (fun n => reading E D Z w (approximant s j o F (χ n))) atTop
      (𝓝 (reading E D Z w (charge s j o F O))) := by
  have ht := charge_integrable hd hz ha hi hw MeasurableSet.univ s j o F
  unfold reading
  apply tendsto_integral_of_dominated_convergence _ _ ht.norm
  · intro n
    filter_upwards with q
    simp only [observe,charge,indicator_univ,approximant,norm_mul]
    have hh := hb n (E.record D Z q.2)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (by rw [Real.norm_eq_abs,abs_of_nonneg hh.1];exact hh.2)) (norm_nonneg _)
  · filter_upwards with q
    apply tendsto_const_nhds.congr'
    by_cases hx : E.record D Z q.2 ∈ O
    · filter_upwards [ho _ hx] with n hχ
      simp only [observe,charge,approximant,indicator_of_mem hx,hχ,one_mul]
    exact Eventually.of_forall fun n => by
      simp only [observe,charge,approximant,indicator_of_notMem hx,hn _ _ hx,zero_mul,mul_zero]
  exact fun n => (observe_meas hd.compact hz hi hw
    (approximant_cont s j o F (hc n)).measurable).aestronglyMeasurable

theorem charge_step [Nontrivial W] (hd : Window D) (ht : Window (E.observed D Z))
    (hz : IsCompact Z) (hB : IsCompact B) (hb : 0 < b) (he : E.proj '' B = strip e b)
    (hi : E.Identifies D Z) (hi' : E.Identifies D (Z+B)) (h : G.Normal e) (hr : mW+1 = mY)
    (hl : G.Lifts (E.observed D Z)) (hj : (E.next G).Identifies D Z)
    (hw : Continuous w) (ho : IsOpen O) (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    reading E D (Z+B) w (charge s j o F O) = reading E D Z w (charge s j o F O) +
      2*b*reading (E.next G) D Z w (charge s j o F O) := by
  obtain ⟨χ,hc,hb',hn,h₀⟩ := cutoffs ho
  have ha : Window (E.observed D (Z+B)) := by
    rw [E.observed_add,he]
    exact extrude_shape ht e hb
  have hh : Window ((E.next G).observed D Z) := by rw [E.next_observed];exact G.window ht
  have h₁ := cutoff_reading hd (hz.add hB) ha hi' hw s j o F hc hb' hn h₀
  have h₂ := cutoff_reading hd hz ht hi hw s j o F hc hb' hn h₀
  have h₃ := cutoff_reading hd hz hh hj hw s j o F hc hb' hn h₀
  exact tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.add (h₃.const_mul (2*b)))
    (Eventually.of_forall fun n => reading_step ht hd.compact hz hB hb he hi hi' h hr hl hj hw
      (approximant_cont s j o F (hc n)))

theorem charge_endpoints [Subsingleton W] (hd : Window D) (ht : Window (E.observed D Z))
    (hz : IsCompact Z) (hB : IsCompact B) (hb : 0 < b) (he : E.proj '' B = strip e b)
    (hi : E.Identifies D Z) (hi' : E.Identifies D (Z+B)) (h : G.Normal e) (hr : mW+1 = mY)
    (hw : Continuous w) (ho : IsOpen O) (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    reading E D (Z+B) w (charge s j o F O) = reading E D Z w (charge s j o F O) := by
  obtain ⟨χ,hc,hb',hn,h₀⟩ := cutoffs ho
  have ha : Window (E.observed D (Z+B)) := by
    rw [E.observed_add,he]
    exact extrude_shape ht e hb
  have h₁ := cutoff_reading hd (hz.add hB) ha hi' hw s j o F hc hb' hn h₀
  have h₂ := cutoff_reading hd hz ht hi hw s j o F hc hb' hn h₀
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun n =>
    reading_endpoints ht hd.compact hz hB hb he hi hi' h hr hw (approximant_cont s j o F (hc n)))

end Label

end Paper
end
