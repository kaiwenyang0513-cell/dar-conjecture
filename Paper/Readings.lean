module

public import Paper.Records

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

/-! ## Boundary integrals evaluated at recorded positions -/

def charge (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (O : Set X) :=
  O.indicator (fun x => base s j o * value s o F x)

def observe (E : Frame X Y) (D Z : Set X) (w g : X → ℝ) (q : Y × Y) : ℝ :=
  w (E.emb q.1) * g (E.record D Z q.2)

variable [Nontrivial Y]

def reading (E : Frame X Y) (D Z : Set X) (w g : X → ℝ) : ℝ :=
  ∫ q, observe E D Z w g q ∂law (E.observed D Z)

def measured (E : Frame X Y) (s : ℝ) (j : ℕ) (o : Side) (F : Family X m)
    (O D Z : Set X) (w : X → ℝ) :=
  reading E D (scale s o • Z) w (charge s j o F O)

def Induction (E : Frame X Y) (s p q l : ℝ) (j : ℕ) (K L Z O : Set X) :=
  ∀ m : ℕ, ∀ F : Family X m, ∀ w : X → ℝ, Continuous w → (∀ u, 0 ≤ w u) →
    measured E s j total F univ (K+L) Z w + l * measured E s j left F O K Z w ≤
    1/p * measured E s j left F univ K Z w + 1/q * measured E s j right F univ L Z w

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem charge_meas (s : ℝ) (j : ℕ) (o : Side) (F : Family X m)
    (ho : MeasurableSet O) : Measurable (charge s j o F O) :=
  (continuous_const.mul (cont s o F)).measurable.indicator ho

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem observe_meas (hd : IsCompact D) (hz : IsCompact Z) (hi : E.Identifies D Z)
    (hw : Continuous w) {g : X → ℝ} (hg : Measurable g) : Measurable (observe E D Z w g) :=
  (hw.measurable.comp (E.emb.continuous.measurable.comp measurable_fst)).mul
    (hg.comp ((hi.measurable hd hz).comp measurable_snd))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem on_boundary (hd : Window (E.observed D Z)) :
    ∀ᵐ q ∂law (E.observed D Z), q.2 ∈ frontier (E.observed D Z) := by
  filter_upwards [supported hd] with q hq
  exact Gauge.boundary hd.toSolid hq.2 (norm_ne_zero_iff.mp (hq.1.trans_ne one_ne_zero))

theorem charge_integrable (hd : Window D) (hz : IsCompact Z) (he : Window (E.observed D Z))
    (hi : E.Identifies D Z) (hw : Continuous w) (ho : MeasurableSet O)
    (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    Integrable (observe E D Z w (charge s j o F O)) (law (E.observed D Z)) := by
  have hm := observe_meas hd.compact hz hi hw (charge_meas s j o F ho)
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨B,hB⟩ := hd.compact.exists_bound_of_continuousOn
    (show Continuous (fun x => base s j o * value s o F x) from
      continuous_const.mul (cont s o F)).continuousOn
  refine Integrable.of_bound hm.aestronglyMeasurable (C * max B 0) ?_
  filter_upwards [supported he,on_boundary he] with q hq hx
  have ht := Frame.record_spec he.compact hx
  have hu : ‖w (E.emb q.1)‖ ≤ C := hC _ (mem_sphere_zero_iff_norm.mpr ((E.emb.norm_map _).trans hq.1))
  rw [observe,norm_mul]
  apply mul_le_mul hu _ (norm_nonneg _) ((norm_nonneg _).trans hu)
  by_cases hv : E.record D Z q.2 ∈ O
  · rw [charge,indicator_of_mem hv]
    exact (hB _ ht.1).trans (le_max_left _ _)
  rw [charge,indicator_of_notMem hv,norm_zero]
  exact le_max_right _ _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem zero_measured (E : Frame X Y) (s : ℝ) (j : ℕ) (o : Side) (F : Family X m)
    (O D : Set X) (w : X → ℝ) :
    measured E s j o F O D 0 w =
      ∫ q, observe E D 0 w (charge s j o F O) q ∂law (E.proj '' D) := by
  rw [measured,smul_zero,reading,E.observed_zero]

end Label

end Paper
end
