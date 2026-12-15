module

public import Paper.ConeConvergence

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

namespace Approximation
open Side TopologicalSpace Zonoid Exterior
open scoped ContDiff
variable {Z O : Set X} {a : ℝ} {x u : X} {w : X → ℝ}

variable [Nontrivial X] (A : Approximation s K L Z)
    {o : Side} {g : X → ℝ} {J : Set X}

/-! ## Dominated convergence and the lower bound for the open mark -/

def part (hd : Window D) (o : Side) (F : Family X m) (O J : Set X) (w : X → ℝ) (i : ℕ) :=
  ∫ y, A.kept hd (scale s o) w (charge s 0 o F O) J i y

theorem part_limit (hd : Window D) (hz : Window Z) (hs : 1 < s)
    (hf : ∀ u : X, u ≠ 0 → DifferentiableAt ℝ (ht Z) u)
    (hw : Continuous w) (ho : IsOpen O) (hj : MeasurableSet J)
    (hm : ∀ y z, z ∈ Z → y+scale s o • z ∈ J → y ∈ O)
    (hi : ∀ i, (Frame.fullSpace X).Generic D (scale s o) (A.v i)) (F : Family X m) :
    Tendsto (A.part hd o F O J w) atTop
      (𝓝 (bulk s 0 o (fun u => translate s (Face.point Z u) F) J (D+scale s o • Z) w)) := by
  let g := fun x => base s 0 o * value s o F x
  have hg : Continuous g := continuous_const.mul (cont s o F)
  have ha := scale_pos hs o
  have ht := A.kept_limit hd hz ha hf hw hg ho hm
  obtain ⟨B,hB,hb⟩ := A.sample_bound hd hz ha hw hg O
  have hm' := fun i => A.sample_meas hd ha hw (charge_meas s 0 o F ho.measurableSet) i (hi i)
  have hj' := hj.preimage (measurable_project (hd.add (hz.smul ha)))
  have he : bulk s 0 o (fun u => translate s (Face.point Z u) F) J (D+scale s o • Z) w =
      ∫ y, rayTest (hd.add (hz.smul ha)) (finalTest (scale s o) Z w g J) y := by
    rw [ray_integral]
    simp only [bulk,value_translate]
    rfl
  rw [he]
  refine tendsto_integral_of_dominated_convergence (F:=fun i => A.kept hd
    (scale s o) w (charge s 0 o F O) J i) B
    (fun i => ((hm' i).indicator hj').aestronglyMeasurable) hB ?_ ht
  intro i
  filter_upwards [hb i] with y hy
  exact (norm_indicator_le_norm_self _ _).trans hy

theorem part_le (hd : Window D) (hz : Window Z) (hs : 1 < s)
    (hw : Continuous w) (hn : ∀ u, 0 ≤ w u) (ho : MeasurableSet O) (hj : MeasurableSet J)
    (F : Family X m) (i : ℕ) (hi : (Frame.fullSpace X).Generic D (scale s o) (A.v i)) :
    A.part hd o F O J w i ≤ measured (Frame.fullSpace X) s 0 o F O D (A.body i) w := by
  have ha := scale_pos hs o
  have hg : Continuous (fun x => base s 0 o * value s o F x) := continuous_const.mul (cont s o F)
  obtain ⟨B,hB,hb⟩ := A.sample_bound hd hz ha hw hg O
  have hm := A.sample_meas hd ha hw (charge_meas s 0 o F ho) i hi
  have ht := hB.mono' hm.aestronglyMeasurable (hb i)
  rw [A.measured_eq hd hs hw ho F i hi]
  exact integral_mono (ht.indicator (hj.preimage (measurable_project (hd.add (hz.smul ha))))) ht
    (indicator_le_self' (fun x _ => A.sample_nonneg hd _ hn (charge_nonneg hs o F O) i x))

theorem mass_limit (hd : Window D) (hz : Window Z) (hs : 1 < s)
    (hf : ∀ u : X, u ≠ 0 → DifferentiableAt ℝ (ht Z) u)
    (hw : Continuous w) (hi : ∀ i, (Frame.fullSpace X).Generic D (scale s o) (A.v i))
    (F : Family X m) :
    Tendsto (fun i => measured (Frame.fullSpace X) s 0 o F univ D (A.body i) w) atTop
      (𝓝 (bulk s 0 o (fun u => translate s (Face.point Z u) F) univ (D+scale s o • Z) w)) := by
  refine (A.part_limit hd hz hs hf hw isOpen_univ MeasurableSet.univ
    (fun _ _ _ _ => mem_univ _) hi F).congr ?_
  intro i
  rw [A.measured_eq hd hs hw MeasurableSet.univ F i (hi i),part]
  simp only [kept,preimage_univ,indicator_univ]

end Approximation

end Label

end Paper
end
