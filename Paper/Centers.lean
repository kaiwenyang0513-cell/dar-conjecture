module

public import Paper.Extrusion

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

namespace Exterior
variable {x y u v : X} {t T : ℝ}

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

variable {F : Frame X Y} {e : X} {b r : ℝ}

/-! ## A measurable cut of each vertical interval

At a point in the projection take the upper endpoint of the old
interval. Outside the projection take its height at the nearest point.
This choice also cuts the enlarged intervals.
-/

def center (F : Frame X Y) (e : X) (hd : Window D) (y : Y) : ℝ :=
  sSup (F.fiber e D (foot (F.window hd).toSolid y))

def anchor (F : Frame X Y) (e : X) (hd : Window D) (y : Y) :=
  F.join e y (center F e hd y)

def send (F : Frame X Y) (e : X) (hd : Window D) (b : ℝ) (x : X) :=
  if center F e hd (F.proj x) < ⟪e,x⟫ then x + b • e else x + (-b) • e

section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

variable (he : F.Normal e) (hr : Module.finrank ℝ Y+1 = Module.finrank ℝ X)
include he hr

theorem center_greatest (hd : Window D) (y : Y) :
    IsGreatest (F.fiber e D (foot (F.window hd).toSolid y)) (center F e hd y) :=
  (he.compact hd.compact _).isGreatest_sSup (interval_ne he hr (foot_mem _ _))

theorem center_mem (hd : Window D) {y : Y} (hy : y ∈ F.proj '' D) :
    center F e hd y ∈ F.fiber e D y := by
  have hh := (center_greatest he hr hd y).1
  rwa [inside (F.window hd).toSolid hy] at hh

theorem center_expanded (hd : Window D) (ht : 0 < t) {y : Y} (hy : y ∈ F.proj '' expand D t) :
    center F e hd y ∈ F.fiber e (expand D t) y := by
  rw [project_expand] at hy
  let q := foot (F.window hd).toSolid y
  have hn : ‖y-q‖ ≤ t := (mem_expand (F.window hd).toSolid ht).mp hy
  have hh : F.join e q (center F e hd y) ∈ D := (center_greatest he hr hd y).1
  apply (mem_expand hd.toSolid ht).mpr
  apply (nearest hd.toSolid _ hh).trans
  rw [Frame.join,Frame.join,add_sub_add_right_eq_sub,← map_sub,F.emb.norm_map]
  exact hn

omit hr in
theorem send_join (hd : Window D) (b : ℝ) (y : Y) (r : ℝ) :
    send F e hd b (F.join e y r) = F.join e y (splitAtHeight b (center F e hd y) r) := by
  rw [send,he.first,he.last,splitAtHeight]
  split <;> simp only [Frame.join,sub_eq_add_neg,add_smul,add_assoc]

theorem send_out (hd : Window D) (b : ℝ) (hx : x ∉ D) :
    send F e hd b x ∉ extrude D e b := by
  intro hs
  let y := F.proj x
  let r := ⟪e,x⟫
  have ha : splitAtHeight b (center F e hd y) r ∈ F.fiber e (extrude D e b) y := by
    change F.join e y (splitAtHeight b (center F e hd y) r) ∈ extrude D e b
    rwa [← send_join he,show F.join e y r = x from he.decompose hr x]
  rw [fiber_extrude] at ha
  obtain ⟨v,hv,s,hs,hvs⟩ := ha
  have hy : y ∈ F.proj '' D := ⟨_,hv,he.first y v⟩
  have hc := center_mem he hr hd hy
  have ho := (F.convex_fiber e hd.convex y).ordConnected
  have hm : r ∈ F.fiber e D y := by
    rw [splitAtHeight] at hvs
    split at hvs
    · exact ho.out hc hv ⟨by linarith,by linarith [hs.2]⟩
    exact ho.out hv hc ⟨by linarith [hs.1],by linarith⟩
  have hh : F.join e (F.proj x) ⟪e,x⟫ ∈ D := hm
  rw [he.decompose hr] at hh
  exact hx hh

end

omit [MeasurableSpace X] [BorelSpace X] in
theorem center_meas (he : F.Normal e) (hr : mY+1 = d) (hd : Window D) :
    Measurable (center F e hd) := by
  apply measurable_of_Ici
  intro a
  let S := D ∩ {x : X | a ≤ ⟪e,x⟫}
  have hc : IsCompact S := hd.compact.inter_right (isClosed_le continuous_const
    (continuous_const.inner continuous_id))
  have hh : center F e hd ⁻¹' Ici a =
      foot (F.window hd).toSolid ⁻¹' (F.proj '' S) := by
    ext y
    constructor
    · intro hy
      let q := foot (F.window hd).toSolid y
      refine ⟨F.join e q (center F e hd y),⟨(center_greatest he hr hd y).1,?_⟩,he.first _ _⟩
      change a ≤ ⟪e,F.join e q (center F e hd y)⟫
      rwa [he.last]
    rintro ⟨x,⟨hx,he'⟩,hm⟩
    apply (show a ≤ ⟪e,x⟫ from he').trans
    apply (center_greatest he hr hd y).2
    change F.join e _ _ ∈ D
    rwa [← hm,he.decompose hr]
  rw [hh]
  exact (foot_continuous _).measurable ((hc.image F.proj.continuous_of_finiteDimensional).measurableSet)

theorem anchor_meas (he : F.Normal e) (hr : mY+1 = d) (hd : Window D) :
    Measurable (anchor F e hd) :=
  F.emb.continuous.measurable.add ((center_meas he hr hd).smul measurable_const)

theorem send_meas (he : F.Normal e) (hr : mY+1 = d) (hd : Window D) (b : ℝ) :
    Measurable (send F e hd b) := by
  refine Measurable.ite (measurableSet_lt ((center_meas he hr hd).comp
    F.proj.continuous_of_finiteDimensional.measurable) (continuous_const.inner continuous_id).measurable)
    (measurable_id.add measurable_const) (measurable_id.add measurable_const)

end Exterior

end Paper
end
