module

public import Paper.Centers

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

/-! ## Integrating the two translates and the added middle interval -/

def side (F : Frame X Y) (e : X) (hd : Window D) (b : ℝ) (f : X → ℝ) (y : Y) :=
  ∫ t in Icc (-b) b, f (anchor F e hd y + t • e)

variable {f : X → ℝ} (he : F.Normal e) (hr : Module.finrank ℝ Y + 1 = Module.finrank ℝ X)
include he hr

theorem bounded_side (hd : Window D) (b : ℝ) (hf : BoundedTest f) :
    BoundedTest (side F e hd b f) := by
  have hm : Measurable (fun p : Y × ℝ => f (anchor F e hd p.1 + p.2 • e)) :=
    hf.meas.comp (((anchor_meas he hr hd).comp measurable_fst).add
      (measurable_snd.smul measurable_const))
  refine ⟨(hm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Icc (-b) b))).measurable,?_⟩
  obtain ⟨M,hM⟩ := hf.bound
  exact ⟨M*(volume.restrict (Icc (-b) b)).real univ,fun y =>
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun r => hM _)⟩

theorem slice_integral (hd : IsCompact D) (hf : BoundedTest f) :
    Integrable (fun y => ∫ t in F.fiber e D y, f (F.join e y t)) volume ∧
    (∫ x in D, f x) = ∫ y, ∫ t in F.fiber e D y, f (F.join e y t) := by
  have h := he.fubini hr ((hf.compact hd).integrable_indicator hd.measurableSet)
  have hh (y : Y) : (fun t => D.indicator f (F.join e y t)) =
      (F.fiber e D y).indicator (fun t => f (F.join e y t)) := by
    funext t
    by_cases ht : F.join e y t ∈ D
    · rw [indicator_of_mem ht,indicator_of_mem (show t ∈ F.fiber e D y from ht)]
    rw [indicator_of_notMem ht,indicator_of_notMem (show t ∉ F.fiber e D y from ht)]
  simp_rw [hh,integral_indicator (he.compact hd _).measurableSet,
    integral_indicator hd.measurableSet] at h
  exact h

omit hr [MeasurableSpace Y] [BorelSpace Y] in
theorem slice_split (hd : Window D) (hk : Window K) (hb : 0 < b) (hf : BoundedTest f)
    {y : Y} (hy : center F e hd y ∈ F.fiber e K y) :
    (∫ t in F.fiber e (extrude K e b) y, f (F.join e y t)) =
    (∫ t in F.fiber e K y, f (send F e hd b (F.join e y t))) + side F e hd b f y := by
  obtain ⟨l,r,hl,hh⟩ := he.interval hk.compact hk.convex ⟨_,hy⟩
  rw [hh] at hy
  rw [fiber_extrude,hh,Set.Icc_add_Icc hl (neg_le_self hb.le),← sub_eq_add_neg]
  have hp := hf.comp (he.line y).continuous.measurable
  rw [interval_split hp hy.1 hy.2 hb.le]
  simp_rw [send_join he]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [anchor,Frame.join,add_smul,add_assoc,add_comm (t • e)]

theorem split_body (hd : Window D) (hk : Window K) (hb : 0 < b) (hf : BoundedTest f)
    (h : ∀ y ∈ F.proj '' K, center F e hd y ∈ F.fiber e K y) :
    (∫ x in extrude K e b, f x) = (∫ x in K, f (send F e hd b x)) +
      ∫ y in F.proj '' K, side F e hd b f y := by
  have ha := hf.comp (send_meas he hr hd b)
  have hm := (F.window hk).compact.measurableSet
  have hi := (bounded_side he hr hd b hf).compact (μ:=volume) (F.window hk).compact
  rw [(slice_integral he hr (extrude_shape hk e hb).compact hf).2,
    (slice_integral he hr hk.compact ha).2,← integral_indicator hm,
    ← integral_add (slice_integral he hr hk.compact ha).1 (hi.integrable_indicator hm)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ F.proj '' K
  · rw [indicator_of_mem hy]
    exact slice_split he hd hk hb hf (h y hy)
  rw [fiber_extrude,he.empty hy,empty_add,indicator_of_notMem hy]
  simp

theorem split_layer (hd : Window D) (hb : 0 < b) (ht : 0 < t) (hf : BoundedTest f) :
    (∫ x in layer (extrude D e b) t, f x) = (∫ x in layer D t, f (send F e hd b x)) +
      ∫ y in layer (F.proj '' D) t, side F e hd b f y := by
  have hs := shape hd ht
  have hl := F.window hd
  have he' := extrude_shape hd e hb
  have hg := hf.comp (send_meas he hr hd b)
  have hh := bounded_side he hr hd b hf
  rw [layer,layer,layer,setIntegral_sdiff he'.compact.measurableSet
    (hf.compact (shape he' ht).compact) (subset _ _),
    setIntegral_sdiff hd.compact.measurableSet (hg.compact hs.compact) (subset _ _),
    setIntegral_sdiff hl.compact.measurableSet (hh.compact (shape hl ht).compact) (subset _ _),
    extrude_expand,split_body he hr hd hs hb hf (fun _ => center_expanded he hr hd ht),
    split_body he hr hd hd hb hf (fun _ => center_mem he hr hd),project_expand]
  ring

end Exterior

end Paper
end
