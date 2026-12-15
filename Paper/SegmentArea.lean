module

public import Paper.StripLimits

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

/-! ## Area added by a single segment, with weights carried on both pieces -/

variable {a : X → ℝ} {f g : X → X → ℝ} {k : Y → Y → ℝ}
  (he : F.Normal e) (hr : Module.finrank ℝ Y+1 = Module.finrank ℝ X)
include he hr

omit hr [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MeasurableSpace X]
  [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem proj_subset (D : Set X) (b : ℝ) : F.proj '' extrude D e b ⊆ F.proj '' D := by
  rintro _ ⟨_,⟨x,hx,_,⟨r,_,rfl⟩,rfl⟩,rfl⟩
  rw [map_add,map_smul,he.perp,smul_zero,add_zero]
  exact mem_image_of_mem _ hx

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem side_point [Nontrivial Y] (hd : Window D) (hb : 0 < b)
    (h : Trace (extrude D e b) a f) (hk : Along F D e b f k) (hs : F.Lifts D)
    {y u : Y} (hy : Regular (F.proj '' D) y u) (ht : r ∈ Ioo (-b) b) :
    Tendsto (fun z => a (anchor F e hd z + r • e))
      (𝓝[(F.proj '' D)ᶜ] y) (𝓝 (k u y)) := by
  have hp := F.window hd
  have hh := hy.boundary hp.toSolid
  obtain ⟨hx,hx'⟩ := F.record_zero_spec hp.compact hh
  have hu : Regular (F.proj '' D) (F.proj (F.record D 0 y)) u := by rwa [hx']
  have ht' := h _ _ (regular_side he hr hd hb hx hu ht)
  rw [hk _ hx u hu.2.1 hu.1 r ht,hx'] at ht'
  apply ht'.comp (f:=fun z => anchor F e hd z + r • e)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(anchor_limit he hr hd hs hh).add_const _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  intro ha
  have hm := proj_subset he D b (mem_image_of_mem F.proj ha)
  rw [map_add,map_smul,he.perp,smul_zero,add_zero,anchor,he.first] at hm
  exact hz hm

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem trace_side [Nontrivial Y] (hd : Window D) (hb : 0 < b)
    (h : Trace (extrude D e b) a f) (ha : BoundedTest a)
    (hk : Along F D e b f k) (hs : F.Lifts D) :
    Trace (F.proj '' D) (side F e hd b a) (fun u y => 2*b*k u y) := by
  intro y u hy
  have hval : (2:ℝ)*b*k u y = ∫ _ in Icc (-b) b, k u y := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self hb.le),smul_eq_mul]
    ring
  dsimp only [side]
  rw [hval]
  obtain ⟨M,hM⟩ := ha.bound
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun _ => (ha.meas.comp
      (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hM _
  · exact integrable_const _
  have hz (c : ℝ) : ∀ᵐ r : ℝ, r ≠ c :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton c)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (hz (-b)),
    ae_restrict_of_ae (hz b)] with r hr' h₁ h₂
  exact side_point he hr hd hb h hk hs hy ⟨hr'.1.lt_of_ne h₁.symm,hr'.2.lt_of_ne h₂⟩

variable [Nontrivial X]

theorem add_area [Nontrivial Y] (hd : Window D) (hb : 0 < b)
    (hf : Weight (extrude D e b) f) (hg : Carries D e b f g)
    (hk : Along F D e b f k) (hs : F.Lifts D) :
    surface volume (extrude D e b) f =
      surface volume D g + 2*b*surface volume (F.proj '' D) k := by
  have he' := extrude_shape hd e hb
  have ha := hf.bounded he'.toSolid
  have ht := hf.trace he'.toSolid
  obtain ⟨_,h₁⟩ := ha.bound
  have hu := bounded_side he hr hd b ha
  obtain ⟨_,h₂⟩ := hu.bound
  have hi := limit hd (ha.meas.comp (send_meas he hr hd b)) (fun x => h₁ _)
    (trace_send he hr hd hb ht hg)
  have hj := limit (F.window hd) hu.meas h₂ (trace_side he hr hd hb ht ha hk hs)
  rw [surface_const_mul volume (F.window hd)] at hj
  apply tendsto_nhds_unique (hf.limit he')
  apply (hi.add hj).congr'
  filter_upwards [self_mem_nhdsWithin] with t hpos
  rw [split_layer he hr hd hb hpos ha,add_div]
  rfl

theorem endpoints [Subsingleton Y] (hd : Window D) (hb : 0 < b)
    (hf : Weight (extrude D e b) f) (hg : Carries D e b f g) :
    surface volume (extrude D e b) f = surface volume D g := by
  have he' := extrude_shape hd e hb
  have ha := hf.bounded he'.toSolid
  have ht := hf.trace he'.toSolid
  obtain ⟨_,h₁⟩ := ha.bound
  have hi := limit hd (ha.meas.comp (send_meas he hr hd b)) (fun x => h₁ _)
    (trace_send he hr hd hb ht hg)
  apply tendsto_nhds_unique (hf.limit he')
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with t hpos
  have hu : F.proj '' D = univ := eq_univ_of_forall fun y =>
    ⟨0,interior_subset hd.zero,Subsingleton.elim _ _⟩
  rw [split_layer he hr hd hb hpos ha,hu,show layer (univ : Set Y) t = ∅ by simp [layer],setIntegral_empty,add_zero]
  rfl

end Exterior

end Paper
end
