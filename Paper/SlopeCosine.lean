module

public import Paper.DualSlope
public import Paper.AreaBrunn
public import Paper.SlopeTranslations
public import Paper.RootChange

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Area
namespace Upper
variable (H : Upper X Y)

/-! ## The degree-zero section measure as a weighted normal measure -/

def liftSlope (w : Y) := ‖H.direction w‖⁻¹ • H.direction w

omit [FiniteDimensional ℝ Y] in
theorem slope_measurable : Measurable H.slope :=
  (continuous_id.inner continuous_const).measurable.inv.smul H.F.proj.continuous_of_finiteDimensional.measurable

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem lift_measurable : Measurable H.liftSlope :=
  H.direction_continuous.norm.measurable.inv.smul H.direction_continuous.measurable

variable [Nontrivial X]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem lift_slope (hd : Window D) :
    H.liftSlope ∘ H.slope =ᵐ[(marginal D).withDensity H.cos] id := by
  rw [EventuallyEq,ae_withDensity_iff H.cos_meas]
  filter_upwards [on_sphere hd] with u hu
  intro hp
  have he : 0 < ⟪u,H.e⟫ := by
    by_contra! hn
    exact hp (by simp [cos,Frame.cosine,hn])
  rw [Function.comp_apply,liftSlope,H.direction_slope he,norm_smul,hu,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he),inv_smul_smul₀ (inv_pos.mpr he).ne',id]

theorem slope_mass (hd : Rounded D) (hw : Window D) :
    ((marginal D).withDensity H.cos).map H.slope = H.measure D := by
  ext O ho
  have hp := H.pull_measurable hd ho
  have hs : H.pull D O ⊆ H.F.proj '' D := fun _ hx => interior_subset hx.1
  have hr : volume (H.pull D O) = volume.restrict (H.F.proj '' D) (H.pull D O) := by
    rw [Measure.restrict_apply hp,inter_eq_self_of_subset_left hs]
  rw [H.apply hd ho,hr,← H.projection hw,Measure.map_apply H.project_meas hp,
    Measure.map_apply H.slope_measurable ho,withDensity_apply _ (H.slope_measurable ho),
    marginal,Measure.fst,setLIntegral_map (H.slope_measurable ho) H.cos_meas measurable_fst,
    ← withDensity_apply _ (measurable_fst (H.slope_measurable ho))]
  apply measure_congr
  filter_upwards [H.weighted_support hw] with z hz
  apply propext
  change H.slope z.1 ∈ O ↔ H.F.proj z.2 ∈ H.base D ∧ H.grad D (H.F.proj z.2) ∈ O
  rw [H.grad_eq hd hz.2.2 hz.2.1,and_iff_right (H.over_interior hd hz.2.2 hz.2.1)]

theorem zero_bm (hm : 0 < finrank ℝ Y) (hk : Rounded K) (hl : Rounded L) :
    RootOrder (finrank ℝ Y) (H.measure K) (H.measure L) (H.measure (K+L)) := by
  obtain ⟨x,hx⟩ := hk.move
  obtain ⟨y,hy⟩ := hl.move
  have hh := (area_bm hm H.rank hx hy).weight H.cos_meas (fun _ => ENNReal.ofReal_ne_top)
  have he := hh.map H.slope_measurable H.lift_measurable (H.lift_slope hx) (H.lift_slope hy)
  rwa [H.slope_mass (hk.translate _) hx,H.slope_mass (hl.translate _) hy,
    H.slope_mass ((hk.translate _).add (hl.translate _)) (hx.add hy),translate_sum,
    H.translate hk,H.translate hl,H.translate (hk.add hl)] at he

end Upper

end Sections
end Paper
end
