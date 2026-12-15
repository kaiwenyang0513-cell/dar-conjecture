module

public import Paper.CosineProjection
public import Paper.Disintegrate
public import Paper.GraphSlope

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

/-! ## The mass at one normal equals the volume of the exposed face -/

theorem only_normal (hd : Window D) (hu : ‖u‖ = 1) :
    ∀ᵐ z ∂law D, z.2 ∈ face D u → z.1 = u := by
  have hm : MeasurableSet {z : X × X | z.2 ∈ face D u → z.1 = u} := by
    simp only [imp_iff_not_or,ofPred_or]
    exact (measurable_snd (Face.compact hd.compact _).measurableSet).compl.union
      (isClosed_eq continuous_fst continuous_const).measurableSet
  rw [as_map hd,ae_map_iff (point_meas hd).aemeasurable hm]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_of_ae (unitNormals volume hd).normal] with y hy
  intro hx
  have hh : u ∈ sectionOf (ballRef X) := (ball_height _).trans hu
  exact ((hy _ hh).mp hx.2).symm

end Area

namespace Sections.Upper
variable [Nontrivial X]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (H : Upper X Y)

open Area

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem vertical_mass (D : Set X) :
    H.weighted D (Prod.fst ⁻¹' {H.e}) = marginal D {H.e} := by
  have hm : MeasurableSet ((Prod.fst : X × X → X) ⁻¹' {H.e}) :=
    measurable_fst (measurableSet_singleton _)
  rw [weighted,withDensity_apply _ hm,marginal,Measure.fst_apply (measurableSet_singleton _)]
  calc
    _ = ∫⁻ _ in Prod.fst ⁻¹' {H.e}, (1:ℝ≥0∞) ∂law D := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      have he : z.1 = H.e := hz
      simp [cos,Frame.cosine,he,H.normal.unit]
    _ = _ := by rw [setLIntegral_const,one_mul]

theorem atom (hd : Window D) :
    marginal D {H.e} = volume (H.F.proj '' face D H.e) := by
  let S := H.F.proj '' face D H.e
  have hm : MeasurableSet S :=
    ((Face.compact hd.compact _).image H.F.proj.continuous_of_finiteDimensional).measurableSet
  have hsub : S ⊆ H.F.proj '' D := image_mono fun _ hx => hx.1
  have he : (Prod.fst ⁻¹' {H.e}) =ᵐ[H.weighted D] H.project ⁻¹' S := by
    have hn := (withDensity_absolutelyContinuous (law D) (fun z => H.cos z.1)).ae_le
      (Area.only_normal hd H.normal.unit)
    filter_upwards [H.weighted_support hd,hn] with z hz hn'
    apply propext
    change z.1 = H.e ↔ H.F.proj z.2 ∈ S
    constructor
    · intro hh
      have hx := hz.2.1
      rw [hh] at hx
      exact mem_image_of_mem _ hx
    · rintro ⟨x,hx,hp⟩
      have hu : 0 < ⟪H.e,H.e⟫ := by rw [real_inner_self_eq_norm_sq,H.normal.unit,one_pow];norm_num
      have hx' := H.graph_eq hd.toSolid hu hx
      rw [hp,H.graph_eq hd.toSolid hz.2.2 hz.2.1] at hx'
      exact hn' (hx'.symm ▸ hx)
  rw [← H.vertical_mass,measure_congr he,← Measure.map_apply H.project_meas hm,
    H.projection hd,Measure.restrict_apply hm,inter_eq_left.mpr hsub]

end Sections.Upper
end Paper
end
