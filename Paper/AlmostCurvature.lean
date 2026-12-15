module

public import Paper.CosineProjection
public import Paper.SphericalMatrix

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

namespace Upper
variable (H : Upper X Y)
variable [Nontrivial X]
open Area

/-! ## Almost everywhere existence of the second fundamental form on the boundary -/

theorem almost_graph (hd : Window D) (ha : Padded D a) :
    ∀ᵐ z ∂law D, 0 < ⟪z.1,H.e⟫ → DifferentiableAt ℝ (H.grad D) (H.F.proj z.2) := by
  have hr : Rounded D := ⟨hd.toSolid,_,ha⟩
  have hh : ∀ᵐ x ∂(H.weighted D).map H.project,
      x ∈ H.base D → DifferentiableAt ℝ (H.grad D) x := by
    rw [H.projection hd]
    exact ae_restrict_of_ae (H.ae_twice hr)
  have he := ae_of_ae_map H.project_meas.aemeasurable hh
  rw [weighted,ae_withDensity_iff (show Measurable (fun z : X × X => H.cos z.1)
    from H.cos_meas.comp measurable_fst)] at he
  filter_upwards [Area.supported hd,he] with z hz he'
  intro ht
  exact he' (ENNReal.ofReal_pos.mpr (ht.trans_le (le_max_right _ _))).ne'
    (H.over_interior hr ht hz.2)

theorem almost_shape {J : Type*} [LinearOrder J] [Fintype J] (c : OrthonormalBasis J ℝ X)
    (hd : Window D) (ha : Padded D a) :
    ∀ᵐ z ∂law D, 0 < ⟪z.1,H.e⟫ →
      DifferentiableAt ℝ (Gauge.normal D) z.2 ∧
      (Coef.mat c (shape D z.1 z.2)).PosSemidef := by
  filter_upwards [H.almost_graph hd ha,Area.supported hd] with z hz ht
  intro he
  exact ⟨(H.gauss_derivative hd ha ht.1 ht.2 he (hz he)).1,
    H.positive_shape c (stdOrthonormalBasis ℝ Y) hd ha ht.1 ht.2 he (hz he)⟩

end Upper

end Sections
end Paper
end
