module

public import Paper.RadialEnergy

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Y → Idx J p → ℝ} {β : X → Idx I p → ℝ} {γ : ℝ}

/-! ## Almost-everywhere regularity in radial coordinates -/

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem shape_on_cap (hd : Window D) (hp : Padded D a) (hu : ‖u‖ = 1) :
    ∀ᵐ z ∂Area.law D, 0 < ⟪z.1,u⟫ → DifferentiableAt ℝ (Gauge.normal D) z.2 ∧
      (Coef.mat d (shape D z.1 z.2)).PosSemidef := by
  obtain ⟨hr,hv⟩ := Frame.drop u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  rw [hu,inv_one,one_smul] at hv
  let H : Upper Y (ℝ ∙ u)ᗮ := ⟨Frame.onto _,u,hv,hr⟩
  exact H.almost_shape d hd hp

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem shape_ae (hd : Window D) (hp : Padded D a) :
    ∀ᵐ z ∂Area.law D, DifferentiableAt ℝ (Gauge.normal D) z.2 ∧
      (Coef.mat d (shape D z.1 z.2)).PosSemidef := by
  let E := sphere (0:Y) 1
  let U (u : E) := {y : Y | 0 < ⟪y,u.val⟫}
  have hc : E ⊆ ⋃ u, U u := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩
    exact real_inner_self_pos.mpr (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hy).trans_ne one_ne_zero))
  obtain ⟨S,hS⟩ := (isCompact_sphere (0:Y) 1).elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const (continuous_id.inner continuous_const)) hc
  filter_upwards [ae_all_iff.mpr (fun i : S => shape_on_cap d hd hp
    (mem_sphere_zero_iff_norm.mp i.val.property)),Area.supported hd] with z hz ht
  obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp (hS (mem_sphere_zero_iff_norm.mpr ht.1))
  exact hz ⟨u,hu⟩ he

theorem regular_ae [Nonempty I] (hd : Window D) (hp : Padded D a) :
    ∀ᵐ x ∂volume, R.RegularAt d D x := by
  have hu := shape_ae d hd hp
  rw [R.law_map hd hp] at hu
  have hh := ae_of_ae_map (((R.normal_continuous hd hp).prodMk
    (R.ray_continuous hd)).measurable.aemeasurable) hu
  rw [ae_withDensity_iff (R.area_continuous hd hp).measurable.ennreal_ofReal] at hh
  filter_upwards [hh] with x hx
  exact ⟨(hx (ENNReal.ofReal_pos.mpr (R.area_pos hd x)).ne').1,
    (hx (ENNReal.ofReal_pos.mpr (R.area_pos hd x)).ne').2⟩

open scoped Bochner.MovingFrame in
theorem form_ae [Nonempty I] (hd : Window D) (hp : Padded D a) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ (R.normal D) x ∧ (R.second D x).PosSemidef := by
  filter_upwards [R.regular_ae R.b hd hp] with x hx
  refine ⟨?_,hx.psd hd hp⟩
  have he : R.normal D = Gauge.normal D ∘ R.ray D := (funext (R.normal_ray hd hp)).symm
  rw [he]
  exact hx.regular.comp x ((R.ray_C1 hd hp).differentiable (by simp) x)

end NormalChart
end Paper
end
