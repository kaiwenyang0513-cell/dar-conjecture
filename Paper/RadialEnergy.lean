module

public import Paper.RadialForm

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

/-! ## The possibly degenerate energy of a spatial form -/

def radialPull (D : Set Y) (α : Y → Idx J p → ℝ) :=
  pullField R.e.toBasis d.toBasis (R.normal D) α

def radialDensity (K L D : Set Y) (β : X → Idx I p → ℝ) (x : X) :=
  ENNReal.ofReal ((gap K L (R.normal D x))^(p+1) * R.area D x) *
    cost (lift p (R.second D x)) (β x)

def radialEnergy (K L D : Set Y) (β : X → Idx I p → ℝ) :=
  ∫⁻ x in R.contactDomain D L, R.radialDensity K L D β x

omit [FiniteDimensional ℝ X] in
theorem radialPull_measurable (hd : Window D) (hp : Padded D a) (ha : Measurable α) :
    Measurable (R.radialPull d D α) :=
  measurable_field _ _ (R.normal_continuous hd hp).measurable ha

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem second_measurable (D : Set Y) (i j : I) :
    Measurable (fun x => R.second D x i j) := by
  have hc : Continuous (fun p : (X →L[ℝ] Y) × (X →L[ℝ] Y) =>
      ⟪p.1 (R.e i),p.2 (R.e j)⟫) :=
    (continuous_fst.clm_apply continuous_const).inner (continuous_snd.clm_apply continuous_const)
  exact hc.measurable.comp ((measurable_fderiv ℝ (R.ray D)).prodMk
    (measurable_fderiv ℝ (R.normal D)))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem density_measurable (hk : Window K) (hl : Window L) (hd : Window D)
    (hp : Padded D a) (hb : Measurable β) : Measurable (R.radialDensity K L D β) := by
  have hg : Continuous (fun x => gap K L (R.normal D x)) :=
    (hl.continuous.sub hk.continuous).comp (R.normal_continuous hd hp)
  exact ((hg.pow (p+1)).mul (R.area_continuous hd hp)).measurable.ennreal_ofReal.mul
    (measurable_cost (measurable_lift (M:=R.second D) (R.second_measurable D) p) hb)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem spherical_measurable (hk : Window K) (hl : Window L) (D : Set Y)
    (ha : Measurable α) (γ : ℝ) : Measurable (Coordinate.density d K L D γ α) := by
  have hm : Measurable (fun z : Y × Y => shape D z.1 z.2) :=
    (show Continuous (fun q : (Y →L[ℝ] Y) × (Y →L[ℝ] Y) => q.1.comp q.2)
      from continuous_fst.clm_comp continuous_snd).measurable.comp
      (((measurable_fderiv ℝ (Gauge.normal D)).comp measurable_snd).prodMk
        (tangent_continuous.measurable.comp measurable_fst))
  have hc : Continuous (fun q : (Y →L[ℝ] Y) × (Idx J p → ℝ) =>
      Compound.energy (Coef.mat d q.1) q.2) := by
    have hs : Continuous (fun q : (Y →L[ℝ] Y) × (Idx J p → ℝ) =>
        lift p (Coef.mat d q.1)) :=
      continuous_matrix fun i j => (Coef.minor_cont d i j).comp continuous_fst
    exact continuous_snd.dotProduct (hs.matrix_mulVec continuous_snd)
  have hg : Measurable (fun z : Y × Y =>
      ENNReal.ofReal ((ht L z.1 - γ * ht K z.1)^(p+1))) :=
    (((hl.continuous.comp continuous_fst).sub
      (continuous_const.mul (hk.continuous.comp continuous_fst))).pow _).measurable.ennreal_ofReal
  have hh := (hc.measurable.comp (hm.prodMk (ha.comp measurable_fst))).ennreal_ofReal
  have hS : MeasurableSet ((Prod.snd : Y × Y → Y) ⁻¹' interior L) :=
    isOpen_interior.measurableSet.preimage measurable_snd
  exact hg.mul (hh.indicator hS)

end NormalChart
end Paper
end
