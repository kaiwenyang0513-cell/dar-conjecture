module

public import Paper.RadialRegularity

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

/-! ## Radial energy of a pullback, including degenerate curvature -/

variable [Nonempty I]

theorem spherical_eq (hk : Window K) (hl : Window L) (hd : Window D) (hp : Padded D a)
    (hγ : 0 < γ) (ha : Measurable α) :
    spherical d K L D γ α =
      R.radialEnergy (γ • K) L D (R.radialPull d D α) := by
  rw [spherical,R.law_chart hd hp (spherical_measurable d hk hl D ha γ),radialEnergy,
    ← lintegral_indicator (R.contact_open hd L).measurableSet]
  apply lintegral_congr_ae
  filter_upwards [R.regular_ae d hd hp] with x hx
  by_cases h : R.ray D x ∈ interior L
  · rw [indicator_of_mem (show x ∈ R.contactDomain D L from h),Coordinate.density,
      indicator_of_mem h,radialDensity]
    have hv : cost (lift p (R.second D x)) (R.radialPull d D α x) =
        ENNReal.ofReal (Compound.energy (R.curvature d D x) (α (R.normal D x))) :=
      hx.cost hd hp _
    rw [hv,gap,Face.height_scale hk.toSolid hγ.le,curvature,mul_comm _ (R.area D x),
      ENNReal.ofReal_mul (R.area_pos hd x).le,mul_assoc]
  rw [indicator_of_notMem (show x ∉ R.contactDomain D L from h),Coordinate.density,
    indicator_of_notMem h,mul_zero,mul_zero]

theorem interpolate_eq (hk : Window K) (hl : Window L) (hγ : 0 < γ) (ht : t ∈ Ico 0 1)
    (hp : Padded (Equality.blend (γ • K) L t) a) (ha : Measurable α) :
    normalIntegral d K L γ t α =
      R.radialEnergy (γ • K) L (Equality.blend (γ • K) L t)
        (R.radialPull d (Equality.blend (γ • K) L t) α) := by
  have he : interpolated K L γ t = Equality.blend (γ • K) L t := by
    rw [interpolated,Equality.blend,smul_smul,mul_comm γ]
  rw [normalIntegral,he]
  exact R.spherical_eq d hk hl (Equality.blend_window (hk.smul hγ) hl
    (Ico_subset_Icc_self ht)) hp hγ ha

theorem initial_eq (hk : Window K) (hl : Window L) (hγ : 0 < γ) (hp : Padded (γ • K) a)
    (ha : Measurable α) : normalIntegral d K L γ 0 α =
      R.radialEnergy (γ • K) L (γ • K) (R.radialPull d (γ • K) α) := by
  have he := Equality.blend_zero (γ • K) hl.ne
  simpa only [he] using R.interpolate_eq d hk hl hγ ⟨le_rfl,zero_lt_one⟩ (he.symm ▸ hp) ha

end NormalChart
end Paper
end
