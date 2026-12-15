module

public import Paper.TimeMarginal
public import Paper.SpatialNull
public import Paper.SpatialCost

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

open Equality Compound Sweep
variable {T M : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → ℝ≥0∞}

open Sections.Coordinate
variable [Nonempty I] {J : Type*} [LinearOrder J] [Fintype J] {d : OrthonormalBasis J ℝ Y}
    {γ : ℝ} {β α b₀ : Y → Idx J p → ℝ}

/-! ## One form on the sphere and the almost-everywhere upper estimate of §8.3 -/

variable {R}

theorem Track.common_form (h : R.Track (γ • K) L T) (G : Generators K L)
    (hγ : 0 < γ) (H : Solution d (γ • K) L T β) {l : ℕ}
    (hu : OnTimes d (γ • K) L T l r β) :
    ∃ α : Y → Idx J p → ℝ, Measurable α ∧
      ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        let D := blend (γ • K) L s
        (R.spatialPull d D β =ᵐ[volume.restrict (R.contactDomain D L)] R.radialPull d D α) ∧
        R.pulledEnergy d (γ • K) L s α ≤ ENNReal.ofReal (((1-s)/(1-T))^l*r) := by
  obtain ⟨α,ha,he⟩ := h.factor G hγ H
  obtain ⟨a,c,M,hc⟩ := H.controls
  refine ⟨α,ha,?_⟩
  filter_upwards [h.null_slices (hc.regular.and he),h.marginal_ae H.meas hu,
    ae_restrict_mem measurableSet_Ioo] with s hs hb hi
  have hd := h.toTube.window (h.toTube.in_bounds (Ioo_subset_Icc_self hi))
  let D := blend (γ • K) L s
  have hr : R.spatialPull d D β =ᵐ[volume.restrict (R.contactDomain D L)] R.radialPull d D α := by
    filter_upwards [hs,ae_restrict_mem (R.contact_open hd L).measurableSet] with x hx hV
    exact h.restrict_form d (z:=(s,x)) ⟨hi,hV⟩ hx.1 hx.2
  refine ⟨hr,le_trans ?_ hb⟩
  apply lintegral_mono_ae
  filter_upwards [hs,hr,ae_restrict_mem (R.contact_open hd L).measurableSet] with x hx he' hV
  have ht := h.spatial_density d (z:=(s,x)) ⟨hi,hV⟩ hx.1 β
  change R.radialDensity (γ • K) L D (R.radialPull d D α) x ≤ _
  exact le_trans (le_of_eq (congrArg (fun b => ENNReal.ofReal
    ((gap (γ • K) L (R.normal D x))^(p+1) * R.area D x) *
      cost (lift p (R.second D x)) b) he'.symm)) ht

end NormalChart
end Paper
end
