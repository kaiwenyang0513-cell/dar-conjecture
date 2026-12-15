module

public import Paper.GraphIntegral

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

namespace Series
variable {B} (S : B.Series)
open Cells FaceGrowth

open Matrix SectionData
open scoped MatrixOrder

/-! ## Restriction to the mark and substitution of the exterior Hessian -/

theorem contact_integral (h : G.inside a b) (hu : u ∈ B.M) (w : X → ℝ≥0∞)
    (hw : w u ≠ ∞) (α : X → B.form j) :
    (∫⁻ z, S.sheet a b u z *
      B.integrand (G.body a b) w α (u,B.record u (a,b,z))) =
    w u * ∫⁻ z in Generators.Axes.contact G u B.split.project a b,
      ENNReal.ofReal ((S.atNormal u).mass (a,b,z)) *
      ENNReal.ofReal (B.onFace (G.body a b) u a b (α u) z) := by
  have hc : Convex ℝ (G.closedFace u B.split.project a b) :=
    (Face.convex (G.window h).convex _).linear_image B.split.project.toLinearMap
  have hf := measure_eq_zero_iff_ae_notMem.mp (hc.addHaar_frontier volume)
  rw [← lintegral_const_mul' _ _ hw,← lintegral_indicator (B.contact_meas h hu)]
  apply lintegral_congr_ae
  filter_upwards [hf] with z hz
  have he : u ∈ B.valid (a,b,z) ↔ z ∈ interior (G.closedFace u B.split.project a b) := by
    refine ⟨fun hv => ?_,fun hi => ⟨hu,h,interior_subset hi⟩⟩
    exact by_contradiction fun hn => hz ⟨subset_closure hv.2.2,hn⟩
  rw [sheet,integrand]
  by_cases hm : u ∈ B.valid (a,b,z)
  · rw [indicator_of_mem hm]
    by_cases hi : B.record u (a,b,z) ∈ interior L
    · rw [indicator_of_mem hi,indicator_of_mem ((B.contact_iff h hu).mpr ⟨he.mp hm,hi⟩)]
      exact mul_left_comm _ _ _
    rw [indicator_of_notMem hi,indicator_of_notMem
      (fun hc => hi ((B.contact_iff h hu).mp hc).2),mul_zero,mul_zero]
  rw [indicator_of_notMem hm,indicator_of_notMem
    (fun hc => hm (he.mpr ((B.contact_iff h hu).mp hc).1)),zero_mul]

theorem on_face (h : G.inside a b) (hu : u ∈ B.M) (he : ∀ᵐ z ∂volume, S.Agreement u (a,b,z))
    (α : B.form j) :
    ∀ᵐ z ∂volume.restrict (Generators.Axes.contact G u B.split.project a b),
      B.onFace (G.body a b) u a b α z =
      energy ((S.atNormal u).hessian (a,b,z)) (B.reduce u α) := by
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (B.contact_meas h hu)] with z hz hm
  have hv : u ∈ B.active (a,b,z) := ⟨hu,h,hm.1⟩
  obtain ⟨hd,hh⟩ := hz hv
  have he' : (S.atNormal u).hessian (a,b,z) = B.actual (a,b,z) (B.split.slope u) := by
    rw [hh,actual,B.right_hessian (B.active_valid _ hv) hd]
    rfl
  rw [he']
  exact B.energy_formula hv hd α

end Series

end Band

end Coordinate

end Sections
end Paper
end
