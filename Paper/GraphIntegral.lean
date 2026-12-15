module

public import Paper.GraphMatrix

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

open Matrix
open scoped MatrixOrder

/-! ## Nonnegative graph integrals, allowing nonintegrable input forms -/

def integrand (D : Set X) (w : X → ℝ≥0∞) (α : X → B.form j) (t : X × X) :=
  w t.1 * (interior L).indicator
    (fun x => ENNReal.ofReal (energy (B.spatialAt D x) (α t.1))) t.2

def integral [Nontrivial X] (D : Set X) (w : X → ℝ≥0∞) (α : X → B.form j) :=
  ∫⁻ t in B.M ×ˢ univ, B.integrand D w α t ∂Area.law D

theorem integrand_meas (D : Set X) {w : X → ℝ≥0∞} {α : X → B.form j}
    (hw : Measurable w) (ha : Measurable α) : Measurable (B.integrand D w α) := by
  let T := Horizontal B.k B.m
  have hc : Continuous (fun p : (T →L[ℝ] T) × B.form j =>
      energy (Coef.mat B.horizontalBasis p.1) p.2) := by
    have hs : Continuous (fun p : (T →L[ℝ] T) × B.form j =>
        Compound.lift j (Coef.mat B.horizontalBasis p.1)) :=
      continuous_matrix fun i l => (Coef.minor_cont B.horizontalBasis i l).comp continuous_fst
    exact continuous_snd.dotProduct (hs.matrix_mulVec continuous_snd)
  have hh : Measurable fun t : X × X =>
      ENNReal.ofReal (energy (B.spatialAt D t.2) (α t.1)) :=
    (hc.measurable.comp (((measurable_fderiv ℝ (B.full.grad D)).comp
      (B.full.F.proj.continuous_of_finiteDimensional.measurable.comp measurable_snd)).prodMk
      (ha.comp measurable_fst))).ennreal_ofReal
  have he : B.integrand D w α = fun t : X × X => w t.1 *
      (Prod.snd ⁻¹' interior L).indicator
        (fun p => ENNReal.ofReal (energy (B.spatialAt D p.2) (α p.1))) t := by
    funext t
    by_cases ht : t.2 ∈ interior L <;> simp [integrand,ht]
  rw [he]
  exact (hw.comp measurable_fst).mul
    (hh.indicator (isOpen_interior.measurableSet.preimage measurable_snd))

def onFace (D : Set X) (u : X) (a b : ℝ) (α : B.form j) (z : Rn B.k) :=
  energy (B.spatialAt D (B.record u (a,b,z))) α

omit [BorelSpace X] in
theorem contact_iff (h : G.inside a b) (hu : u ∈ B.M) :
    z ∈ Generators.Axes.contact G u B.split.project a b ↔
    z ∈ interior (G.closedFace u B.split.project a b) ∧ B.record u (a,b,z) ∈ interior L := by
  have hc (hz : z ∈ interior (G.closedFace u B.split.project a b)) :
      u ∈ B.valid (a,b,z) := ⟨hu,h,interior_subset hz⟩
  constructor
  · rintro ⟨hz,x,⟨hx,hi⟩,he⟩
    exact ⟨hz,by rwa [B.record_agrees (hc hz) hx he]⟩
  rintro ⟨hz,hi⟩
  obtain ⟨hx,he⟩ := B.record_face (hc hz)
  exact ⟨hz,_,⟨hx,hi⟩,he⟩

theorem contact_meas (h : G.inside a b) (hu : u ∈ B.M) :
    MeasurableSet (Generators.Axes.contact G u B.split.project a b) := by
  have he : Generators.Axes.contact G u B.split.project a b =
      interior (G.closedFace u B.split.project a b) ∩
        (fun z => B.record u (a,b,z)) ⁻¹' interior L :=
    Set.ext fun _ => B.contact_iff h hu
  rw [he]
  exact isOpen_interior.measurableSet.inter (isOpen_interior.measurableSet.preimage
    (B.measurable_lift measurable_const
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

end Band

end Coordinate

end Sections
end Paper
end
