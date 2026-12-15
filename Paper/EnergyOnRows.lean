module

public import Paper.ContactEnergy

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

/-! ## Integrability on a fixed face, with no bound uniform in the normal -/

theorem finite_energy (h : G.inside a b) (hu : u ∈ B.M)
    (hd : Data (G.region u B.split.project) (S.atNormal u).mass (S.atNormal u).hessian)
    (ω : Idx (Fin B.m) j → ℝ) :
    IntegrableOn (alongFace (weighted (S.atNormal u).mass (S.atNormal u).hessian ω) a b)
      (Generators.Axes.contact G u B.split.project a b) volume := by
  rcases le_or_gt j (Fintype.card (Fin B.m)) with hj|hj
  · obtain ⟨f,hf,he⟩ := hd.smooth ω hj
    have hc : Continuous (alongFace f a b) :=
      hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hk : IsCompact (G.closedFace u B.split.project a b) :=
      (Face.compact (G.window h).compact u).image B.split.project.continuous
    have hi := (hc.continuousOn.integrableOn_compact (μ:=volume) hk).mono_set
      (show Generators.Axes.contact G u B.split.project a b ⊆ _ from
        fun _ hz => interior_subset hz.1)
    exact Integrable.congr hi ((ae_restrict_mem (B.contact_meas h hu)).mono
      fun z hz => he (show (a,b,z) ∈ G.region u B.split.project from ⟨h,hz.1⟩))
  unfold alongFace weighted
  simp only [above_rank hj,mul_zero]
  exact integrable_zero _ _ _

theorem inner_integral (h : G.inside a b) (hu : u ∈ B.M)
    (hd : Data (G.region u B.split.project) (S.atNormal u).mass (S.atNormal u).hessian)
    (he : ∀ᵐ z ∂volume, S.Agreement u (a,b,z)) (α : B.form j) :
    (∫⁻ z in Generators.Axes.contact G u B.split.project a b,
      ENNReal.ofReal ((S.atNormal u).mass (a,b,z)) *
      ENNReal.ofReal (B.onFace (G.body a b) u a b α z)) =
    ENNReal.ofReal (FaceGrowth.mass volume (Generators.Axes.contact G u B.split.project a b)
      (weighted (S.atNormal u).mass (S.atNormal u).hessian (B.reduce u α)) a b) := by
  have hi := S.finite_energy h hu hd (B.reduce u α)
  have hp : 0 ≤ᵐ[volume.restrict (Generators.Axes.contact G u B.split.project a b)]
      alongFace (weighted (S.atNormal u).mass (S.atNormal u).hessian (B.reduce u α)) a b :=
    (ae_restrict_mem (B.contact_meas h hu)).mono fun z hz =>
      FaceGrowth.energy_nonneg hd _ (show (a,b,z) ∈ G.region u B.split.project from ⟨h,hz.1⟩)
  rw [FaceGrowth.mass,ofReal_integral_eq_lintegral_ofReal hi hp]
  apply lintegral_congr_ae
  filter_upwards [S.on_face h hu he α,ae_restrict_mem (B.contact_meas h hu)] with z hz hm
  have hn := hd.positive (a,b,z) ⟨h,hm.1⟩
  rw [hz,← ENNReal.ofReal_mul hn.le]
  rfl

end Series

end Band

end Coordinate

end Sections
end Paper
end
