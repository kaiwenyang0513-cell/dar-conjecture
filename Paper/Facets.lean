module

public import Paper.FacetMeasure
public import Paper.SpatialFormula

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

/-! ## Facets carry counting measure before the graph Jacobian -/

omit [BorelSpace X] in
theorem facet_ref (h : B.m = 0) (hu : u ∈ B.M) :
    B.ref = Measure.dirac (B.split.slope u) := by
  let : Subsingleton (Rn B.m) := by rw [h]; infer_instance
  have he : B.ref univ = 1 := by
    rw [ref,Upper.reference,Measure.restrict_apply_univ]
    exact B.chart.facet_mass (B.total_regular ⟨u,hu⟩) ⟨_,u,hu,rfl⟩
  have hi : (id : Rn B.m → Rn B.m) = fun _ => B.split.slope u := Subsingleton.elim _ _
  calc
    B.ref = B.ref.map id := Measure.map_id.symm
    _ = Measure.dirac (B.split.slope u) := by rw [hi,Measure.map_const,he,one_smul]

theorem facet_raw (h : B.m = 0) (hu : u ∈ B.M) : B.raw = Measure.dirac u := by
  rw [raw,B.facet_ref h hu,Measure.map_dirac,B.decode_slope hu]

theorem Series.facet_density {B : Band G} (S : B.Series) (h : B.m = 0) (hu : u ∈ B.M)
    (p : Param B.k) : (S.atNormal u).mass p = 1 ∧ (S.atNormal u).hessian p = 0 := by
  have hh := S.normalized
  rw [B.facet_ref h hu] at hh
  have ha : (S.atNormal u).mass B.hub = 1 := by simpa [Series.atNormal] using hh
  have h₁ := (S.atNormal u).mass_scale B.hub 0
  have h₂ := (S.atNormal u).mass_scale p 0
  simp only [zero_smul,Fintype.card_fin,h,pow_zero,one_mul,ha] at h₁ h₂
  refine ⟨h₂.symm.trans h₁,?_⟩
  ext i
  exact (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim

end Band

end Coordinate

end Sections
end Paper
end
