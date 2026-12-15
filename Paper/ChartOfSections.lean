module

public import Paper.FromPolynomials
public import Paper.ConeGeometry
public import Paper.ChartComparison
public import Paper.CommonReference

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

open Area ProbabilityTheory
variable [Nontrivial X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {π : X →L[ℝ] E} {M V : Set X} {T : Set E}
    {σ ν : Measure X} [IsFiniteMeasure σ] [SigmaFinite ν] {F : X → Measure E}

open FaceGrowth Cells
variable {I J : Type*} [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
    {G : Generators K L} {B : Family (ℝ × ℝ × E) I J}

/-! ## Constructing the chart for a single normal from the section densities -/

def distribution (G : Generators K L) (u : X) (π : X →L[ℝ] E)
    (B : Family (ℝ × ℝ × E) I J) (a b : ℝ) :=
  Patch.law volume (interior (G.closedFace u π a b)) (alongFace B.mass a b)

omit [Nontrivial X] [IsFiniteMeasure σ] [FiniteDimensional ℝ X] in
theorem patch_support {S : Set E} {f : E → ℝ} {c : ℝ≥0∞}
    (h : Patch S f) (hs : c • σ.map π = Patch.law volume S f) :
    ∀ᵐ x ∂σ, π x ∈ S := by
  have hc : c ≠ 0 := fun he => h.law_ne volume (by rw [← hs,he,zero_smul])
  have ha : ∀ᵐ y ∂Patch.law volume S f, y ∈ S :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem h.open_set.measurableSet)
  rwa [← hs,Measure.ae_ennreal_smul_measure_iff hc,
    ae_map_iff (p:=fun z => z ∈ S) π.continuous.measurable.aemeasurable h.open_set.measurableSet] at ha

namespace Generators.Axes
omit [Nontrivial X] [FiniteDimensional ℝ X]
variable (C : Axes G u π) {c : ℝ≥0∞} {ν₁ ν₂ ν₃ : Measure X}

def chart (hl : Fintype.card I + Module.finrank ℝ E = d-1)
    (h : Data (G.region u π) B.mass B.hessian) (hf : ∀ᵐ x ∂ν₁, x ∈ face K u)
    (h₁ : c • ν₁.map π = distribution G u π B 1 0)
    (h₂ : c • ν₂.map π = distribution G u π B 0 1)
    (h₃ : c • ν₃.map π = distribution G u π B 1 1) :
    Chart E I L ν₁ ν₂ ν₃ where
  S := G.region u π
  ρ := B.mass
  A := B.hessian
  F := interior (π '' face K u)
  G := interior (π '' face L u)
  proj := π
  lift := C.lift
  c := c
  lengths := hl
  data := h
  faces := C.inputs
  inverse := by
    rw [distribution,G.first_closed] at h₁
    filter_upwards [hf,patch_support (C.inputs.first h) h₁] with x hx hπ
    refine ⟨hπ, C.recover (G.positive (a:=1) (b:=0) zero_le_one le_rfl (by norm_num)) ?_⟩
    rwa [G.first_body]
  second := by
    intro z hz
    have hx : C.lift (0,1,z) ∈ face (G.body 0 1) u :=
      C.lift_face (G.positive le_rfl zero_le_one (by norm_num))
        (by rw [G.second_body]; exact interior_subset hz)
    rw [G.second_body] at hx
    exact hx.1
  left_law := by rwa [distribution,G.first_closed] at h₁
  right_law := by rwa [distribution,G.second_closed] at h₂
  total_law := by rwa [distribution,C.total_open] at h₃

end Generators.Axes

end Sections
end Paper
end
