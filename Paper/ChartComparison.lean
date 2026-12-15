module

public import Paper.PushLabels
public import Paper.MarkedLine
public import Paper.GrowthFactor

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

namespace FaceGrowth
open Cells Compound Label Area
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : Type*} [LinearOrder I] [Fintype I]
  {s γ ε t : ℝ} {p : ℕ} {P Q R : Set X} {N : ℕ} [NeZero N] {U : Rotation X N}

/-! ## Projecting the three conditional laws in a section chart -/

/-- The projected conditional laws use a common positive change of
reference measure. Its reciprocal is recorded as a multiplier.
Here F and G are the open projected relative interiors, so that
the inverse on the first face only needs to hold almost everywhere. -/
structure Chart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (I : Type*) [LinearOrder I] [Fintype I]
    (L : Set X) (ν₁ ν₂ ν₃ : Measure X) where
  S : Set (ℝ × ℝ × E)
  ρ : (ℝ × ℝ × E) → ℝ
  A : (ℝ × ℝ × E) → Matrix I I ℝ
  F : Set E
  G : Set E
  proj : X →L[ℝ] E
  lift : (ℝ × ℝ × E) →L[ℝ] X
  c : ℝ≥0∞
  lengths : Fintype.card I + Module.finrank ℝ E = Module.finrank ℝ X - 1
  data : Data S ρ A
  faces : Faces S F G
  inverse : ∀ᵐ x ∂ν₁, proj x ∈ F ∧ lift (point 1 0 (proj x)) = x
  second : ∀ z ∈ G, lift (point 0 1 z) ∈ L
  left_law : c • ν₁.map proj = Patch.law volume F (alongFace ρ 1 0)
  right_law : c • ν₂.map proj = Patch.law volume G (alongFace ρ 0 1)
  total_law : c • ν₃.map proj = Patch.law volume (F+G) (alongFace ρ 1 1)

variable {ν₁ ν₂ ν₃ : Measure X}

namespace Chart

variable (C : Chart E I L ν₁ ν₂ ν₃)

def integral (γ t : ℝ) (ω : Idx I p → ℝ) :=
  mass volume (moving C.lift L C.F C.G γ t)
    (SectionData.weighted C.ρ C.A ω) (γ*(1-t)) t

theorem compare (H : Extremal U s P Q) (hL : Convex ℝ L)
    (hc : Compare s (p₀ s P Q) (q₀ s P Q) (L₀ s P Q) 0 (prescribed L γ) ν₁ ν₂ ν₃)
    (hn : (mark C.lift L C.F γ).Nonempty) :
    Margin volume (mark C.lift L C.F γ) C.F C.G (alongFace C.ρ 1 0) (alongFace C.ρ 0 1)
      (alongFace C.ρ 1 1) s (margin s P Q) (Fintype.card I) := by
  have he : C.proj ⁻¹' mark C.lift L C.F γ =ᵐ[ν₁] prescribed L γ := by
    filter_upwards [C.inverse] with x hx
    exact propext (by simp [mark,prescribed,hx.1,hx.2])
  have ho := mark_open (T:=C.lift) (L:=L) (γ:=γ) C.faces.open_left
  have hh := Growth.projected_compare C.proj ho.measurableSet he hc C.c
  rw [C.left_law,C.right_law,C.total_law] at hh
  exact Growth.chart_margin H C.lengths (C.faces.first C.data) (C.faces.second C.data)
    (C.faces.both C.data) ho hn (mark_convex C.faces.convex_left hL) inter_subset_left hh

theorem growth (H : Extremal U s P Q) (hL : Convex ℝ L)
    (hc : Compare s (p₀ s P Q) (q₀ s P Q) (L₀ s P Q) 0 (prescribed L γ) ν₁ ν₂ ν₃)
    (hγ : 0 < γ) (ht : t ∈ Ioo (0:ℝ) 1) (hp : p < d-1) (ω : Idx I p → ℝ) :
    Growth.gain (d-1-p) (margin s P Q) γ t * C.integral γ 0 ω ≤ C.integral γ t ω := by
  rw [← C.lengths]
  exact on_face C.faces C.data hγ ht H.exponent (by rwa [C.lengths]) ω hL
    C.second (C.compare H hL hc)

end Chart

/-- Outside one null set, all times, degrees and form values can be tested
in any chart with the projected laws supplied by the section construction. -/
theorem almost_each [Nontrivial X] (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε) :
    let P' := primeLeft P R s ε
    let Q' := secondBody Q R ε
    let σ := common P' Q' (P'+Q')
    ∀ᵐ u ∂σ, ∀ C : Chart E I Q' (fiber σ P' u) (fiber σ Q' u) (fiber σ (P'+Q') u),
      ∀ p : ℕ, p < d-1 → ∀ ω : Idx I p → ℝ, ∀ t ∈ Ioo (0:ℝ) 1,
        Growth.gain (d-1-p) (margin s P Q) γ t * C.integral γ 0 ω ≤ C.integral γ t ω := by
  dsimp only
  filter_upwards [proposition_4_2 H h] with u hu
  intro C p hp ω t ht
  exact C.growth H (h.bodies H).windows.2.convex hu (zero_lt_one.trans h.dilation) ht hp ω

end FaceGrowth
end Paper
end
