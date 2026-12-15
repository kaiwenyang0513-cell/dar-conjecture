module

public import Paper.SphericalGrowth
public import Paper.FinalReduction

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

open Area FaceGrowth
variable [Nontrivial X] {p : ℕ} {t : ℝ}

open Matrix
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] (c : OrthonormalBasis I ℝ X)

/-! ## The two §8 inequalities stated on measurable normal forms -/

def NormalBounds (K L : Set X) (p : ℕ) (γ T : ℝ) :=
  ∃ (α : X → Idx I p → ℝ) (h₀ : ℝ), Measurable α ∧ 0 < h₀ ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), normalIntegral c K L γ t α ≤
      ENNReal.ofReal (((1-t)/(1-T))^(d-1-p)*h₀)) ∧
    (normalIntegral c K L γ 0 α ≠ ∞ → ENNReal.ofReal h₀ ≤ normalIntegral c K L γ 0 α)

theorem to_limits (G : Generators K L) (hγ : 0 < γ) {T : ℝ}
    (ht : T < 1) (h : NormalBounds c K L p γ T) : LimitInequalities K L p γ T := by
  obtain ⟨α,h₀,ha,hp,hu,hi⟩ := h
  obtain ⟨W,hW⟩ := normal_representation c G ha hγ
  refine ⟨W,h₀,hp,?_,?_⟩
  · filter_upwards [hu,ae_restrict_mem measurableSet_Ioo] with t hh hm
    rwa [hW t ⟨hm.1.le,hm.2.trans ht⟩]
  rw [hW 0 ⟨le_rfl,zero_lt_one⟩]
  exact hi

end Coordinate
end Sections

open Sections Sections.Coordinate

theorem B_of_normal_bounds
    (limits : ∀ (m N : ℕ) [NeZero N] [Nontrivial (Rn m)] (U : Rotation (Rn m) N)
      (s : ℝ) (P Q : Set (Rn m)), Extremal U s P Q →
      ∀ (γ ε : ℝ) (R : Set (Rn m)), Admissible U P Q R s γ ε →
        ∃ p : ℕ, p < m-1 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
          NormalBounds (EuclideanSpace.basisFun (Fin m) ℝ)
            (primeLeft P R s ε) (secondBody Q R ε) p γ T) :
    TheoremB := by
  apply B_of_limits
  intro m N _ _ U s P Q H γ ε R h
  obtain ⟨G⟩ := generators H h
  obtain ⟨p,hp,he⟩ := limits m N U s P Q H γ ε R h
  refine ⟨p,hp,?_⟩
  filter_upwards [he,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with T ht hT
  exact to_limits _ G (zero_lt_one.trans h.dilation) hT.2 ht

end Paper
end
