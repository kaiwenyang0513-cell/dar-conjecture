module

public import Paper.RayFields
public import Paper.BandNormalized
public import Paper.ExteriorRoots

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

/-! ## Root tests for densities, on the intersection of two interior label sets -/

namespace Series
variable {B} (S : B.Series)

theorem products (p q : Param B.k)
    (hj : j < Fintype.card (Fin B.m)) (F : Matrix (Fin B.m) (Fin j) ℝ) :
    ∀ᵐ w ∂B.ref.restrict (B.overlap p q),
      (S.family w).rootTest F p + (S.family w).rootTest F q ≤ (S.family w).rootTest F (p+q) := by
  rcases (B.overlap p q).eq_empty_or_nonempty with he|he
  · simp [he]
  let : IsFiniteMeasure B.ref := B.finite_ref S.nonempty
  obtain ⟨hp,hq⟩ := B.valid_pair he
  have h₁ := (S.signed hj.le hp).restrict (inter_subset_left.trans (B.inner_subset p)
    : B.overlap p q ⊆ _) (G:=B.chart.sectionMatrix B.frame (B.sliceAt p) j) (fun _ _ _ => rfl)
  have h₂ := (S.signed hj.le hq).restrict (inter_subset_right.trans (B.inner_subset q)
    : B.overlap p q ⊆ _) (G:=B.chart.sectionMatrix B.frame (B.sliceAt q) j) (fun _ _ _ => rfl)
  have h₃ := S.paired_field he hj.le ⟨1,fun _ => zero_lt_one⟩
  simp only [Family.pair,Pi.one_apply,one_smul] at h₃
  exact B.chart.roots B.frame _ _ (B.regular hp) (B.regular hq) _ (B.overlap_measurable p q) (B.overlap_bounded p q)
    B.ref j hj _ ⟨F,rfl⟩ _ _ _ h₁ h₂ h₃

end Series

end Band

end Coordinate

end Sections
end Paper
end
