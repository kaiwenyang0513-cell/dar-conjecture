module

public import Paper.TestedSlopes
public import Paper.SlopeCosine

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open Area

/-! ## Reducing the density assertion to the scalar joint measures -/

def ScalarRoots : Prop :=
  ∀ (K L : Set X), Rounded K → Rounded L →
  ∀ (O : Set Y), MeasurableSet O → Bornology.IsBounded O →
  ∀ p < Fintype.card I, ∀ (ω : Idx I p → ℝ), Simple ω →
  RootOrder (Fintype.card I - p) ((H.scalar b K ω).restrict O)
    ((H.scalar b L ω).restrict O) ((H.scalar b (K+L) ω).restrict O)

theorem roots_of_scalar (h : H.ScalarRoots b) : H.Roots b := by
  intro K L hk hl O ho hO ν hν p hp ω hω A B C ha hb hc
  have := H.scalar_finite b hk ω ho hO
  have := H.scalar_finite b hl ω ho hO
  obtain ⟨h₁,h₁'⟩ := H.scalar_field b hk ω ho hO ha
  obtain ⟨h₂,h₂'⟩ := H.scalar_field b hl ω ho hO hb
  obtain ⟨h₃,h₃'⟩ := H.scalar_field b (hk.add hl) ω ho hO hc
  exact (h K L hk hl O ho hO p hp ω hω).densities (Nat.sub_pos_of_lt hp)
    (eval_meas ha.meas ω) (eval_meas hb.meas ω) h₁ h₂ h₃ h₁' h₂' h₃'

end Upper

end Sections
end Paper
end
