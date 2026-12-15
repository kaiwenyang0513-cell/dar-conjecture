module

public import Paper.ExteriorJacobian
public import Paper.TiltSliceRoots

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

/-! ## The root inequality of Lemma 5.1 in every degree below the top -/

open Tilted

theorem scalar_roots : H.ScalarRoots b := by
  intro K L hk hl O ho hO p hp ω hω
  obtain ⟨E,hE,c,hc,he⟩ := H.simple_formula b hp.le hω
  have hdim : finrank ℝ Eᗮ = Fintype.card I - p := by
    have hh := E.finrank_add_finrank_orthogonal
    rw [hE,finrank_eq_card_basis b.toBasis] at hh
    omega
  have hi : 0 < finrank ℝ Eᗮ := hdim.symm ▸ Nat.sub_pos_of_lt hp
  have hk' := H.scalar_finite b hk ω ho hO
  have hl' := H.scalar_finite b hl ω ho hO
  rw [he K hk] at hk'
  rw [he L hl] at hl'
  rw [he K hk,he L hl,he _ (hk.add hl),← hdim]
  exact (Planes.along E).joint_root H hi hk hl hc ho

theorem roots : H.Roots b := H.roots_of_scalar b (H.scalar_roots b)

end Upper

end Sections
end Paper
end
