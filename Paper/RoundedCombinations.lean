module

public import Paper.InnerMatrix
public import Paper.CompactMatrix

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

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

/-! ## A fixed ball summand for each nonzero nonnegative combination -/

variable {n : ℕ} [NeZero n] {Z : Fin n → Set X} {c : Fin n → ℝ}

omit [FiniteDimensional ℝ X] [NeZero n] in
theorem pad_sum (hz : ∀ i, Rounded (Z i)) (hc : 0 ≤ c)
    {i : Fin n} (hi : 0 < c i) (hp : Padded (Z i) r) :
    Rounded (∑ j, c j • Z j) ∧ Padded (∑ j, c j • Z j) (c i*r) := by
  suffices ∀ s : Finset (Fin n),
      Rounded ((∑ j ∈ s, c j • Z j) + c i • Z i) ∧
      Padded ((∑ j ∈ s, c j • Z j) + c i • Z i) (c i*r) by
    simpa only [Finset.sum_erase_add _ _ (Finset.mem_univ i)] using this (Finset.univ.erase i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,zero_add]
    exact ⟨(hz i).smul hi,hp.smul hi⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_assoc]
    rcases (show 0 ≤ c j from hc j).eq_or_lt with he|he
    · rw [← he,zero_smul_set (hz j).ne,zero_add]
      exact ih
    exact ⟨((hz j).smul he).add ih.1,ih.2.add ((hz j).smul he).toSolid⟩

omit [FiniteDimensional ℝ X] [NeZero n] in
theorem rounded_sum (hz : ∀ i, Rounded (Z i)) (hc : c ∈ weights n) :
    Rounded (∑ j, c j • Z j) := by
  obtain ⟨h,i,hi⟩ := hc
  obtain ⟨r,hr⟩ := (hz i).padded
  exact (pad_sum hz h hi hr).1

open Homogeneous

theorem positive_weights (c : Positive (Fin n)) : c.val ∈ weights n :=
  ⟨fun i => (c.property i).le,0,c.property 0⟩

end Upper

end Sections
end Paper
end
