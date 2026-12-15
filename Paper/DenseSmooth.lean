module

public import Paper.HausdorffSmoothing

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ X)
    {g h : GroupOf X} {f : GroupOf X → ℝ}

/-! ## Keeping half of a ball summand throughout the approximation -/

theorem round_dense (hd : Rounded D) :
    ∃ Z : ℕ → Set X, ApproxRounds Z D ∧ ∀ n, SmoothBody (Z n) := by
  obtain ⟨a,ha⟩ := hd.padded
  obtain ⟨K,hk,he⟩ := keep_half ha
  let b := stdOrthonormalBasis ℝ X
  let L := (a/2) • ballRef X
  have hL : SmoothBody L := smooth_ball (half_pos ha.1)
  have hl : Approaches (fun _ => L) L :=
    ⟨fun _ => ⟨⟨L,hL.compact⟩,hL.ne⟩,⟨⟨L,hL.compact⟩,hL.ne⟩,
      fun _ => rfl,rfl,tendsto_const_nhds⟩
  let Z (n : ℕ) := L + roundedAverage b K n
  have hz (n) : SmoothBody (Z n) := hL.add (round_smooth b hk n)
  have hp : Padded D (a/2) :=
    ⟨half_pos ha.1,K,hk.compact,hk.convex,hk.ne,he⟩
  have ht : Approaches Z D := by rw [he]; exact hl.add (round_approaches b hk)
  refine ⟨Z,⟨hd,fun n => (hz n).toRounded,⟨_,hp,?_⟩,ht⟩,hz⟩
  intro n
  have hh := round_solid b hk n
  exact ⟨half_pos ha.1,_,hh.compact,hh.convex,hh.ne,rfl⟩

end Rotations

end Sections
end Paper
end
