module

public import Paper.LabelInverse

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

omit [BorelSpace X]

/-! ## Convex combinations of graph points are in the corresponding section -/

theorem combine_mem {p q : Param B.k} (hp : G.inside p.1 p.2.1) (hq : G.inside q.1 q.2.1)
    (ha : 0 < a) (hb : 0 < b) {x y : Vertical (Rn B.m)}
    (hx : x ∈ B.sliceAt p) (hy : y ∈ B.sliceAt q) :
    a • x + b • y ∈ B.sliceAt (a • p + b • q) := by
  have h₁ : G.body (a*p.1) (a*p.2.1) = a • G.body p.1 p.2.1 := by
    rw [Generators.body,Generators.body,smul_add_sets,smul_smul,smul_smul,
      mul_left_comm G.η a,mul_left_comm G.η a,← mul_add,← mul_add]
  have h₂ : G.body (b*q.1) (b*q.2.1) = b • G.body q.1 q.2.1 := by
    rw [Generators.body,Generators.body,smul_add_sets,smul_smul,smul_smul,
      mul_left_comm G.η b,mul_left_comm G.η b,← mul_add,← mul_add]
  have hs {a b c r : ℝ} (h : G.inside a b) (g : G.inside c r) :
      G.body (a+c) (b+r) = G.body a b + G.body c r := by
    rw [Generators.body,Generators.body,Generators.body,
      show a+c+G.η*(b+r) = (a+G.η*b)+(c+G.η*r) by ring,
      show b+r+G.η*(a+c) = (b+G.η*a)+(r+G.η*c) by ring,
      G.left.convex.add_smul h.1.le g.1.le,G.right.convex.add_smul h.2.le g.2.le,add_add_add_comm]
  change B.split.place (a • p.2.2+b • q.2.2) (a • x+b • y) ∈
    G.body (a*p.1+b*q.1) (a*p.2.1+b*q.2.1)
  have he : B.split.place (a • p.2.2+b • q.2.2) (a • x+b • y) =
      a • B.split.place p.2.2 x + b • B.split.place q.2.2 y := by
    simp only [Split.place,map_add,map_smul,smul_add]
    abel
  rw [hs (G.inside_smul hp ha) (G.inside_smul hq hb),h₁,h₂,he]
  exact add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)

theorem horizontal_sum (w : Rn B.m) (p q : Param B.k) (a b : ℝ) :
    B.horizontal (a • p+b • q) w = a • B.horizontal p w + b • B.horizontal q w := by
  simp only [horizontal,map_add,map_smul]

theorem lifted_sum (w : Rn B.m) (p q : Param B.k) (a b : ℝ) :
    B.lifted (a • p+b • q) w = a • B.lifted p w + b • B.lifted q w := by
  simp only [lifted,map_add,map_smul]

end Band

end Coordinate

end Sections
end Paper
end
