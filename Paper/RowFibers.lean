module

public import Paper.HorizontalRows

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

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

/-! ## Exact vertical fibers of the horizontal coordinate sets -/

omit [BorelSpace X]

theorem row_iff (a b : ℝ) (z : Rn B.k) (y : Rn B.m) :
    (z,y) ∈ B.rows a b V T ↔ z ∈ T ∧
      ∃ w ∈ B.closedLabels (a,b,z), B.decode w ∈ V ∧ B.horizontal (a,b,z) w = y := by
  constructor
  · rintro ⟨⟨u,t⟩,⟨hu,hv,ht⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨ht,_,⟨u,hu,rfl⟩,?_,?_⟩
    · rw [B.decode_slope hu.1]; exact hv
    rw [horizontal,B.decode_slope hu.1]
  rintro ⟨ht,_,⟨u,hu,rfl⟩,hv,hy⟩
  rw [B.decode_slope hu.1] at hv
  rw [horizontal,B.decode_slope hu.1] at hy
  exact ⟨(u,z),⟨hu,hv,ht⟩,Prod.ext rfl hy⟩

theorem pull_iff (hd : Rounded (B.sliceAt p)) (V : Set X) (y : Rn B.m) :
    y ∈ B.chart.pull (B.sliceAt p) (B.decode ⁻¹' V ∩ B.closedLabels p) ↔
      ∃ w ∈ B.closedLabels p, B.decode w ∈ V ∧ B.horizontal p w = y := by
  constructor
  · rintro ⟨hy,hv,hw⟩
    refine ⟨_,hw,hv,?_⟩
    have he := B.chart.gradient_fiber hd (B.chart.grad (B.sliceAt p) y)
    rw [B.lift_proj hw] at he
    exact (mem_singleton_iff.mp ((Set.ext_iff.mp he y).mp ⟨hy,rfl⟩)).symm
  rintro ⟨w,hw,hv,rfl⟩
  exact ⟨(B.lift_gradient hw).1,by
    change B.chart.grad (B.sliceAt p) (B.horizontal p w) ∈ (B.decode ⁻¹' V ∩ B.closedLabels p)
    rw [(B.lift_gradient hw).2]
    exact ⟨hv,hw⟩⟩

theorem row_fiber (a b : ℝ) (V : Set X) (hz : z ∈ T) (hd : Rounded (B.sliceAt (a,b,z))) :
    Prod.mk z ⁻¹' B.rows a b V T =
      B.chart.pull (B.sliceAt (a,b,z)) (B.decode ⁻¹' V ∩ B.closedLabels (a,b,z)) := by
  ext y
  rw [mem_preimage,B.row_iff,B.pull_iff hd,and_iff_right hz]

end Band

end Coordinate

end Sections
end Paper
end
