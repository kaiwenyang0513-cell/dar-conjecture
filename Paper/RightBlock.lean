module

public import Paper.FacePresentation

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

omit [BorelSpace X]

/-! ## The horizontal section is obtained by fixing the first block -/

def inRight (k m : ℕ) : Rn m →L[ℝ] Horizontal k m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Rn k) (Rn m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ _ _)

def outRight (k m : ℕ) : Horizontal k m →L[ℝ] Rn m :=
  WithLp.sndL 2 ℝ _ _

def atFirst (z : Rn k) (y : Rn m) : Horizontal k m := toLp 2 (z,y)

theorem derivative_first (z : Rn k) (y : Rn m) :
    HasFDerivAt (atFirst z) (inRight k m) y := by
  have he : atFirst (m:=m) z = fun t => toLp 2 (z,(0:Rn m)) + inRight k m t := by
    funext t
    apply (WithLp.linearEquiv 2 ℝ (Rn k × Rn m)).injective
    change (z,t) = (z+0,0+t)
    rw [add_zero,zero_add]
  rw [he]
  exact (inRight k m).hasFDerivAt.const_add _

theorem right_inner (r : Horizontal k m) (t : Rn m) :
    ⟪outRight k m r,t⟫ = ⟪r,inRight k m t⟫ := by
  rw [WithLp.prod_inner_apply]
  change ⟪r.ofLp.2,t⟫ = ⟪r.ofLp.1,(0:Rn k)⟫ + ⟪r.ofLp.2,t⟫
  rw [inner_zero_right,zero_add]

theorem same_height (p : Param B.k) (y : Rn B.m) :
    B.chart.neg (B.sliceAt p) y =
      B.full.neg (G.body p.1 p.2.1) (atFirst p.2.2 y) := by
  have he : B.chart.F.fiber B.chart.e (B.sliceAt p) y =
      B.full.F.fiber B.full.e (G.body p.1 p.2.1) (atFirst p.2.2 y) := by
    ext r
    rw [Frame.fiber,Frame.fiber,mem_ofPred_eq,mem_ofPred_eq,chart,Upper.standard_join]
    change B.split.A.emb p.2.2 + (B.split.B.emb y + r • B.split.e) ∈ G.body p.1 p.2.1 ↔
      B.split.A.emb p.2.2 + B.split.B.emb y + r • B.split.e ∈ G.body p.1 p.2.1
    rw [add_assoc]
  rw [Upper.neg,Upper.neg,he]

theorem slice_gradient (hd : Rounded (G.body p.1 p.2.1)) (hs : Rounded (B.sliceAt p))
    (hb : y ∈ B.chart.base (B.sliceAt p))
    (hf : atFirst p.2.2 y ∈ B.full.base (G.body p.1 p.2.1)) :
    B.chart.grad (B.sliceAt p) y =
      outRight _ _ (B.full.grad (G.body p.1 p.2.1) (atFirst p.2.2 y)) := by
  have hh := (B.full.derivative hd hf).comp y (derivative_first _ _)
  rw [show B.full.neg (G.body p.1 p.2.1) ∘ atFirst p.2.2 = B.chart.neg (B.sliceAt p)
    from funext fun _ => (B.same_height _ _).symm] at hh
  have he := (B.chart.derivative hs hb).unique hh
  exact ext_inner_right ℝ fun t => (DFunLike.congr_fun he t).trans (right_inner _ _).symm

end Band

end Coordinate

end Sections
end Paper
end
