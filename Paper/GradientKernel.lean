module

public import Paper.RightHessian
public import Paper.FiberHessian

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

/-! ## The derivative vanishes on the graph of the affine face direction -/

def faceShift (u : X) : Rn B.k →L[ℝ] Horizontal B.k B.m where
  toFun t := B.foot u (0,0,t)
  map_add' t s := by
    have he : ((0,0,t+s) : Param B.k) = (0,0,t)+(0,0,s) := by simp
    rw [he,foot,foot,foot,map_add,map_add]
  map_smul' a t := by
    have he : ((0,0,a • t) : Param B.k) = a • (0,0,t) := by simp
    rw [he,foot,foot,map_smul,map_smul]; rfl
  cont := B.full.F.proj.continuous_of_finiteDimensional.comp ((B.record u).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

def residual (u : X) : Horizontal B.k B.m →L[ℝ] Rn B.m :=
  outRight _ _ - ((outRight _ _).comp (B.faceShift u)).comp (WithLp.fstL 2 ℝ _ _)

theorem split_vector (hu : u ∈ B.M) (r : Horizontal B.k B.m) :
    B.faceShift u r.ofLp.1 + inRight _ _ (B.residual u r) = r := by
  have he : (B.faceShift u r.ofLp.1).ofLp.1 = r.ofLp.1 := by
    change B.split.project (B.record u (0,0,r.ofLp.1)) = _
    rw [record,dite_eq_left hu]
    exact (B.axes hu).some.projection _ _ _
  apply (WithLp.linearEquiv 2 ℝ (Rn B.k × Rn B.m)).injective
  change ( (B.faceShift u r.ofLp.1).ofLp.1 + 0,
    (B.faceShift u r.ofLp.1).ofLp.2 + (r.ofLp.2 - (B.faceShift u r.ofLp.1).ofLp.2)) = r.ofLp
  rw [he,add_zero,add_sub_cancel]

theorem constant_on_face (hu : u ∈ B.valid p) :
    B.full.grad (G.body p.1 p.2.1) (B.foot u p) = B.full.slope u :=
  B.full.grad_eq (body_regular hu.2.1) (B.direction hu.1) (B.record_face hu).1

theorem kernel (hu : u ∈ B.active p) (hd : B.Twice u p) (z : Rn B.k) :
    B.fullHess u p (B.faceShift u z) = 0 := by
  apply flat_direction hd.hasFDerivAt
  have hc : Tendsto (fun t : ℝ => p+t • (0,0,z)) (𝓝 0) (𝓝 p) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun t : ℝ => p+t • (0,0,z)) by fun_prop).tendsto 0
  filter_upwards [hc.eventually ((G.cone _ _).isOpen.mem_nhds hu.2)] with t ht
  have hq : u ∈ B.active (p+t • (0,0,z)) := ⟨hu.1,ht⟩
  have hh := B.constant_on_face (B.active_valid _ hq)
  have he : B.foot u (p+t • (0,0,z)) = B.foot u p + t • B.faceShift u z := by
    simp only [foot,map_add,map_smul]
    rfl
  rw [he] at hh
  simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero] using
    hh.trans (B.constant_on_face (B.active_valid _ hu)).symm

end Band

end Coordinate

end Sections
end Paper
end
