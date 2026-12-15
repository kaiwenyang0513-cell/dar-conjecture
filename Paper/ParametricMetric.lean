module

public import Paper.SmoothDeterminant

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]

/-! ## The transported quadratic form as a function of the velocity and its derivative -/

variable (G l)

def factor (z : Argument X) : Op I :=
  let L : X →L[ℝ] X := 1+z.2.2
  let B := LinearMap.toMatrix l l L.inverse.toLinearMap
  |L.det| • ((rep Bᵀ).comp ((G.matrix (z.1,z.2.1)).comp (rep B)))

def differential (t : ℝ) : Differential X I where
  depth := fun x => fderiv ℝ G.depth (t,x)
  matrix := fun x => fderiv ℝ (G.factor l) (t,x,0)

def shifted (t σ : ℝ) (V : X → X) (z : ℝ × X) : Argument X :=
  (t+σ*z.1,push V z.1 z.2,z.1 • fderiv ℝ V z.2)

def pushed (t σ : ℝ) (V : X → X) (z : ℝ × X) :=
  G.depth (t+σ*z.1,push V z.1 z.2)

def transported (t σ : ℝ) (V : X → X) (z : ℝ × X) :=
  G.factor l (shifted t σ V z)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem factor_zero (t : ℝ) (x : X) : G.factor l (t,x,0) = G.matrix (t,x) := by
  have hi : (1 : X →L[ℝ] X).inverse = ContinuousLinearMap.id ℝ X :=
    ContinuousLinearMap.inverse_id
  have he : LinearMap.toMatrix l l (ContinuousLinearMap.id ℝ X).toLinearMap = 1 :=
    LinearMap.toMatrix_id l
  have hd : (1 : X →L[ℝ] X).det = 1 := LinearMap.det_id
  simp only [factor,add_zero,hi,he,transpose_one,hd,abs_one,one_smul,rep_one]
  rfl

variable {G}
omit [MeasurableSpace X] [BorelSpace X] in
theorem factor_smooth {n : WithTop ℕ∞} (hm : ContDiffAt ℝ n G.matrix (t,x)) :
    ContDiffAt ℝ n (G.factor l) (t,x,0) := by
  let f : Argument X → X →L[ℝ] X := fun z => 1 + z.2.2
  have h : ContDiffAt ℝ n f (t,x,0) := contDiffAt_const.add (contDiffAt_snd.snd)
  have he : f (t,x,0) = 1 := add_zero _
  let B z := LinearMap.toMatrix l l (f z).inverse.toLinearMap
  have hc (i j : I) : ContDiffAt ℝ n (fun z => B z i j) (t,x,0) :=
    coord_smooth l (inv_jac_smooth h he) i j
  have hg : ContDiffAt ℝ n (fun z : Argument X => G.matrix (z.1,z.2.1)) (t,x,0) :=
    hm.comp (t,x,0) (f:=fun z : Argument X => (z.1,z.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (abs_jac_smooth l h he).smul
    ((rep_smooth (L:=fun z => (B z)ᵀ) fun i j => hc j i).clm_comp
      (hg.clm_comp (rep_smooth hc)))

omit [MeasurableSpace X] [BorelSpace X] in
theorem regular (hd : ∀ x ∈ K, ContDiffAt ℝ ∞ G.depth (t,x))
    (hm : ∀ x ∈ K, ContDiffAt ℝ ∞ G.matrix (t,x)) :
    (G.differential l t).Regular K := by
  constructor
  · intro x hx
    exact (((hd x hx).continuousAt_fderiv (by simp)).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  intro x hx
  exact (((factor_smooth l (hm x hx)).continuousAt_fderiv (by simp)).comp (x:=x)
    (f:=fun y => (t,y,0)) (continuousAt_const.prodMk
      (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt

end Family

end Minimum

end Bochner
end Paper
end
