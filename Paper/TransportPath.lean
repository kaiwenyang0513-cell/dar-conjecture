module

public import Paper.ParametricMetric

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

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}

/-! ## Derivatives along a transported chart -/

def travel (t σ : ℝ) (V : X → X) (z : ℝ × X) : ℝ × X :=
  (t+σ*z.1,push V z.1 z.2)

omit [FiniteDimensional ℝ X] in
theorem travel_zero (t σ : ℝ) (V : X → X) (x : X) : travel t σ V (0,x) = (t,x) := by
  simp [travel,push]

omit [FiniteDimensional ℝ X] in
theorem shifted_zero (t σ : ℝ) (V : X → X) (x : X) : shifted t σ V (0,x) = (t,x,0) := by
  simp [shifted,push]

omit [FiniteDimensional ℝ X] in
theorem travel_smooth (hv : ContDiff ℝ ∞ V) (t σ : ℝ) :
    ContDiff ℝ ∞ (travel t σ V) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_snd.add (contDiff_fst.smul (hv.comp contDiff_snd)))

omit [FiniteDimensional ℝ X] in
theorem shifted_smooth (hv : ContDiff ℝ ∞ V) (t σ : ℝ) :
    ContDiff ℝ ∞ (shifted t σ V) :=
  (travel_smooth hv t σ).fst.prodMk ((travel_smooth hv t σ).snd.prodMk
    (contDiff_fst.smul ((hv.fderiv_right (by simp)).comp contDiff_snd)))

omit [FiniteDimensional ℝ X] in
theorem level_derivative (hd : ContDiffAt ℝ ∞ G.depth (t,x)) (l : Basis I ℝ X)
    (σ : ℝ) (V : X → X) :
    HasDerivAt (fun s => G.pushed t σ V (s,x)) ((G.differential l t).level σ V x) 0 := by
  have h := (Bochner.rate hd (σ,V x)).along
  simpa only [pushed,push,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_comm σ] using! h

theorem matrix_derivative (hm : ContDiffAt ℝ ∞ G.matrix (t,x)) (l : Basis I ℝ X)
    (σ : ℝ) (V : X → X) :
    HasDerivAt (fun s => G.transported l t σ V (s,x))
      ((G.differential l t).changeOp σ V x) 0 := by
  have h := (Bochner.rate (factor_smooth l hm) (σ,V x,fderiv ℝ V x)).along
  simpa only [transported,shifted,push,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_comm σ,
    zero_add] using! h

omit [FiniteDimensional ℝ X] in
theorem level_time (hd : ContDiffAt ℝ ∞ G.depth (t,x)) (l : Basis I ℝ X) (σ : ℝ) :
    HasDerivAt (fun s => G.levelPath t σ (s,x)) ((G.differential l t).level σ 0 x) 0 := by
  simpa only [levelPath,pushed,push,Pi.zero_apply,smul_zero,add_zero] using
    level_derivative hd l σ 0

theorem matrix_time (hm : ContDiffAt ℝ ∞ G.matrix (t,x)) (l : Basis I ℝ X) (σ : ℝ) :
    HasDerivAt (fun s => G.metricPath t σ (s,x)) ((G.differential l t).changeOp σ 0 x) 0 := by
  simpa [metricPath,transported,shifted,push,factor_zero] using matrix_derivative hm l σ 0

omit [FiniteDimensional ℝ X] in
theorem level_smooth (hd : ContDiffAt ℝ ∞ G.depth (t,x)) (hv : ContDiff ℝ ∞ V) (σ : ℝ) :
    ContDiffAt ℝ ∞ (G.pushed t σ V) (0,x) := by
  have hh : ContDiffAt ℝ ∞ G.depth (travel t σ V (0,x)) := by rwa [travel_zero]
  exact hh.comp (0,x) (travel_smooth hv t σ).contDiffAt

theorem transported_smooth (hm : ContDiffAt ℝ ∞ G.matrix (t,x))
    (hv : ContDiff ℝ ∞ V) (l : Basis I ℝ X) (σ : ℝ) :
    ContDiffAt ℝ ∞ (G.transported l t σ V) (0,x) := by
  have hh : ContDiffAt ℝ ∞ (G.factor l) (shifted t σ V (0,x)) := by
    rw [shifted_zero]
    exact factor_smooth l hm
  exact hh.comp (0,x) (shifted_smooth hv t σ).contDiffAt

end Family

end Minimum

end Bochner
end Paper
end
