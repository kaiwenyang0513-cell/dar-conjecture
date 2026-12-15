module

public import Paper.TraceApproximation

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
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

/-! ## Coefficients of the two integrals on a fixed patch -/

variable (F) (p : ℕ) (c d : X → ℝ)

def change (x : X) := energyRate (F.co x) (F.jet x).A
def testOp (x : X) :=
  ((p:ℝ) * c x^2) • ((F.dual x).comp (F.change x)) +
  ((p:ℝ) * c x^2 * d x - 2*eval (F.co x) (F.gradient c x)) • F.dual x
def residualOp (x : X) := (2*c x^2) • F.dual x

variable {F c d}

theorem test_eq (F : Field X I) (a : X → Total I) (c d : X → ℝ) (x : X) :
    F.testValue p c d a x = a x ⬝ᵥ F.testOp p c d x (a x) := by
  rw [testOp,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,dotProduct_add,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,ContinuousLinearMap.comp_apply,dual_pair,dual_pair,
    testValue,rateEnergy,energy,change,metric_symm (B:=F.co x) (F.jet x).symm (energyRate _ _ _)]
  ring

theorem residual_eq (F : Field X I) (a : X → Total I) (c : X → ℝ) (x : X) :
    F.residual c a x = a x ⬝ᵥ F.residualOp c x (a x) := by
  rw [residualOp,_root_.smul_apply,dotProduct_smul,smul_eq_mul,dual_pair,residual,energy]
  ring

theorem Valid.change_smooth (h : F.Valid x) :
    ContDiffAt ℝ ∞ F.change x := by
  have hm := h.co.mul h.speed
  have ht : ContDiffAt ℝ ∞ (fun y => (F.co y * (F.jet y).A).trace) x :=
    (Matrix.traceLinearMap I ℝ ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp x hm
  exact (ht.smul contDiffAt_const).sub ((rate hm (0:X)).linear slot).smooth

variable [Nonempty I]

theorem Valid.testOp_smooth (h : F.Valid x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ContDiffAt ℝ ∞ d x) : ContDiffAt ℝ ∞ (F.testOp p c d) x := by
  have hm : ContDiffAt ℝ ∞ (fun x => (p:ℝ) * c x ^ 2) x := contDiffAt_const.mul (hc.pow 2)
  exact (hm.smul (h.dual_smooth.clm_comp h.change_smooth)).add
    (((hm.mul hd).sub (contDiffAt_const.mul (h.smooth_cut hc))).smul h.dual_smooth)

theorem Valid.residualOp_smooth (h : F.Valid x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (F.residualOp c) x :=
  (contDiffAt_const.mul (hc.pow 2)).smul h.dual_smooth

end Field

end Bochner
end Paper
end
