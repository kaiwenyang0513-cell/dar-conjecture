module

public import Paper.FluxExhaustion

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

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable {V W : X → X} {σ δ : ℝ}

/-! ## First derivatives with respect to time, displacement and its Jacobian -/

abbrev Argument (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℝ × X × (X →L[ℝ] X)

structure Differential (X I : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [LinearOrder I] where
  depth : X → (ℝ × X) →L[ℝ] ℝ
  matrix : X → Argument X →L[ℝ] Op I

namespace Differential
variable (D : Differential X I)

def level (σ : ℝ) (V : X → X) (x : X) := D.depth x (σ,V x)
def changeOp (σ : ℝ) (V : X → X) (x : X) := D.matrix x (σ,V x,fderiv ℝ V x)
def rate (ε : ℝ) (h : X → ℝ) (M : X → Op I) (a : X → Total I) (σ : ℝ) (V : X → X) :=
  costRate ε h M a (D.level σ V) (D.changeOp σ V)
def correction (h : X → ℝ) (V : X → X) (x : X) :=
  D.matrix x (0,0,(fderiv ℝ h x).smulRight (V x))

structure Regular (K : Set X) : Prop where
  scalar : ContinuousOn D.depth K
  operator : ContinuousOn D.matrix K

variable {D}

theorem Regular.level_cont (H : D.Regular K) (hv : ContDiff ℝ ∞ V) (σ : ℝ) :
    ContinuousOn (D.level σ V) K :=
  H.scalar.clm_apply (continuousOn_const.prodMk hv.continuous.continuousOn)

theorem Regular.matrix_cont (H : D.Regular K) (hv : ContDiff ℝ ∞ V) (σ : ℝ) :
    ContinuousOn (D.changeOp σ V) K :=
  H.operator.clm_apply (continuousOn_const.prodMk (hv.continuous.continuousOn.prodMk
    (hv.continuous_fderiv (by simp)).continuousOn))

theorem Regular.correction_cont (H : D.Regular (closure U)) (hh : Defining U h)
    (hv : ContDiff ℝ ∞ V) : ContinuousOn (D.correction h V) (closure U) := by
  have hc : ContinuousOn (fderiv ℝ h) (closure U) :=
    fun x hx => ((hh.regular x hx).continuousAt_fderiv (by simp)).continuousWithinAt
  have hm := (ContinuousLinearMap.smulRightL ℝ X X).continuous.comp_continuousOn hc
  exact H.operator.clm_apply (continuousOn_const.prodMk (continuousOn_const.prodMk
    (hm.clm_apply hv.continuous.continuousOn)))

theorem neg (D : Differential X I) (a : X → Total I) (V : X → X) :
    D.rate ε h M a 0 (-V) = -D.rate ε h M a 0 V := by
  ext x
  have e₁ : D.level 0 (-V) x = -D.level 0 V x := by
    rw [level,level,← map_neg]
    simp
  have e₂ : D.changeOp 0 (-V) x = -D.changeOp 0 V x := by
    rw [changeOp,changeOp,← map_neg,fderiv_neg]
    simp
  simp only [rate,costRate,base,e₁,e₂,Pi.neg_apply,_root_.neg_apply,dotProduct_neg,neg_mul]
  abel

theorem split (D : Differential X I) (a : X → Total I) (V : X → X) (σ : ℝ) :
    D.rate ε h M a σ V = D.rate ε h M a σ 0 + D.rate ε h M a 0 V := by
  ext x
  have e₁ : D.level σ V x = D.level σ 0 x + D.level 0 V x := by
    rw [level,level,level,← map_add]
    simp
  have e₂ : D.changeOp σ V x = D.changeOp σ 0 x + D.changeOp 0 V x := by
    rw [changeOp,changeOp,changeOp,← map_add]
    simp
  simp only [rate,costRate,base,e₁,e₂,Pi.add_apply,_root_.add_apply,dotProduct_add,add_mul]
  abel

theorem cut_rate (D : Differential X I) (H : Defining U h) (hv : ContDiff ℝ ∞ V)
    (n : ℕ) (x : X) (hx : x ∈ U) :
    D.rate ε h M a 0 (cut U h n • V) x =
      cut U h n x * D.rate ε h M a 0 V x +
        deriv (profile n) (h x) * base (D.correction h V) a x := by
  let r := deriv (profile n) (h x)
  let c := cut U h n
  have he : (fderiv ℝ c x).smulRight (V x) = r • (fderiv ℝ h x).smulRight (V x) := by
    ext v
    simp only [ContinuousLinearMap.smulRight_apply,_root_.smul_apply]
    rw [show fderiv ℝ c x v = r * fderiv ℝ h x v from H.cut_part n hx v,mul_smul]
  have e₁ : D.level 0 (c • V) x = c x * D.level 0 V x := by
    rw [level,level,← smul_eq_mul,← map_smul]
    simp
  have e₂ : D.changeOp 0 (c • V) x = c x • D.changeOp 0 V x + r • D.correction h V x := by
    rw [changeOp,changeOp,correction,← map_smul,← map_smul,← map_add,
      fderiv_smul ((H.cutoff_smooth n).differentiable (by simp) x)
        (hv.differentiable (by simp) x),he]
    simp [c]
  change D.rate ε h M a 0 (c • V) x = c x * D.rate ε h M a 0 V x + r * _
  simp only [rate,costRate,base,e₁,e₂,_root_.add_apply,_root_.smul_apply,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  ring

end Differential

end Minimum

end Bochner
end Paper
end
