module

public import Paper.WeakDivergence
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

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

open MeasureTheory
variable (F)

/-! ## The metric trace in divergence form -/

def dual (x : X) : Op I := F.weight x • rep (F.co x)
def coefficient (i : I) (x : X) : Op I := iot i * F.dual x

section
variable [MeasurableSpace X] (μ : Measure X)

def Closed (U : Set X) (a : X → Total I) :=
    Blur.Weak μ F.e U (fun i x => eps i (a x))

def CoClosed (U : Set X) (a : X → Total I) :=
    Blur.Weak μ F.e U (fun i x => F.coefficient i x (a x))

end
variable {F}

theorem dual_pair (F : Field X I) (x : X) (α β : Total I) :
    α ⬝ᵥ F.dual x β = F.weight x * metric (F.co x) α β := by
  rw [dual,_root_.smul_apply,dotProduct_smul,smul_eq_mul,metric_eq]

theorem coefficient_pair (F : Field X I) (x : X) (i : I) (α β : Total I) :
    α ⬝ᵥ F.coefficient i x β = F.weight x * metric (F.co x) (eps i α) β := by
  rw [coefficient,mul_apply_eq_comp,← eps_dot,dual_pair]

variable [Nonempty I]

theorem Valid.dual_smooth (h : F.Valid x) : ContDiffAt ℝ ∞ F.dual x := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro v
  simp only [dual,_root_.smul_apply]
  exact (h.logarithm.smul (rep_contDiffAt (N:=F.co) (b:=fun _ => v)
    (fun i j => ((h.inverse i).entry i j).smooth) contDiffAt_const)).contDiffWithinAt

theorem Valid.coefficient_smooth (h : F.Valid x) (i : I) :
    ContDiffAt ℝ ∞ (F.coefficient i) x :=
  contDiffAt_const.clm_comp h.dual_smooth

omit [LinearOrder I] [Nonempty I] in
theorem part_dot (v : X) (α : Total I) (ha : ContDiffAt ℝ ∞ a x) :
    part v (fun y => α ⬝ᵥ a y) x = α ⬝ᵥ part v a x := by
  let T : Total I →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun z => α ⬝ᵥ z
    map_add' := dotProduct_add α
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  exact ((rate ha v).linear T).eq

omit [Nonempty I] in
theorem Valid.integration_form (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) :
    ∑ i, part (F.e i) (fun y => b y ⬝ᵥ F.coefficient i y (a y)) x =
      F.weight x * (metric (F.co x) (F.ext b x) (a x) + metric (F.co x) (b x) (F.trace a x)) := by
  have hm (i : I) := (h.metric_cov ((F.cov hb i).epsilon i) (F.cov ha i)).eq
  simp_rw [coefficient_pair,hm]
  rw [← Finset.mul_sum,← F.exterior]
  exact congrArg (F.weight x * ·)
    ((F.jet x).div_eps (F.drift x) (a x) (F.nabla a x) (b x) (F.nabla b x))

theorem Valid.operator (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) :
    ∑ i, part (F.e i) (fun y => F.coefficient i y (a y)) x = F.dual x (F.trace a x) := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro α
  rw [dotProduct_comm,dotProduct_sub,dotProduct_sum,dual_pair,sub_eq_zero]
  simp_rw [fun i => (part_dot (F.e i) α ((h.coefficient_smooth i).clm_apply ha)).symm]
  have hh := h.integration_form (b:=fun _ => α) ha contDiffAt_const
  have he : F.ext (fun _ => α) x = 0 := by
    simp [ext,alt,part]
  rwa [he,map_zero,LinearMap.zero_apply,zero_add] at hh

end Field

end Bochner
end Paper
end
