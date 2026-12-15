module

public import Paper.CovariantRate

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

/-! ## Differentiating closedness and the trace -/

theorem Valid.alt_cov (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i : I) :
    F.Cov x i (F.ext a) ((F.jet x).gradAlt (F.nabla a x) (F.second a x) i) := by
  have hh := Cov.sum (fun j => (F.cov (h.differentiated ha j) i).epsilon j)
  rw [show F.ext a = (fun y => ∑ j, eps j (F.nabla a y j)) from funext
    fun y => (F.exterior a y).symm]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hh
  simp only [gradAlt,alt,_root_.sub_apply,mul_apply_eq_comp,Finset.sum_sub_distrib,
    ← add_sub_assoc]
  exact hh

theorem Valid.grad_closed (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x)
    (hc : F.ext a =ᶠ[𝓝 x] 0) :
    (F.jet x).gradAlt (F.nabla a x) (F.second a x) = 0 := by
  funext i
  rw [← (h.alt_cov ha i).eq,nabla,hc.eq_of_nhds,Pi.zero_apply,map_zero,sub_zero,part,hc.fderiv_eq]
  simp

theorem Valid.trace_cov (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i : I) :
    F.Cov x i (F.trace a) ((F.jet x).driftGrad (F.drift x) (F.covarVector x)
      (a x) (F.nabla a x) (F.second a x) i) := by
  have hm (j : I) : Rate x (F.e i) (fun y => F.co y j) ((F.jet x).db i j) :=
    Rate.pi (fun k => (h.inverse i).entry j k)
  have hh := (Cov.sum fun j => (F.cov (h.differentiated ha j) i).contract (hm j)).add
    ((F.cov ha i).contract (rate h.direction (F.e i)))
  simp only [Finset.sum_add_distrib] at hh
  exact hh

theorem Valid.trace_smooth [Nonempty I] (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (F.trace a) x := (h.trace_cov ha (Classical.arbitrary _)).smooth

theorem Valid.up_cov (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i : I) :
    F.Cov x i (fun y => (F.jet y).raise (F.nabla a y) i)
      ((F.jet x).nablaRaise (F.nabla a x) (F.second a x) i) :=
  Cov.sum fun j => (F.cov (h.differentiated ha j) i).smul ((h.inverse i).entry i j)

theorem Valid.weighted_eps (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i : I) :
    F.Cov x i (fun y => eps i (F.trace a y))
      ((F.jet x).nablaEps (F.trace a x)
        ((F.jet x).driftGrad (F.drift x) (F.covarVector x) (a x) (F.nabla a x)
          (F.second a x)) i) := (h.trace_cov ha i).epsilon i

theorem Valid.metric_smooth (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => metric (F.co y) (a y) (b y)) x := by
  have hh := rep_contDiffAt (N:=F.co) (fun i j => ((h.inverse i).entry i j).smooth) hb
  exact ContDiffAt.sum fun s _ => (contDiffAt_pi.mp ha s).mul (contDiffAt_pi.mp hh s)

theorem Valid.metric_cov (h : F.Valid x) (ha : F.Cov x i a α) (hb : F.Cov x i b β) :
    Rate x (F.e i) (fun y => F.weight y * metric (F.co y) (a y) (b y))
      (F.weight x * (metric (F.co x) (α + (F.jet x).action i (a x) + F.drift x i • a x) (b x)
        + metric (F.co x) (a x) β)) := by
  refine ⟨(h.density i).smooth.mul (h.metric_smooth ha.smooth hb.smooth),?_⟩
  have hh := (F.jet x).metric_density (M:=fun t : ℝ => F.co (x+t • F.e i))
    (w:=fun t : ℝ => F.weight (x+t • F.e i)) (a:=fun t : ℝ => a (x+t • F.e i))
    (b:=fun t : ℝ => b (x+t • F.e i)) (r:=F.drift x i) i (t:=0)
    (by simp only [zero_smul,add_zero];exact (h.density i).along) (by simp [Field.co])
    (fun j k => ((h.inverse i).entry j k).along) (Rate.along ha) (Rate.along hb)
  simpa only [zero_smul,add_zero,conn,add_sub_cancel_right] using! hh

end Field

end Bochner
end Paper
end
