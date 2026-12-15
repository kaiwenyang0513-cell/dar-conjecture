module

public import Paper.CovariantSum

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

/-! ## Divergence of the weighted test fields -/
variable (F)

def flux (a : X → Total I) (x : X) (i : I) :=
  F.weight x * (F.jet x).currentValue (a x) (F.nabla a x) (F.trace a x) i

def divergence (q : X → I → ℝ) (x : X) :=
  ∑ i, part (F.e i) (fun y => q y i) x

def rateEnergy (a : X → Total I) (f : X → ℝ) (x : X) :=
  metric (F.co x) (energyRate (F.co x) (F.jet x).A (a x)) (a x) +
    f x * metric (F.co x) (a x) (a x)

def energy (a : X → Total I) (x : X) := metric (F.co x) (a x) (a x)
def gradient (c : X → ℝ) (x : X) (i : I) := part (F.e i) c x

def divergenceTerm (a : X → Total I) (x : X) :=
  (F.jet x).currentDiv (F.drift x) (a x) (F.nabla a x) (F.second a x)
    (F.trace a x) ((F.jet x).driftGrad (F.drift x) (F.covarVector x)
      (a x) (F.nabla a x) (F.second a x))

variable {F}

theorem Valid.flux_smooth (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i : I) :
    ContDiffAt ℝ ∞ (fun y => F.flux a y i) x :=
  (h.density i).smooth.mul
    ((h.metric_smooth (h.up_cov ha i).smooth ha).sub (h.metric_smooth (h.weighted_eps ha i).smooth ha))

theorem Valid.divergence_flux (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) :
    F.divergence (F.flux a) x = F.weight x * F.divergenceTerm a x := by
  simp only [divergence,divergenceTerm,currentDiv,divPair,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := (h.metric_cov (h.up_cov ha i) (F.cov ha i)).sub
    (h.metric_cov (h.weighted_eps ha i) (F.cov ha i))
  simp only [← mul_sub] at hh
  exact hh.eq

theorem Valid.divergence_cut (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x)
    (hc : ContDiffAt ℝ ∞ c x) :
    F.divergence (fun y i => c y ^ 2 * F.flux a y i) x =
      F.weight x * (F.jet x).withCut (c x) (F.gradient c x) (F.drift x) (a x)
        (F.nabla a x) (F.second a x) (F.trace a x)
        ((F.jet x).driftGrad (F.drift x) (F.covarVector x) (a x) (F.nabla a x) (F.second a x)) := by
  have hh (i) : part (F.e i) (fun y => c y ^ 2 * F.flux a y i) x =
      c x^2 * part (F.e i) (fun y => F.flux a y i) x +
        F.weight x * (2*c x*(F.gradient c x i *
          (F.jet x).currentValue (a x) (F.nabla a x) (F.trace a x) i)) := by
    have hd := rate hc (F.e i)
    simp only [sq]
    rw [((hd.mul hd).mul (rate (h.flux_smooth ha i) (F.e i))).eq]
    simp only [gradient,flux]
    ring
  rw [divergence,withCut]
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← divergence,h.divergence_flux ha]
  unfold divergenceTerm dotProduct
  ring

end Field

end Bochner
end Paper
end
