module

public import Paper.MetricModel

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

namespace Model
open MeasureTheory Minimum Jet
variable {t s ε : ℝ} {K U : Set X} {L : Set ℝ} {F : Field X I}

open Paper.Barrier
variable {G : Model X I} {z : ℝ × X}

/-! ## The density and logarithmic drift of the expanded domain -/

theorem depth_rate (H : G.Valid (t,x)) (s : ℝ) (i : I) :
    Rate x (G.e i) (fun y => G.h (t,y)+s) (G.grad (t,x) i) := by
  have hh := (rate_space H.depth (G.e i)).add (Rate.const s)
  rwa [add_zero] at hh

theorem density_rate (H : G.Valid (t,x)) (he : 0 < ε) (hs : 0 < G.h (t,x)+s) (i : I) :
    Rate x (G.e i) (fun y => Paper.Barrier.density ε (G.h (t,y)+s))
      (Paper.Barrier.density ε (G.h (t,x)+s) *
        Paper.Barrier.slope ε (G.h (t,x)+s) * G.grad (t,x) i) := by
  have hd := depth_rate H s i
  refine ⟨(density_smooth ε).contDiffAt.comp x hd.smooth,?_⟩
  have ht := density_derivative he (s:=G.h (t,x+(0:ℝ) • G.e i)+s) (by simpa using hs)
  simpa only [zero_smul,add_zero] using! ht.comp 0 hd.along

theorem drift_rate (H : G.Valid (t,x)) (hs : 0 < G.h (t,x)+s) (ε : ℝ) (i : I) :
    Rate x (G.e i) (fun y => Paper.Barrier.slope ε (G.h (t,y)+s))
      (bend ε (G.h (t,x)+s) * G.grad (t,x) i) := by
  have hd := depth_rate H s i
  refine ⟨contDiffAt_const.div (hd.smooth.pow 2) (sq_pos_of_pos hs).ne',?_⟩
  have ht := slope_derivative (ε:=ε) (s:=G.h (t,x+(0:ℝ) • G.e i)+s) (by simpa using hs)
  simpa only [zero_smul,add_zero] using! ht.comp 0 hd.along

theorem weight_rate (H : G.Valid (t,x)) (he : 0 < ε) (hs : 0 < G.h (t,x)+s) (i : I) :
    Rate x (G.e i) (G.field t s ε).weight ((G.field t s ε).weight x *
      ((G.jet (t,x)).density i + (G.field t s ε).drift x i)) := by
  have hh := (density_rate H he hs i).mul (rate_space H.mass (G.e i))
  rw [H.spatialMass] at hh
  convert hh using 1 <;> try rfl
  change (Paper.Barrier.density ε (G.h (t,x)+s) * G.mass (t,x)) *
    ((G.jet (t,x)).density i + Paper.Barrier.slope ε (G.h (t,x)+s) * G.grad (t,x) i) = _
  ring

theorem Valid.field_valid (H : G.Valid (t,x)) (he : 0 < ε) (hs : 0 < G.h (t,x)+s) :
    (G.field t s ε).Valid x := by
  refine ⟨H.pd,mul_pos (sq_pos_of_pos (Paper.Barrier.positive he hs)) H.pos,
    weight_rate H he hs,?_,smooth_space H.speed,fun i => smooth_space (H.coefficients i),?_,?_⟩
  · intro i
    have ht := rate_space H.inverse (G.e i)
    rw [H.spatial] at ht
    exact ht
  · exact (contDiffAt_const.div (((smooth_space H.depth).add contDiffAt_const).pow 2)
      (sq_pos_of_pos hs).ne').smul (smooth_space H.grad)
  intro i j
  convert H.gauss i j using 1 <;> try rfl
  rw [← (rate_space (H.coefficients j) (G.e i)).eq,
    ← (rate_space (H.coefficients i) (G.e j)).eq]
  rfl

theorem vector (G : Model X I) (t s ε : ℝ) :
    (G.field t s ε).vector =
      fun x => Paper.Barrier.slope ε (G.h (t,x)+s) • G.normal (t,x) := by
  funext x
  exact mulVec_smul _ _ _

theorem barrier (H : G.Valid (t,x)) (he : 0 < ε) (hs : 0 < G.h (t,x)+s)
    {d : X → ℝ} (hd : d x = Paper.Barrier.slope ε (G.h (t,x)+s)*G.time (t,x)) :
    (G.field t s ε).Barrier d x := by
  obtain ⟨C,hC,hh⟩ := H.convex
  refine ⟨C,G.grad (t,x),-Paper.Barrier.slope ε (G.h (t,x)+s),bend ε (G.h (t,x)+s),
    -G.time (t,x),hC,neg_nonpos.mpr (slope_pos he hs).le,Paper.Barrier.concave_log he hs,
    by rwa [neg_mul_neg],?_⟩
  ext j i
  have ht := (drift_rate H hs ε i).smul (rate_space H.normal (G.e i))
  rw [Field.covarVector,Matrix.of_apply,vector]
  change (part (G.e i) _ x + G.conn i (t,x) *ᵥ _) j = _
  rw [ht.eq,mulVec_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,vecMulVec_apply]
  have hv := hh i j
  rw [Pi.add_apply] at hv
  change _ = _ + _ * (G.normal (t,x) j * _)
  rw [show (G.field t s ε).co x = G.co (t,x) from rfl]
  linear_combination Paper.Barrier.slope ε (G.h (t,x)+s) * hv

end Model

end Bochner
end Paper
end
