module

public import Paper.RaisedMoments
public import Mathlib.LinearAlgebra.Lagrange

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

namespace Moments
open ConvexVol.Volumes

/-! ## Extracting the constant term in the offset by interpolation -/

open Polynomial
variable {A B : Set X} {n : ℕ}

def denom (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  ∏ k ∈ Finset.univ.erase i, (v i-v k)

def lagrange (v : Fin (n+1) → ℝ) (i : Fin (n+1)) (t : ℝ) :=
  (denom v i)⁻¹ * ∏ k ∈ Finset.univ.erase i, (t-v k)

theorem formula {v : Fin (n+1) → ℝ} (hv : Function.Injective v)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ n) (t : ℝ) :
    p.eval t = ∑ i, lagrange v i t * p.eval (v i) := by
  have ht : p.degree < ((Finset.univ : Finset (Fin (n+1))).card : WithBot ℕ) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (natDegree_le_iff_degree_le.mp hp).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have he := Lagrange.eq_interpolate (hv.injOn (s:=↑(Finset.univ : Finset (Fin (n+1))))) ht
  conv_lhs => rw [he,Lagrange.interpolate_eq_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X,lagrange,denom,div_eq_mul_inv]
  ring

theorem offset {v : Fin (n+1) → ℝ} (hv : Function.Injective v) (x : ℝ) :
    x^n = ∑ i, lagrange v i 0 * (v i+x)^n := by
  let p := (Polynomial.X + Polynomial.C x)^n
  have hp : p.natDegree ≤ n := by
    unfold p
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left n ((natDegree_add_le _ _).trans
      (show max (Polynomial.X : Polynomial ℝ).natDegree (Polynomial.C x).natDegree ≤ 1 by simp))).trans_eq (mul_one _)
  simpa only [p,eval_pow,eval_add,eval_X,eval_C,zero_add] using formula hv hp 0

theorem moment (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (u : Covector X) (j : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d+j ∧ ∀ t ∈ Icc (0:ℝ) 1,
      p.eval t = ∫ x in mix (1-t) t A B, (u x)^j ∂μ := by
  obtain ⟨R,hR,hR'⟩ := make_room ha.compact hb.compact u
  let v : Fin (j+1) → ℝ := fun i => R + i.val
  have hv : Function.Injective v := by
    intro i k he
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (add_left_cancel he))
  have h₁ (i) : Room A u (v i) := fun x hx => by
    unfold v;linarith [hR x hx, Nat.cast_nonneg (α:=ℝ) i.val]
  have h₂ (i) : Room B u (v i) := fun x hx => by
    unfold v;linarith [hR' x hx, Nat.cast_nonneg (α:=ℝ) i.val]
  choose p hp he using fun i => shifted j μ ha hb (h₁ i) (h₂ i)
  refine ⟨∑ i, Polynomial.C (lagrange v i 0)*p i,natDegree_sum_le_of_forall_le _ _
    (fun i _ => (natDegree_C_mul_le _ _).trans (hp i)),?_⟩
  intro t ht
  simp only [eval_finsetSum,eval_mul,eval_C,he _ t ht,← integral_const_mul]
  have hi (i : Fin (j+1)) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun x => lagrange v i 0 * (v i+u x)^j) (mix (1-t) t A B) μ :=
    (continuous_const.mul ((continuous_const.add u.continuous).pow _)).continuousOn.integrableOn_compact
      (compact_mix _ _ ha.compact hb.compact)
  rw [← integral_finsetSum _ hi]
  exact integral_congr_ae (Eventually.of_forall (fun x => (offset hv (u x)).symm))

end Moments

end Paper
end
