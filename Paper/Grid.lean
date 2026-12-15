module

public import Paper.MomentInterpolation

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

/-! ## The equally spaced interpolation nodes and their denominators -/

variable {n : ℕ}

def node (n : ℕ) (i : Fin (n+1)) := (i.val : ℝ) / (n:ℝ)

theorem node_mem (hn : 0 < n) (i : Fin (n+1)) : node n i ∈ Icc (0:ℝ) 1 := by
  have hp : (0:ℝ) < n := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg (α:=ℝ) _) hp.le,
    (div_le_one hp).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))⟩

theorem node_inj (hn : 0 < n) : Function.Injective (node n) := by
  intro i k he
  have hn' : (n:ℝ) ≠ 0 := by positivity
  exact Fin.ext (Nat.cast_injective (R:=ℝ) ((div_left_inj' hn').mp he))

theorem without (i : Fin (n+1)) (g : Fin (n+1) → ℝ) :
    (∏ k ∈ Finset.univ.erase i, g k) = ∏ k, if k = i then 1 else g k := by
  rw [← Finset.prod_erase Finset.univ (f:=fun k => if k = i then 1 else g k) (a:=i) (ite_eq_left rfl)]
  exact Finset.prod_congr rfl fun _ h => (ite_eq_right (Finset.mem_erase.mp h).1).symm

theorem without_fin (i : Fin (n+1)) (g : Fin (n+1) → ℝ) :
    (∏ k ∈ Finset.univ.erase i, g k) = ∏ k, g (i.succAbove k) := by
  rw [without,Fin.prod_univ_succAbove _ i,ite_eq_left rfl,one_mul]
  exact Finset.prod_congr rfl fun k _ => ite_eq_right (Fin.succAbove_ne i k)

theorem gaps (n : ℕ) (i : Fin (n+1)) :
    (∏ k : Fin (n+1), if k = i then (1:ℝ) else |(i.val:ℝ) - k.val|) =
      (i.val.factorial:ℝ) * (n-i.val).factorial := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero,Nat.cast_zero,ite_true,Fin.succ_ne_zero,ite_false,zero_sub,
        abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),Nat.factorial_zero,Nat.cast_one,one_mul,
        tsub_zero,Fin.val_succ]
      have h := Finset.prod_range_add_one_eq_factorial (n+1)
      rw [← Fin.prod_univ_eq_prod_range] at h
      exact_mod_cast h
    rw [Fin.prod_univ_succ]
    simp only [Ne.symm (Fin.succ_ne_zero j),ite_false,Fin.val_zero,Nat.cast_zero,
      sub_zero,Fin.succ_inj,Fin.val_succ,Nat.cast_add,
      Nat.cast_one,add_sub_add_right_eq_sub,Nat.succ_sub_succ_eq_sub]
    rw [abs_of_pos (show 0 < (j.val:ℝ)+1 by positivity),ih j,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem denom_abs (i : Fin (n+1)) :
    |denom (node n) i| = ((i.val.factorial:ℝ) * (n-i.val).factorial) / (n:ℝ)^n := by
  have he (k : Fin (n+1)) : |node n i - node n k| = |(i.val:ℝ)-k.val| / (n:ℝ) := by
    rw [node,node,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  simp only [denom,Finset.abs_prod,he,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,without i (fun k => |(i.val:ℝ)-k.val|),gaps]

theorem denom_inv (i : Fin (n+1)) :
    |denom (node n) i|⁻¹ = (n:ℝ)^n / n.factorial * n.choose i.val := by
  rw [denom_abs,inv_div,div_mul_eq_mul_div]
  have hp (k : ℕ) : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have he : (n.choose i.val : ℝ)*i.val.factorial*(n-i.val).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i.val ≤ n by omega)
  rw [div_eq_div_iff (mul_pos (hp _) (hp _)).ne' (hp n).ne',← he]
  ring

theorem denom_sum (n : ℕ) :
    (∑ i, |denom (node n) i|⁻¹) ≤ (2 * Real.exp 1)^n := by
  have hs : (∑ i : Fin (n+1), (n.choose i.val : ℝ)) = (2:ℝ)^n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ))]
    exact_mod_cast Nat.sum_range_choose n
  simp only [denom_inv,← Finset.mul_sum,hs,mul_pow]
  rw [mul_comm,← Real.exp_nat_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) n)
    (by positivity)

end Moments

end Paper
end
