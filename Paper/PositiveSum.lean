module

public import Paper.Forms
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Log convexity of sums of reciprocal products (§6) -/

open Real
variable {a b : ℝ}

/-- Hölder with the exponents in barycentric notation. -/
theorem sum_holder {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    ∑ i, x i ^ a * y i ^ b ≤ (∑ i, x i) ^ a * (∑ i, y i) ^ b := by
  have hp : HolderConjugate a⁻¹ b⁻¹ :=
    holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha).mpr (by linarith),by simpa using hab⟩
  have h := inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := fun i => x i ^ a)
    (g := fun i => y i ^ b) hp (fun i _ => rpow_nonneg (hx i) _) (fun i _ => rpow_nonneg (hy i) _)
  simpa only [rpow_rpow_inv (hx _) ha.ne',rpow_rpow_inv (hy _) hb.ne',one_div,inv_inv] using h

theorem reciprocal_mix {v : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    (a + b*v)⁻¹ ≤ (v⁻¹)^b := by
  have he := geom_mean_le_arith_mean2_weighted ha.le hb.le zero_le_one hv.le hab
  rw [one_rpow,one_mul,mul_one] at he
  rw [inv_rpow hv.le]
  exact one_div_le_one_div_of_le (rpow_pos_of_pos hv _) he |>.trans_eq (one_div _)
    |>.trans' (le_of_eq (one_div _).symm)

theorem product_mix {v : J → ℝ} (hv : ∀ i, 0 < v i)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    ∏ i, (a+b*v i)⁻¹ ≤ (∏ i, (v i)⁻¹)^b := by
  rw [← Real.finsetProd_rpow _ _ (fun i _ => inv_nonneg.mpr (hv i).le)]
  exact Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr
    (add_nonneg ha.le (mul_nonneg hb.le (hv i).le))) (fun i _ => reciprocal_mix (hv i) ha hb hab)

theorem log_convex_sum {v : I → J → ℝ} (hv : ∀ i j, 0 < v i j) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    ∑ i, c i * ∏ j, (a+b*v i j)⁻¹ ≤
      (∑ i, c i)^a * (∑ i, c i * ∏ j, (v i j)⁻¹)^b := by
  have hn (i : I) : 0 ≤ ∏ j, (v i j)⁻¹ :=
    Finset.prod_nonneg fun j _ => inv_nonneg.mpr (hv i j).le
  refine le_trans ?_ (sum_holder hc (fun i => mul_nonneg (hc i) (hn i)) ha hb hab)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_rpow (hc i) (hn i),← mul_assoc,← rpow_add_of_nonneg (hc i) ha.le hb.le,
    hab,rpow_one]
  exact mul_le_mul_of_nonneg_left (product_mix (hv i) ha hb hab) (hc i)

end Compound
end Paper
end
