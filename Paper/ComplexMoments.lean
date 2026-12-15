module

public import Paper.MomentKernel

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

/-! ## Extension of the moment identity to complex directions

Apply the polynomial identity in an auxiliary variable to the real part
plus that variable times the imaginary part. Its value at I is a fixed
linear combination of the values at 0, ..., j. -/

open Polynomial
variable {A B : Set X} {t : ℝ}

theorem complex_power (j : ℕ) :
    ∃ c : Fin (j+1) → ℂ, ∀ z : ℂ, z^j =
      ∑ i, c i * ↑((z.re + (i.val:ℝ)*z.im)^j) := by
  let v : Fin (j+1) → ℂ := fun i => i.val
  have hv : Function.Injective v := fun i l h => Fin.ext (Nat.cast_injective (R:=ℂ) h)
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval Complex.I,?_⟩
  intro z
  let p : Polynomial ℂ := (C (z.re:ℂ) + C (z.im:ℂ)*Polynomial.X)^j
  have hp : p.natDegree ≤ j := by
    unfold p
    rw [natDegree_pow]
    refine (Nat.mul_le_mul_left j ((natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))).trans_eq (mul_one _)
  have ht : p.degree < ((Finset.univ : Finset (Fin (j+1))).card : WithBot ℕ) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (natDegree_le_iff_degree_le.mp hp).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self j))
  have he := Lagrange.eq_interpolate (hv.injOn (s:=↑(Finset.univ : Finset (Fin (j+1))))) ht
  have hi : p.eval Complex.I = z^j := by
    simp only [p,eval_pow,eval_add,eval_mul,eval_C,eval_X,Complex.re_add_im]
  rw [← hi]
  conv_lhs => rw [he,Lagrange.interpolate_apply,eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_C_mul,mul_comm]
  simp only [p,eval_pow,eval_add,eval_mul,eval_C,eval_X,v,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_comm (z.im:ℂ)]

omit [FiniteDimensional ℝ X] in
theorem direction_formula (μ : Measure X) [μ.IsAddHaarMeasure] (u : Direction X) (j : ℕ) :
    ∃ (c : Fin (j+1) → ℂ) (v : Fin (j+1) → Covector X), ∀ A : Set X, IsCompact A →
      (∫ x in A, (u x)^j ∂μ) = ∑ i, c i * ↑(∫ x in A, (v i x)^j ∂μ) := by
  obtain ⟨c,hc⟩ := complex_power j
  let v : Fin (j+1) → Covector X := fun i =>
    Complex.reCLM.comp u + (i.val:ℝ) • Complex.imCLM.comp u
  refine ⟨c,v,?_⟩
  intro A ha
  have hi (i : Fin (j+1)) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun x => c i * ↑((v i x)^j)) A μ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ((v i).continuous.pow _))).continuousOn.integrableOn_compact ha
  simp only [← integral_complex_ofReal,← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  exact integral_congr_ae (Eventually.of_forall (fun x => hc (u x)))

theorem complex_moment (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (u : Direction X) (j : ℕ) (hn : 0 < d+j) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in mix (1-t) t A B, (u x)^j ∂μ) =
      ∑ i, (lagrange (node (d+j)) i t:ℂ) *
        ∫ x in mix (1-node (d+j) i) (node (d+j) i) A B, (u x)^j ∂μ := by
  obtain ⟨c,v,hv⟩ := direction_formula μ u j
  have h (z : ℝ) := hv _ (compact_mix (1-z) z ha.compact hb.compact)
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i l => _ * (c l * _))]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨p,hp,he⟩ := moment μ ha hb (v l) j
  rw [← he t ht,formula (node_inj hn) hp]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he _ (node_mem hn i),mul_left_comm]

end Moments

end Paper
end
