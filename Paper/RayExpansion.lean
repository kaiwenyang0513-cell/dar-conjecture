module

public import Paper.PositivePolynomial
public import Paper.MatrixLemma

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

open Compound
variable {I : Type*} [LinearOrder I] [Fintype I] {ρ : E → ℝ} {A : E → Matrix I I ℝ}

/-! ## Positive-time lower bound for the transported integrand (§6) -/

variable {k l : ℕ} {z : Fin k → ℝ} {ω : Idx I p → ℝ}

theorem product_at_zero (z : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ i, (1+t*z i)) (∑ i, z i) 0 := by
  have h (i : Fin k) : HasDerivAt (fun t => 1+t*z i) (z i) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_add 1)
  simpa only [zero_mul,add_zero,Finset.prod_const_one,one_smul] using
    HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _ => h i)

theorem density_floor (hd : DifferentiableAt ℝ f X)
    (hp : 0 < f X) (hP : PositiveRay (fun t => f (X + t • V)))
    (hz : ∀ i, 0 < z i) (ha : 0 ≤ a) :
    f X * (1+a*((∑ i, z i)+fderiv ℝ (logMass f) X V)) ≤
      f (X+a • V) * ∏ i, (1+a*z i) := by
  have h₁ := (along hd.hasFDerivAt V).mul (product_at_zero z)
  have h₂ := hP.mul (PositiveRay.product (f := fun i t => 1+t*z i) Finset.univ
    (fun i => PositiveRay.affine (hz i).le))
  have h₃ := h₂.floor h₁ ha
  simp only [zero_smul,add_zero,zero_mul,Finset.prod_const_one,mul_one] at h₃
  unfold logMass
  rw [(hd.hasFDerivAt.log hp.ne').fderiv,_root_.smul_apply,smul_eq_mul]
  exact le_trans (le_of_eq (by field_simp; ring)) h₃

theorem transported_floor {d : ℕ} (hl : l = d+k) (hl' : 0 < l)
    (h : Cone S) (hx : X ∈ S) (hv : V ∈ S)
    (hd : DifferentiableAt ℝ f X) (hp : 0 < f X)
    (hF : ∀ x ∈ S, ∀ t : ℝ, 0 < t → f (t • x) = t^d*f x)
    (hP : PositiveRay (fun t => f (X+t • V))) (hz : ∀ i, 0 < z i)
    (ha : 0 < a) (hb : 0 < b) :
    f X * (a^l + b*a^(l-1)*((∑ i, z i)+fderiv ℝ (logMass f) X V)) ≤
      f (a • X + b • V) * ∏ i, (a+b*z i) := by
  have ht := div_pos hb ha
  have he : a • (X+(b/a) • V) = a • X + b • V := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ ha.ne']
  have hx' := h.add hx (h.scale hv ht)
  have hz' : ∏ i, (a+b*z i) = a^k * ∏ i, (1+b/a*z i) := by
    have eq (i : Fin k) : a+b*z i = a*(1+b/a*z i) := by
      rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ ha.ne']
    simp_rw [eq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hu : a^(l-1) = a^l/a := by
    exact (eq_div_iff ha.ne').mpr (by rw [← pow_succ,Nat.sub_add_cancel hl'])
  rw [← he,hF _ hx' _ ha,hz',hu]
  have hi := mul_le_mul_of_nonneg_left (density_floor hd hp hP hz ht.le) (pow_pos ha l).le
  rw [hl,pow_add] at hi ⊢
  convert hi using 1 <;> field_simp

theorem Regular.weighted_diff (h : Regular S ρ A) (hx : X ∈ S) (ω : Idx I p → ℝ) :
    DifferentiableAt ℝ (weighted ρ A ω) X :=
  (h.mass_diff _ hx).fun_mul (energy_diff (h.matrix_diff _ hx) _)

theorem Regular.weighted_scale (h : Regular S ρ A) (hp : p ≤ Fintype.card I) (ω : Idx I p → ℝ)
    (x : E) (hx : x ∈ S) (t : ℝ) (ht : 0 < t) :
    weighted ρ A ω (t • x) = t^(Fintype.card I-p) * weighted ρ A ω x := by
  rw [weighted,weighted,h.mass_scale x hx t ht,h.inverse_scale x hx t ht,energy_scale,
    pow_sub₀ _ ht.ne' hp,inv_pow]
  ring

end SectionData
end Paper
end
