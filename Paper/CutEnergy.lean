module

public import Paper.SmoothExhaustion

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

/-! ## Cost of the exhausting cutoffs in the inverse metric -/

theorem cut_chain (H : Defining U h) (F : Field X I) (hx : x ∈ U) (n : ℕ) :
    eval (F.co x) (F.gradient (cut U h n) x) =
      deriv (profile n) (h x)^2 * eval (F.co x) (F.gradient h x) := by
  have hg : F.gradient (cut U h n) x = deriv (profile n) (h x) • F.gradient h x :=
    funext fun i => H.cut_part n hx (F.e i)
  rw [hg,eval,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,eval]

theorem grad_bound (H : Defining U h)
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ F.co x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, |eval (F.co x) (F.gradient h x)| ≤ C := by
  have hc : ContinuousOn (fun x => eval (F.co x) (F.gradient h x)) (closure U) := by
    intro x hx
    have hg (i : I) := part_smooth (H.regular _ hx) (F.e i)
    have he : ContDiffAt ℝ ∞ (fun x => eval (F.co x) (F.gradient h x)) x :=
      ContDiffAt.sum fun i _ => (hg i).mul (ContDiffAt.sum fun j _ =>
        (((rate (hf x hx) 0).entry i j).smooth.mul (hg j)))
    exact he.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := H.compact.exists_bound_of_continuousOn hc
  exact ⟨|C|+1,by positivity,fun x hx => (hC x (subset_closure hx)).trans
    (by linarith [le_abs_self C])⟩

theorem cost_bound (H : Defining U h) (he : 0 < ε)
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ F.co x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : X), x ∈ U →
      |2*eval (F.co x) (F.gradient (cut U h n) x)| ≤ C * slope ε (h x) := by
  obtain ⟨C,hC,hb⟩ := profile_rate
  obtain ⟨D,hD,hg⟩ := grad_bound H hf
  refine ⟨C^2*D/ε,by positivity,fun n x hx => ?_⟩
  have hh := H.pos x hx
  have ht : deriv (profile n) (h x)^2 ≤ C^2 / h x^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _ _) 2
  rw [cut_chain H F hx,abs_mul,abs_mul,abs_of_pos two_pos,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht (hg x hx) (abs_nonneg _)
    (by positivity)) two_pos.le).trans ?_
  unfold Paper.Barrier.slope
  exact le_of_eq (by field_simp)

def base (M : X → Op I) (a : X → Total I) (x : X) := a x ⬝ᵥ M x (a x)

def variation (F : Field X I) (M : X → Op I) (d : X → ℝ) (a : X → Total I) (x : X) :=
  a x ⬝ᵥ M x (F.change x (a x)) + d x * base M a x

theorem test_recover (P : Patch F U M τ) (hx : x ∈ U) (p : ℕ) (c d : X → ℝ)
    (a : X → Total I) :
    F.testValue p c d (recover τ a) x = (p:ℝ) * c x^2 * variation F M d a x -
      2 * eval (F.co x) (F.gradient c x) * base M a x := by
  have ht := (P.pos x hx).ne'
  rw [test_eq,testOp,P.factor x hx,recover,_root_.add_apply,dotProduct_add]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,map_smul,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,variation,base]
  field_simp
  ring

theorem test_off (F : Field X I) (p : ℕ) (c d : X → ℝ) (a : X → Total I)
    (hx : x ∉ tsupport c) : F.testValue p c d a x = 0 := by
  have hg : F.gradient c x = 0 := funext fun i => off _ hx _
  simp [testValue,hg,eval,image_eq_zero_of_notMem_tsupport hx]

end Minimum

end Bochner
end Paper
end
