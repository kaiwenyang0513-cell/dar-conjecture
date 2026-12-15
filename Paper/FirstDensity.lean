module

public import Paper.SectionFamily

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Sections

open Compound Homogeneous SectionData Real
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {X Y Z : E} {I J : Type*} [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] {p q : ℕ}

namespace Family
variable (P : Family E I J)

/-! ## Recovery of the matrix from degree one, including empty matrices -/

omit [Fintype I] in
theorem pick_single (i : I) : pick (powersetCard.ofSingleton i) 0 = i := by
  have h : pick (powersetCard.ofSingleton i) 0 ∈ ({i} : Finset I) :=
    pick_mem (powersetCard.ofSingleton i) 0
  exact Finset.mem_singleton.mp h

omit [Fintype I] in
theorem first_minor (A : Matrix I I ℝ) :
    (lift 1 A).submatrix powersetCard.ofSingleton powersetCard.ofSingleton = A := by
  ext i j
  rw [submatrix_apply,entry,det_fin_one,submatrix_apply,pick_single,pick_single]

theorem recover {A : Matrix I I ℝ} (hp : 0 < P.mass X)
    (he : P.mat 1 X = P.mass X • lift 1 A) : P.hessian X = A := by
  rw [hessian,first,he,submatrix_smul,Pi.smul_apply,Pi.smul_apply,first_minor,inv_smul_smul₀ hp.ne']

omit [LinearOrder I] in
theorem hessian_scale (x : E) (t : ℝ) (ht : 0 < t) :
    P.hessian (t • x) = t⁻¹ • P.hessian x := by
  ext i j
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : t ^ (Fintype.card I) = t * t ^ (Fintype.card I-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hi]
  simp only [hessian,mass_scale,first,mat_scale,submatrix_apply,Matrix.smul_apply,smul_eq_mul,
    hpow,_root_.mul_inv_rev]
  field_simp

omit [LinearOrder I] in
theorem hessian_smooth (hp : 0 < P.mass X) (i j : I) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun x => P.hessian x i j) X :=
  (P.mass_smooth.contDiffAt.inv hp.ne').mul
    (P.mat_smooth 1 (powersetCard.ofSingleton i) (powersetCard.ofSingleton j)).contDiffAt

omit [LinearOrder I] in
theorem continuous_hessian (hp : 0 < P.mass X) : ContinuousAt P.hessian X := by
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (P.hessian_smooth (n:=1) hp i j).continuousAt

end Family

end Sections
end Paper
end
