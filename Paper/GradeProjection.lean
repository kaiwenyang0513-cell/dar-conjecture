module

public import Paper.WeakTesting

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

namespace Minimum
open MeasureTheory Quadratic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {M : X → Op I}
    {a b : X → Total I} {z : ℕ → X → Total I} {S : Set (X → Total I)}

/-! ## Orthogonal projection to a fixed exterior degree -/

section
omit [LinearOrder I]
def gradeMap (I : Type*) [Fintype I] (p : ℕ) : Total I →L[ℝ] Total I :=
  (embed p).comp (project p)

theorem project_grade (a : Total I) : Grade p (gradeMap I p a) := homogeneous _

omit [Fintype I] in
theorem grade_smul {a : Total I} (h : Grade p a) (r : ℝ) : Grade p (r • a) := by
  intro s hs
  rw [Pi.smul_apply,h _ hs,smul_zero]

theorem dot_grade {a b : Total I} (h : Grade p b) :
    gradeMap I p a ⬝ᵥ b = a ⬝ᵥ b := by
  rw [gradeMap,ContinuousLinearMap.comp_apply,dot_embed,dotProduct_comm a,
    ← h.recover,dot_embed,project_embed,dotProduct_comm]

theorem grade_limit (hz : Small μ (fun n => a-z n))
    (h : ∀ n, ∀ᵐ x ∂μ, Grade p (z n x)) :
    ∀ᵐ x ∂μ, Grade p (a x) := by
  let T := ContinuousLinearMap.id ℝ (Total I) - gradeMap I p
  have ht := hz.multiply (L:=fun _ => T) aestronglyMeasurable_const
    (C:=‖T‖) (Eventually.of_forall fun _ => le_rfl)
  have hu : Small μ (fun _ : ℕ => fun x => T (a x)) := by
    refine ht.congr fun n => ?_
    filter_upwards [h n] with x hx
    have hh : T (z n x) = 0 := sub_eq_zero.mpr hx.recover.symm
    rw [Pi.sub_apply,map_sub,hh,sub_zero]
  have hv : size μ (fun x => T (a x)) = 0 := tendsto_nhds_unique tendsto_const_nhds hu.2
  have hm := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (Quadratic.integrable (hu.1 0))).mp hv
  filter_upwards [hm] with x hx
  have he : T (a x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hh : a x = gradeMap I p (a x) := sub_eq_zero.mp he
  exact hh.symm ▸ project_grade (p:=p) (a x)

end

omit [MeasurableSpace X] in
theorem dual_grade [NormedAddCommGroup X] [NormedSpace ℝ X] (F : Field X I) (x : X)
    {z : Total I} (h : Grade p z) : Grade p (F.dual x z) := by
  rw [Field.dual,_root_.smul_apply]
  exact grade_smul (h.rep _) _

end Minimum

end Bochner
end Paper
end
