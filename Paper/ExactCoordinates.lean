module

public import Paper.ExteriorCoordinates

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

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

open Nerve
variable [FiniteDimensional ℝ X] {l : Basis I ℝ X} {α β : Smooth X p}

/-! ## Projected scalar tests are exterior differentials -/

omit [FiniteDimensional ℝ X] [LinearOrder I] in
theorem grade_at (p : ℕ) (z : Total I) (s : Finset I) :
    gradeMap I p z s = if s.card = p then z s else 0 := by
  rw [gradeMap,ContinuousLinearMap.comp_apply,embed_apply]
  split <;> rfl

omit [FiniteDimensional ℝ X] in
theorem grade_eps (p : ℕ) (i : I) (z : Total I) :
    gradeMap I (p+1) (eps i z) = eps i (gradeMap I p z) := by
  ext s
  rw [grade_at,eps_at,eps_at,grade_at]
  by_cases hi : i ∈ s
  · have hs : s.card = p + 1 ↔ (s.erase i).card = p := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    simp [hi,hs]
  simp [hi]

theorem exact_coordinates (F : Field X I) (p : ℕ) (hc : ContDiff ℝ ∞ c) (z : Total I) :
    ∃ η : Smooth X p, exactTest F (p+1) c z = encode F.e (p+1) (exterior η) := by
  let ξ := reconstruct F.e p (project p z)
  let η := DeRham.mul c hc (DeRham.const ξ)
  have hh (y : X) : encode F.e p η y = c y • gradeMap I p z := by
    change components F.e p (c y • ξ) = _
    rw [map_smul,components,ContinuousLinearMap.comp_apply]
    unfold ξ
    rw [coefficients_reconstruct,gradeMap,ContinuousLinearMap.comp_apply]
  refine ⟨η,?_⟩
  funext x
  rw [← exterior_encode,Field.ext,Jet.alt,exactTest,probe,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,grade_eps,funext hh,part,part,fderiv_smul_const (hc.differentiable (by simp) x),
    ContinuousLinearMap.smulRight_apply,map_smul]

end Minimum

end Bochner
end Paper
end
