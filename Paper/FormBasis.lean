module

public import Paper.GradedForms
public import Paper.SmoothForms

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

/-! ## Continuous alternating forms and minor coordinates -/

theorem decompose (b : Basis I ℝ X) (a : X [⋀^Fin p]→ₗ[ℝ] ℝ) (v : Fin p → X) :
    a v = ∑ s : Idx I p, (Matrix.of fun i j => b.coord (pick s j) (v i)).det *
      a (b ∘ pick s) := by
  let L := exteriorPower.alternatingMapLinearEquiv a
  rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change L _ = _
  rw [← (b.exteriorPower p).sum_repr (exteriorPower.ιMulti ℝ p v),map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,smul_eq_mul,exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.basis_apply,exteriorPower.ιMulti_family]
  dsimp only [pick,L]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

variable [FiniteDimensional ℝ X]
theorem continuous_alt (b : Basis I ℝ X) (a : X [⋀^Fin p]→ₗ[ℝ] ℝ) : Continuous a := by
  rw [show ⇑a = (fun v => ∑ s : Idx I p, (Matrix.of fun i j => b.coord (pick s j) (v i)).det *
      a (b ∘ pick s)) from funext (decompose b a)]
  apply continuous_finsetSum
  intro s _
  apply Continuous.mul_const
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => (b.coord (pick s j)).continuous_of_finiteDimensional.comp
    (continuous_apply i)

def coefficients (b : Basis I ℝ X) (p : ℕ) : Form X p →L[ℝ] (Idx I p → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun a s := a (b ∘ pick s)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [Fintype I] in
theorem coefficients_apply (b : Basis I ℝ X) (a : Form X p) (s : Idx I p) :
    coefficients b p a s = a (b ∘ pick s) := rfl

def reconstruct (b : Basis I ℝ X) (p : ℕ) : (Idx I p → ℝ) →L[ℝ] Form X p :=
  let build := fun z : Idx I p → ℝ =>
    exteriorPower.alternatingMapLinearEquiv.symm ((b.exteriorPower p).constr ℝ z)
  LinearMap.toContinuousLinearMap {
    toFun z := ⟨⟨(build z).toMultilinearMap,continuous_alt b (build z)⟩,
      fun v _ _ h hi => (build z).map_eq_zero_of_eq v h hi⟩
    map_add' := by
      intro a c
      ext v
      change build (a+c) v = build a v + build c v
      simp only [build,map_add]
      rfl
    map_smul' := by
      intro t c
      ext v
      change build (t • c) v = t • build c v
      simp only [build,map_smul]
      rfl }

theorem coefficients_reconstruct (b : Basis I ℝ X) (z : Idx I p → ℝ) :
    coefficients b p (reconstruct b p z) = z := by
  ext s
  change exteriorPower.alternatingMapLinearEquiv.symm
    ((b.exteriorPower p).constr ℝ z) (b ∘ pick s) = _
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  have hh := (b.exteriorPower p).constr_basis ℝ z s
  rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family] at hh
  exact hh

theorem coefficients_injective (b : Basis I ℝ X) (p : ℕ) : Function.Injective (coefficients b p) := by
  intro a c he
  ext v
  have h (s : Idx I p) : a.toAlternatingMap (b ∘ pick s) = c.toAlternatingMap (b ∘ pick s) :=
    congrFun he s
  change a.toAlternatingMap v = c.toAlternatingMap v
  rw [decompose b a.toAlternatingMap v,decompose b c.toAlternatingMap v]
  simp_rw [h]

theorem reconstruct_coefficients (b : Basis I ℝ X) (a : Form X p) :
    reconstruct b p (coefficients b p a) = a :=
  coefficients_injective b p (coefficients_reconstruct b _)

end Bochner
end Paper
end
