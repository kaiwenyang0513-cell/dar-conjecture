module

public import Paper.Forms
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## First-order Taylor data for matrix entries and minors -/

/-- Equality of the value and the first derivative at zero. -/
def Same (f g : ℝ → ℝ) : Prop := f 0 = g 0 ∧ ∃ a, HasDerivAt f a 0 ∧ HasDerivAt g a 0

namespace Same

variable {f g u v : ℝ → ℝ}

theorem left (h : Same f g) {a : ℝ} (ha : HasDerivAt g a 0) : HasDerivAt f a 0 := by
  obtain ⟨_,b,hb,hb'⟩ := h
  rwa [← hb'.unique ha]

theorem const (c : ℝ) : Same (fun _ => c) (fun _ => c) :=
  ⟨rfl,0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem mul (hf : Same f g) (hu : Same u v) : Same (fun t => f t * u t) (fun t => g t * v t) := by
  obtain ⟨hf,a,ha,ha'⟩ := hf
  obtain ⟨hu,b,hb,hb'⟩ := hu
  refine ⟨congrArg₂ (· * ·) hf hu,_,ha.mul hb,?_⟩
  rw [hf,hu]
  exact ha'.mul hb'

theorem sum {f g : I → ℝ → ℝ} (h : ∀ i, Same (f i) (g i)) :
    Same (fun t => ∑ i, f i t) (fun t => ∑ i, g i t) := by
  choose a ha hb using fun i => (h i).2
  exact ⟨Finset.sum_congr rfl fun i _ => (h i).1,_,
    HasDerivAt.fun_sum (fun i _ => ha i),HasDerivAt.fun_sum (fun i _ => hb i)⟩

theorem prod {f g : I → ℝ → ℝ} (h : ∀ i, Same (f i) (g i)) :
    Same (fun t => ∏ i, f i t) (fun t => ∏ i, g i t) := by
  classical
  choose a ha hb using fun i => (h i).2
  refine ⟨Finset.prod_congr rfl fun i _ => (h i).1,_,
    HasDerivAt.fun_finsetProd (fun i _ => ha i),?_⟩
  simp_rw [fun i => (h i).1]
  exact HasDerivAt.fun_finsetProd (fun i _ => hb i)

theorem det [DecidableEq I] {F G : ℝ → Matrix I I ℝ}
    (h : ∀ i j, Same (fun t => F t i j) (fun t => G t i j)) :
    Same (fun t => (F t).det) (fun t => (G t).det) := by
  simp_rw [Matrix.det_apply']
  exact sum fun σ => (const _).mul (prod fun i => h (σ i) i)

end Same

end Compound
end Paper
end
