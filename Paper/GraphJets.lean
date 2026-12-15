module

public import Paper.SecondRemainder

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

/-! ## Comparing second orders on three upper graphs

Here the horizontal origin is the lifted support point and the common
linear part is the slope of the supporting hyperplane. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : V →L[ℝ] ℝ}
  {f g k : V → ℝ} {a b : ℝ} {A B C : Matrix I I ℝ}

/-- A graph at a point of second differentiability, in displacement coordinates. -/
structure Jet (T : (I → ℝ) →L[ℝ] V) (w : V →L[ℝ] ℝ) (f : V → ℝ) (A : Matrix I I ℝ) : Prop where
  nearby : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ f y
  slope : fderiv ℝ f 0 = w
  second : ∃ D : V →L[ℝ] V →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ f) D 0 ∧
    ∀ e, D (T e) (T e) = Compound.eval A e

variable {T : (I → ℝ) →L[ℝ] V}

def excess (f : V → ℝ) (w : V →L[ℝ] ℝ) (e : V) (t : ℝ) :=
  (f (t • e) - f 0 - t*w e)/(t^2/2)

omit [LinearOrder I] in
theorem Jet.limit (h : Jet T w f A) (e : I → ℝ) :
    Tendsto (excess f w (T e)) (𝓝[>] 0) (𝓝 (Compound.eval A e)) := by
  obtain ⟨D,hd,hD⟩ := h.second
  have hh := second_limit h.nearby hd (T e)
  unfold remainder at hh
  unfold excess
  simpa only [zero_add,h.slope,hD] using hh

omit [LinearOrder I] in
theorem Jet.compare (hf : Jet T w f A) (hg : Jet T w g B) (hk : Jet T w k C)
    (h₀ : k 0 = a*f 0 + b*g 0)
    (h : ∀ e u : I → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      k (t • T (a • e + b • u)) ≤ a*f (t • T e) + b*g (t • T u)) : Mix A B C a b := by
  intro e u
  apply le_of_tendsto_of_tendsto (hk.limit (a • e + b • u))
    (((hf.limit e).const_mul a).add ((hg.limit u).const_mul b))
  filter_upwards [h e u] with t ht
  simp only [excess,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [h₀,map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp only [map_add,map_smul] at ht
  linarith only [ht]

end Sections
end Paper
end
