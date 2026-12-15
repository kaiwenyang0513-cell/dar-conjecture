module

public import Paper.SmoothForms

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## Functionals on smooth forms with a bound on a compact carrier

In degree zero the cycle condition is the reduced one: the functional
annihilates the common constant. -/

abbrev Current (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :=
  Smooth X p →ₗ[ℝ] ℝ

namespace Current

def Cycle : {k : ℕ} → Current X k → Prop
  | 0, A => A (one X) = 0
  | k+1, A => ∀ a : Smooth X k, A (exterior a) = 0

def BoundedOn (A : Current X p) (S : Set X) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Smooth X p, ∀ c : ℝ, 0 ≤ c →
    (∀ x ∈ S, ‖a.val x‖ ≤ c) → |A a| ≤ M * c

variable {A B : Current X p}

theorem zero (S : Set X) : (0 : Current X p).BoundedOn S :=
  ⟨0,le_rfl,fun _ _ _ _ => by simp⟩

theorem BoundedOn.mono (h : A.BoundedOn S) (hu : S ⊆ U) : A.BoundedOn U := by
  obtain ⟨M,hm,he⟩ := h
  exact ⟨M,hm,fun a c hc hu' => he a c hc (fun x hx => hu' x (hu hx))⟩

theorem BoundedOn.add (h : A.BoundedOn S) (g : B.BoundedOn S) : (A+B).BoundedOn S := by
  obtain ⟨M,hm,he⟩ := h
  obtain ⟨N,hn,hf⟩ := g
  refine ⟨M+N,add_nonneg hm hn,?_⟩
  intro a c hc hb
  rw [LinearMap.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (he a c hc hb) (hf a c hc hb))

theorem BoundedOn.smul (h : A.BoundedOn S) (r : ℝ) : (r • A).BoundedOn S := by
  obtain ⟨M,hm,he⟩ := h
  refine ⟨|r| * M,mul_nonneg (abs_nonneg _) hm,?_⟩
  intro a c hc hb
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he a c hc hb) (abs_nonneg _)

theorem BoundedOn.sum {I : Type*} {s : Finset I} {f : I → Current X p}
    (h : ∀ i ∈ s, (f i).BoundedOn S) : (∑ i ∈ s, f i).BoundedOn S := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem BoundedOn.vanish (h : A.BoundedOn S) {a : Smooth X p} (he : ∀ x ∈ S, a.val x = 0) :
    A a = 0 := by
  obtain ⟨M,_,hf⟩ := h
  have hh := hf a 0 le_rfl (fun x hx => by rw [he x hx,norm_zero])
  rwa [mul_zero,abs_nonpos_iff] at hh

theorem BoundedOn.congr (h : A.BoundedOn S) {a b : Smooth X p} (he : EqOn a.val b.val S) :
    A a = A b := by
  rw [← sub_eq_zero,← _root_.map_sub]
  exact h.vanish (fun x hx => sub_eq_zero.mpr (he hx))

def point (x : X) : Current X 0 :=
  (constOfIsEmptyLIE ℝ X ℝ (Fin 0)).symm.toLinearEquiv.toLinearMap.comp (atPoint x)

theorem point_one (x : X) : point x (one X) = 1 := rfl

theorem point_bound (hx : x ∈ S) : (point x).BoundedOn S := by
  refine ⟨1,zero_le_one,fun a c _ hh => ?_⟩
  rw [one_mul,← Real.norm_eq_abs]
  exact ((constOfIsEmptyLIE ℝ X ℝ (Fin 0)).symm.norm_map (a.val x)).le.trans (hh _ hx)

end Current

end DeRham
end Paper
end
