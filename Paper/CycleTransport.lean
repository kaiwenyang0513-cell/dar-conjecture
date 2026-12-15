module

public import Paper.CechDescent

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

/-! ## A compact cycle tests pullbacks of a local class -/

variable [FiniteDimensional ℝ X] {F : X × ℝ → Y} {f g : X → Y} {T : Current X p}
    {a : Smooth Y p} {V : Set Y}

theorem Current.Cycle.transport (h : T.Cycle) (hb : T.BoundedOn S) (ha : ClosedOn a V)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F)
    (he₀ : (fun x => F (x,0)) = f) (he₁ : (fun x => F (x,1)) = g)
    (hi : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, F (x,t) ∈ V) :
    T (pull g hg a) = T (pull f hf a) := by
  have hz : T (transit F hF (exterior a)) = 0 := hb.vanish
    fun x hx => transit_zero hF fun t ht => ha _ (hi x hx t ht)
  subst f g
  cases p with
  | zero =>
    have hh : pull _ hg a - pull _ hf a = transit F hF (exterior a) :=
      Subtype.ext (funext fun x => homotopy_zero hF a x)
    rw [← sub_eq_zero,← _root_.map_sub,hh,hz]
  | succ k =>
    have hh : pull _ hg a - pull _ hf a =
        transit F hF (exterior a) + exterior (transit F hF a) :=
      Subtype.ext (funext fun x => homotopy hF a x)
    change ∀ b : Smooth X k, T (exterior b) = 0 at h
    rw [← sub_eq_zero,← _root_.map_sub,hh,_root_.map_add,h,hz,add_zero]

theorem pull_id (a : Smooth X p) : pull id contDiff_id a = a := by
  apply Subtype.ext
  funext x
  rw [pull_apply,fderiv_id]
  rfl

theorem pull_comp [FiniteDimensional ℝ Y] {g : Y → Z} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a : Smooth Z p) :
    pull (g ∘ f) (hg.comp hf) a = pull f hf (pull g hg a) := by
  apply Subtype.ext
  funext x
  rw [pull_apply,pull_apply,pull_apply,
    fderiv_comp x ((hg.differentiable (by simp)) _) ((hf.differentiable (by simp)) _)]
  rfl

theorem Current.Cycle.straight {a : Smooth X p} {g : X → X}
    (h : T.Cycle) (hb : T.BoundedOn S) (ha : ClosedOn a U) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (g x - x) ∈ U) :
    T (pull g hg a) = T a := by
  let F := fun p : X × ℝ => p.1 + p.2 • (g p.1-p.1)
  have hh : ContDiff ℝ ∞ F :=
    contDiff_fst.add (contDiff_snd.smul ((hg.comp contDiff_fst).sub contDiff_fst))
  have he := h.transport hb ha contDiff_id hg hh
    (by ext; simp [F]) (by ext; simp [F]) hi
  rwa [pull_id] at he

end DeRham
end Paper
end
