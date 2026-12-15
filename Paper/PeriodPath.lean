module

public import Paper.ChartExtensions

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

/-! ## Periods on a continuous family of smooth maps

Only the values of the maps on the compact carrier need to vary
continuously. The extensions away from the carrier can be chosen separately.
-/

variable [FiniteDimensional ℝ X] {A : Type*} [TopologicalSpace A]
    {T : Current X p} {a : Smooth Y p} {W : Set Y}

theorem Current.Cycle.path (h : T.Cycle) (hb : T.BoundedOn S) (hs : IsCompact S)
    (hw : IsOpen W) (ha : ClosedOn a W) (f F : A → X → Y) (hf : ∀ u, ContDiff ℝ ∞ (f u))
    (he : ∀ u, EqOn (f u) (F u) S)
    (hc : ∀ u, ∀ x ∈ S, ContinuousAt (Function.uncurry F) (u,x))
    (hi : ∀ u, MapsTo (F u) S W) : IsLocallyConstant (fun u => T (pull (f u) (hf u) a)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro u
  have hm : ∀ᶠ v in 𝓝 u, ∀ z ∈ S ×ˢ Icc (0:ℝ) 1,
      F u z.1 + z.2 • (F v z.1 - F u z.1) ∈ W := by
    apply Barrier.tube (hs.prod isCompact_Icc)
    rintro ⟨x,t⟩ ⟨hx,_⟩
    have h₁ : ContinuousAt (fun w : A × X × ℝ => F u w.2.1) (u,x,t) :=
      (hc u _ hx).comp (f:=fun w : A × X × ℝ => (u,w.2.1))
        (x:=(u,x,t)) (by fun_prop)
    have h₂ : ContinuousAt (fun w : A × X × ℝ => F w.1 w.2.1) (u,x,t) :=
      (hc u _ hx).comp (f:=fun w : A × X × ℝ => (w.1,w.2.1))
        (x:=(u,x,t)) (by fun_prop)
    exact (h₁.add (continuous_snd.snd.continuousAt.smul (h₂.sub h₁))).eventually
      (hw.mem_nhds (by simpa using (hi u (show x ∈ S from hx))))
  filter_upwards [hm] with v hv
  let G (z : X × ℝ) := f u z.1 + z.2 • (f v z.1 - f u z.1)
  have hg : ContDiff ℝ ∞ G := ((hf u).comp contDiff_fst).add
    (contDiff_snd.smul (((hf v).comp contDiff_fst).sub ((hf u).comp contDiff_fst)))
  refine h.transport hb ha (hf u) (hf v) hg (by ext; simp [G]) (by ext; simp [G]) ?_
  intro x hx t ht
  change f u x + t • (f v x - f u x) ∈ W
  rw [he u hx,he v hx]
  exact hv (x,t) ⟨hx,ht⟩

theorem pull_local {f g : X → Y} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : f =ᶠ[𝓝 x] g) (a : Smooth Y p) :
    (pull f hf a).val x = (pull g hg a).val x := by
  rw [pull_apply,pull_apply,he.self_of_nhds,he.fderiv_eq]

theorem pull_eq_id {f : X → X} (hf : ContDiff ℝ ∞ f) (he : f =ᶠ[𝓝 x] id)
    (a : Smooth X p) : (pull f hf a).val x = a.val x := by
  rw [pull_local hf contDiff_id he,pull_id]

end DeRham
end Paper
end
