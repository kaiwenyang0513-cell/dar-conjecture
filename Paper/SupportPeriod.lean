module

public import Paper.SupportPaths

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum
variable {S : Set X} {W M : Set Y} {ξ : Smooth Y p}

/-! ## A smooth spherical representative pulled through the selected support map -/

omit [Nontrivial Y] in
theorem radial_homotopy {T : Current X p} {f g : X → Y}
    (h : T.Cycle) (hb : T.BoundedOn S) (hs : IsCompact S) (ha : ClosedOn ξ W)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B : X × ℝ → Y} (hB : ContDiff ℝ ∞ B)
    (h₀ : ∀ x ∈ S, unitize (B (x,0)) = f x)
    (h₁ : ∀ x ∈ S, unitize (B (x,1)) = g x)
    (hi : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, B (x,t) ∈ over W) :
    T (pull g hg ξ) = T (pull f hf ξ) := by
  let A := S ×ˢ Icc (0:ℝ) 1
  obtain ⟨b,hb',he⟩ := regular_unit ((hs.prod isCompact_Icc).image hB.continuous)
    (by rintro _ ⟨z,hz,rfl⟩; exact (hi z.1 hz.1 z.2 hz.2).1)
  let F := b ∘ B
  have hF : ContDiff ℝ ∞ F := hb'.comp hB
  have hu (x) (hx : x ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) : F (x,t) = unitize (B (x,t)) :=
    (he _ (mem_image_of_mem B (show (x,t) ∈ A from ⟨hx,ht⟩))).eq_of_nhds
  have hv (x) (hx : x ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) : F (x,t) ∈ W :=
    (hu x hx t ht).symm ▸ (hi x hx t ht).2
  have hc (t : ℝ) : ContDiff ℝ ∞ (fun x => F (x,t)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hl := same_period h hb ha (hc 0) hf
    (fun x hx => (hu x hx _ (left_mem_Icc.mpr zero_le_one)).trans (h₀ x hx))
    (fun x hx => hv x hx _ (left_mem_Icc.mpr zero_le_one))
  have hr := same_period h hb ha (hc 1) hg
    (fun x hx => (hu x hx _ (right_mem_Icc.mpr zero_le_one)).trans (h₁ x hx))
    (fun x hx => hv x hx _ (right_mem_Icc.mpr zero_le_one))
  exact hr.trans ((h.transport hb ha (hc 0) (hc 1) hF rfl rfl hv).trans hl.symm)

theorem Seed.rep (h : R.Seed K L S W ξ) (hd : SmoothBody D)
    {A : Set Y} (ha : Window A) (hs : SmoothBody A)
    {g : Y → Y} (hg : ContDiff ℝ ∞ g) (he : ∀ y, ‖y‖ = 1 → g y = unitize (contact D y))
    (hh : R.SegmentCondition K L A D W) :
    (R.constraints S ξ).represents (R.contactDomain K L)
      (pull (R.normal A) (R.normal_smooth ha hs) (pull g hg ξ)) := by
  let F : X × ℝ → Y := fun z =>
    (1-z.2) • R.u z.1 + z.2 • contact D (R.normal A z.1)
  have hu (x : X) : unitize (F (x,0)) = R.u x := by simp [F,unitize,R.unit]
  have hv (x : X) : unitize (F (x,1)) = g (R.normal A x) := by
    rw [he _ (R.normal_unit ha x)]
    simp [F]
  rw [← DeRham.pull_comp (R.normal_smooth ha hs) hg]
  refine ⟨h.closed.pullback _ ?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,← hv]
    exact (hh _ (subset_closure hx) _ (right_mem_Icc.mpr zero_le_one)).2
  have hz : ContDiff ℝ ∞ (fun x => contact D (R.normal A x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hd.smooth_contact (Gauge.normal_ne ha (R.ne_zero x))).comp x (f:=R.normal A)
        (R.normal_smooth ha hs).contDiffAt
  have hf : ContDiff ℝ ∞ F := ((contDiff_const.sub contDiff_snd).smul
    (R.smooth.comp contDiff_fst)).add (contDiff_snd.smul (hz.comp contDiff_fst))
  intro z hz
  exact (radial_homotopy hz.1 hz.2.1 h.compact h.closed R.smooth _ hf (fun x _ => hu x)
    (fun x _ => hv x) (fun x hx => hh x (subset_closure (h.inside hx)))).trans hz.2.2.symm

end NormalChart
end Paper
end
