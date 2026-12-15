module

public import Paper.RealChange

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

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

/-! ## Lifting an arbitrary square integrable test by the radial direction -/

def angularTest (R : NormalChart X Y I) (W : Set X) (g : X → Idx I p → ℝ) :=
  W.indicator g ∘ R.angle

namespace Track
variable (h : R.Track K L T)
include h

theorem angular_mem (hs : IsCompact V) (hi : V ⊆ Sweep.region K L T)
    (hw : MeasurableSet W) (hm : Measurable g) (hg : MemLp g 2 (volume.restrict W)) :
    MemLp (R.angularTest W g) 2 (volume.restrict V) := by
  have hc : ContinuousOn R.angle V :=
    fun _ hy => (h.angle_cont (hi hy)).continuousWithinAt
  have hh := ((hm.indicator hw).comp_aemeasurable
    (hc.aemeasurable (μ:=volume) hs.measurableSet)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hh).mpr
  let C := R.recordPos K L '' V
  have hc' : IsCompact C :=
    hs.image_of_continuousOn (fun _ hy => (h.smooth (hi hy)).continuousAt.continuousWithinAt)
  have hu : C ⊆ R.radialSlab K L T := by
    rintro _ ⟨y,hy,rfl⟩
    exact h.records (hi hy)
  have he : R.path K L '' C = V := by
    unfold C
    rw [image_image]
    exact (image_congr (show EqOn (fun y => R.path K L (R.recordPos K L y)) id V from
      fun _ hy => h.recovers (hi hy))).trans (image_id V)
  change IntegrableOn (fun y => ‖R.angularTest W g y‖^2) V
  rw [← he,(R.change_real hc'.measurableSet (h.injective.mono hu)
    (fun _ hz => h.path_deriv (hu hz)) _).1]
  have hl : ContinuousOn (fun z => R.jac (fderiv ℝ (R.path K L) z)) C :=
    fun z hz => (R.jac_continuous.continuousAt.comp
      ((h.path_C1 (hu hz)).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  refine IntegrableOn.continuousOn_mul hl ?_ hc'
  let F (z : ℝ × X) := ‖W.indicator g z.2‖^2
  have hm' := (memLp_indicator_iff_restrict hw.nullMeasurableSet).mpr hg
  have hb : IntegrableOn F (Icc (0:ℝ) T ×ˢ univ) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    exact (Quadratic.integrable hm').comp_snd _
  refine (hb.mono_set (show C ⊆ Icc (0:ℝ) T ×ˢ univ from fun z hz =>
    ⟨Ioo_subset_Icc_self (hu hz).1,mem_univ _⟩)).congr_fun ?_ hc'.measurableSet
  intro z hz
  have hi' : R.angle (R.path K L z) = z.2 := congrArg Prod.snd (h.inverse (hu hz))
  simp only [F,angularTest,Function.comp_apply,hi']

theorem transported_mem (hs : IsCompact V) (hi : V ⊆ Sweep.region K L T)
    (hw : MeasurableSet W) (hm : Measurable g) (hg : MemLp g 2 (volume.restrict W))
    (hψ : Continuous ψ) :
    MemLp (fun y => R.testOp d K L p ψ y (R.angularTest W g y)) 2 (volume.restrict V) :=
  restricted_mul hs hs.measurableSet
    (fun _ hy => (h.test_cont d p hψ (hi hy)).continuousWithinAt)
      (h.angular_mem hs hi hw hm hg)

end Track

end NormalChart
end Paper
end
