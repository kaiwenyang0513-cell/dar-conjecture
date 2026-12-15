module

public import Paper.TestPairing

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
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

namespace Approx
variable (h : R.Approx N K L Q T h₀ P Z τ)
include h

/-! ## A single compact region contains the tests on all the approximating sweeps -/

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem rectangle (hs : IsCompact (closure W)) (hw : MeasurableSet W)
    (hj : IsCompact J₀) (ht : J₀ ⊆ Ioo (0:ℝ) T)
    (hi : ∀ s ∈ J₀, closure W ⊆ R.contactDomain (blend K L s) L) :
    ∃ V, R.TestRegion K L T J₀ W V ∧
      ∀ᶠ i in atTop, R.TestRegion (P i) (Z i) T J₀ W V := by
  let B := J₀ ×ˢ closure W
  have hb : IsCompact B := hj.prod hs
  have hu : B ⊆ R.radialSlab K L T := fun _ hz => ⟨ht hz.1,hi _ hz.1 hz.2⟩
  have hr : J₀ ×ˢ W ⊆ B := prod_mono Subset.rfl subset_closure
  have hc : IsCompact (R.path K L '' B) :=
    hb.image_of_continuousOn fun _ hz => (h.track.path_C1 (hu hz)).continuousAt.continuousWithinAt
  obtain ⟨V,hv,hv',hv''⟩ := exists_compact_between hc h.tube.opened
    ((image_mono hu).trans h.track.into.image_subset)
  have hh : ∀ᶠ i in atTop, ∀ z ∈ B, R.path (P i) (Z i) z ∈ interior V := by
    apply compact_test hb
    intro k hk q hq z hz hh
    have ha := (h.recover.first.subseq hk).mixture (h.recover.second.subseq hk)
      (s₀:=fun n => (q n).1) (fun i => Ico_subset_Icc_self (h.track.in_interval
        (hu (hq i)))) ((continuous_fst.tendsto z).comp hh)
    have he := ha.projected ((R.smooth.continuous.tendsto z.2).comp ((continuous_snd.tendsto z).comp hh)) (R.ne_zero z.2)
    exact he.eventually (isOpen_interior.mem_nhds (hv' (mem_image_of_mem _ hz)))
  refine ⟨V,⟨h.track,hv,hv'',hj.measurableSet,hw,hr.trans hu,
    (image_mono hr).trans (hv'.trans interior_subset)⟩,?_⟩
  filter_upwards [h.tracks,h.moving.inner hv hv'',hh] with i hi' he hm
  have ho (z : ℝ × X) (hz : z ∈ J₀ ×ˢ W) : R.path (P i) (Z i) z ∈ V :=
    interior_subset (hm _ (hr hz))
  exact ⟨hi',hv,he,hj.measurableSet,hw,fun z hz => ⟨ht hz.1,(he (ho z hz)).1.1⟩,
    image_subset_iff.mpr (fun z hz => ho z hz)⟩

end Approx

end NormalChart
end Paper
end
