module

public import Paper.GoodTimes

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

/-! ## Times tending to zero for a fixed test of the class -/

variable {d}

theorem period_times (hu : Quadratic.Weak volume (N.trials d P Z T τ) α₀)
    (hs : IsCompact (closure W)) (hw : MeasurableSet W) (hi : closure W ⊆ R.contactDomain K L)
    (hg : Measurable g) (hg' : MemLp g 2 (volume.restrict W))
    (hc : R.ceiling Q W g r) {Good : ℝ → Prop}
    (hp : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Good s) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 (0:ℝ)) ∧ ∀ i,
      t i ∈ Ioo 0 T ∧ closure W ⊆ R.contactDomain (blend K L (t i)) L ∧
      Good (t i) ∧ R.pairing d K L W α₀ g (t i) ≤ r := by
  suffices ∃ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 T ∧ closure W ⊆ R.contactDomain (blend K L s) L ∧
      Good s ∧ R.pairing d K L W α₀ g s ≤ r by
    obtain ⟨t,ht,hh⟩ := exists_seq_forall_of_frequently this
    exact ⟨t,ht.mono_right nhdsWithin_le_nhds,hh⟩
  apply frequently_iff_forall_eventually_exists_and.mpr
  intro P hP
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ),
      P s ∧ s ∈ Ioo 0 T ∧ closure W ⊆ R.contactDomain (blend K L s) L := by
    filter_upwards [hP,Ioo_mem_nhdsGT h.duration.1,h.initial.short hs hi] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃.2⟩
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht
  obtain ⟨a,ha,hab⟩ := exists_between (show (0:ℝ) < b from hb)
  have hx (s : ℝ) (hs : s ∈ Icc a b) :
      P s ∧ s ∈ Ioo 0 T ∧ closure W ⊆ R.contactDomain (blend K L s) L :=
    hb' ⟨ha.trans_le hs.1,hs.2⟩
  have hh : Icc a b ⊆ Ioo (0:ℝ) T := fun _ hs => (hx _ hs).2.1
  have hp' := hp.filter_mono (ae_mono (Measure.restrict_mono_set volume
    (Ioo_subset_Icc_self.trans hh)))
  obtain ⟨s,hs,hg'',hr⟩ := Sweep.inner_average (r:=r) (f:=R.pairing d K L W α₀ g) hp' hab
    (fun ψ => h.spatial_bound (ψ:=ψ) hu hs hw isCompact_Icc hh (fun _ hs => (hx _ hs).2.2) hg hg' hc)
  obtain ⟨h₁,h₂,h₃⟩ := hx _ (Ioo_subset_Icc_self hs)
  exact ⟨s,⟨h₂,h₃,hg'',hr⟩,h₁⟩

end Approx

end NormalChart
end Paper
end
