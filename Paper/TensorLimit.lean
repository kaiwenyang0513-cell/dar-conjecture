module

public import Paper.WeakCoordinates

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

/-! ## The minors of the joint Hessians converge weakly -/

open Quadratic
variable {S : Set Y} {U : Set ℝ} {a' c' M' : ℝ} {γ : ℕ → Y → Idx J p → ℝ}

theorem Control.bounded (h : Control K L T a c M)
    (hm : MeasurableSet S) (hi : S ⊆ region K L T) (p : ℕ) :
    BoundedMatrix (volume.restrict S) (tensor e K L p) := by
  obtain ⟨B,_,hB⟩ := tensor_bound e p T a c M
  exact ⟨tensor_meas e K L,B,(ae_restrict_mem hm).mono fun y hy => hB K L h y (hi hy)⟩

namespace Converges
variable (h : Converges P Z K L T)
include h

theorem tensor_limit (hc : Control K L T a c M)
    (hb : ∀ᶠ n in atTop, Control (P n) (Z n) T a' c' M')
    (hs : IsCompact S) (hi : S ⊆ region K L T) (p : ℕ) :
    EntryLimit (volume.restrict S) (fun n => tensor e (P n) (Z n) p) (tensor e K L p) := by
  obtain ⟨V,hv,ht,he⟩ := exists_compact_between hs h.limit.opened hi
  let C := max (Control.constantGrad T a c M) (Control.constantGrad T a' c' M')
  have hl : LipschitzOnWith C (gradient K L) V :=
    (hc.gradient_lip.mono he).weaken (le_max_left _ _)
  have hh : ∀ᶠ n in atTop, LipschitzOnWith C (gradient (P n) (Z n)) V := by
    filter_upwards [hb,h.inner hv he] with n hn hu
    exact (hn.gradient_lip.mono hu).weaken (le_max_right _ _)
  intro i j ψ hψ
  exact weak_rect e.toBasis e i j hv ht hs.measurableSet hh hl (h.uniform_grad hv he) hψ

theorem lower (hc : Control K L T a c M)
    (hb : ∀ᶠ n in atTop, Control (P n) (Z n) T a' c' M')
    (hs : IsCompact S) (hi : S ⊆ region K L T) (hw : Weak volume γ β) :
    (∫⁻ y in S, expense e K L β y) ≤
      liminf (fun n => ∫⁻ y in S, expense e (P n) (Z n) (γ n) y) atTop := by
  have := isFiniteMeasure_restrict.mpr (hs.measure_lt_top (μ:=volume)).ne
  refine lower_cost (hw.restrict hs.measurableSet) (h.tensor_limit e hc hb hs hi p)
    (hc.bounded e hs.measurableSet hi p) ?_
  filter_upwards [hb,h.inner hs hi] with n hn hu
  exact hn.bounded e hs.measurableSet hu p

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem times (hc : Control K L T a c M) (hs : IsCompact S) (hi : S ⊆ region K L T)
    (hu : IsOpen U) (ht' : MapsTo (time K L) S U) :
    ∀ᶠ n in atTop, MapsTo (time (P n) (Z n)) S U := by
  obtain ⟨δ,hδ,hd⟩ := (hs.image_of_continuousOn (hc.time_lip.continuousOn.mono hi)
    ).exists_cthickening_subset_open hu ht'.image_subset
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform_time hs hi) δ hδ] with n hn
  intro y hy
  exact hd (mem_cthickening_of_dist_le _ (time K L y) δ _ ⟨y,hy,rfl⟩ (by rw [dist_comm]; exact (hn _ hy).le))

end Converges

end Sweep
end Paper
end
