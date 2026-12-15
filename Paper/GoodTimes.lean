module

public import Paper.WeakPeriods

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

/-! ## Choosing good times from continuous tests on inner intervals -/

theorem average_point {μ : Measure ℝ} [NeZero μ] {f w : ℝ → ℝ} {P : ℝ → Prop}
    (hp : ∀ᵐ s ∂μ, P s) (hw : ∀ᵐ s ∂μ, 0 < w s)
    (hi : Integrable (fun s => w s*f s) μ) (hr : Integrable (fun s => w s*r) μ)
    (he : (∫ s, w s*f s ∂μ) ≤ ∫ s, w s*r ∂μ) :
    ∃ s, P s ∧ f s ≤ r := by
  by_contra hn
  have hh : ∀ᵐ s ∂μ, 0 < w s*f s - w s*r := by
    filter_upwards [hp,hw] with s hs hw'
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (lt_of_not_ge fun h => hn ⟨s,hs,h⟩) hw')
  have hh' : (0 : ℝ → ℝ) ≤ᵐ[μ] fun s => w s*f s - w s*r := hh.mono fun _ h => h.le
  have hz := le_antisymm (show (∫ s, w s*f s - w s*r ∂μ) ≤ 0 by
    rw [integral_sub hi hr];exact sub_nonpos.mpr he) (integral_nonneg_of_ae hh')
  obtain ⟨s,hs,h₀⟩ := (hh.and ((integral_eq_zero_iff_of_nonneg_ae hh' (hi.sub hr)).mp hz)).exists
  exact hs.ne' h₀

theorem inner_average {f : ℝ → ℝ} {P : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Ioo a b), P s)
    (hab : a < b)
    (hu : ∀ ψ : ℝ → ℝ, Continuous ψ → Function.support ψ ⊆ Icc a b →
      (∀ s ∈ Icc a b, 0 ≤ ψ s) →
      IntegrableOn (fun s => ψ s * f s) (Icc a b) ∧
        (∫ s in Icc a b, ψ s*f s) ≤ ∫ s in Icc a b, ψ s*r) :
    ∃ s ∈ Ioo a b, P s ∧ f s ≤ r := by
  let ψ (s : ℝ) := max (s-a) 0 * max (b-s) 0
  have hc : Continuous ψ := by unfold ψ; fun_prop
  have hs : Function.support ψ ⊆ Icc a b := by
    intro s hz
    exact ⟨le_of_not_gt (fun h => hz (by unfold ψ;rw [max_eq_right (sub_nonpos.mpr h.le),zero_mul])),
      le_of_not_gt (fun h => hz (by unfold ψ;rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero]))⟩
  obtain ⟨hi,he⟩ := hu ψ hc hs fun s _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hi' : IntegrableOn (fun s => ψ s*r) (Icc a b) :=
    (hc.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have ht := Measure.restrict_congr_set (Ioo_ae_eq_Icc (a:=a) (b:=b) (μ:=volume))
  have : NeZero (volume.restrict (Icc a b)) := ⟨by
    rw [← ht,Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'⟩
  have hv : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b ∧ P s := by
    rw [← ht]; exact (ae_restrict_mem measurableSet_Ioo).and hp
  obtain ⟨s,⟨hs',hp'⟩,he'⟩ := average_point (f:=f) (w:=ψ) hv
    (hv.mono fun s h => mul_pos (lt_max_of_lt_left (sub_pos.mpr h.1.1))
      (lt_max_of_lt_left (sub_pos.mpr h.1.2))) hi hi' he
  exact ⟨s,hs',hp',he'⟩

end Sweep
end Paper
end
