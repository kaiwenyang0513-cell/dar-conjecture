module

public import Paper.TensorLimit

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

/-! ## Domination on open sets by compact exhaustion -/

omit [Nontrivial Y] in
theorem on_open {V : Set Y} (hv : IsOpen V) (g : Y → ℝ≥0∞)
    (h : ∀ W ⊆ V, IsCompact W → (∫⁻ y in W, g y) ≤ H) : (∫⁻ y in V, g y) ≤ H := by
  have := hv.locallyCompactSpace
  let E (n : ℕ) := Subtype.val '' compactCovering V n
  have hu : ⋃ i, E i = V := by
    simp only [E,← image_iUnion,iUnion_compactCovering,image_univ,Subtype.range_val]
  have hm : Monotone E := fun _ _ hn => image_mono (compactCovering_subset V hn)
  rw [← hu,setLIntegral_iUnion_of_directed _ hm.directed_le]
  exact iSup_le fun n => h (E n) (by rintro _ ⟨y,_,rfl⟩; exact y.property)
    ((isCompact_compactCovering V n).image continuous_subtype_val)

namespace Approx
variable (h : R.Approx N K L Q T h₀ P Z τ)
include h

variable {d}
theorem compact_bound (hw : Quadratic.Weak volume (N.trials d P Z T τ) α₀)
    (hv : IsCompact V) (hi : V ⊆ Sweep.region K L T) {O : Set ℝ} (ho : IsOpen O)
    (ht : MapsTo (time K L) V O) :
    (∫⁻ y in V, expense d K L α₀ y) ≤ allowance (Fintype.card I-p) T h₀ O := by
  obtain ⟨a,c,M,hc⟩ := h.track.bounds
  obtain ⟨a',c',M',hb⟩ := h.controls
  apply (h.moving.lower d hc hb hv hi hw).trans
  apply allowance_limit h.duration.2 ho.measurableSet
  intro r hr
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [h.on_times d hr,h.moving.inner hv hi,h.moving.times hc hv hi ho ht]
    with n hn hV hT
  exact hn O ho V hv.measurableSet hV hT

theorem time_bound (hw : Quadratic.Weak volume (N.trials d P Z T τ) α₀) :
    OnTimes d K L T (Fintype.card I-p) h₀ α₀ := by
  intro O ho V _ hi ht
  obtain ⟨a,c,M,hc⟩ := h.track.bounds
  let B := Sweep.region K L T ∩ (time K L ⁻¹' O)
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have he := h.tube.opened.mem_nhds hy.1
    exact inter_mem he ((hc.time_lip.continuousOn.continuousAt he) (ho.mem_nhds hy.2))
  apply le_trans (lintegral_mono_set (show V ⊆ B from fun _ hy => ⟨hi hy,ht hy⟩))
  exact on_open hb _ fun _ hW hk =>
    h.compact_bound hw hk (hW.trans inter_subset_left) ho (fun _ hy => (hW hy).2)

end Approx

end NormalChart
end Paper
end
