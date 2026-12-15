module

public import Paper.CommonShift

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

variable {g : X → ℝ}

/-! ## Attainment and continuity of the scalar minimum -/

namespace Pair

theorem reduced_le (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f) (c : ℝ)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    N.reduced K L μ f t ≤ N.scalarEnergy K L μ (fun x => f x+c) t := by
  let d := N.shift K L μ f t
  have he : (fun x => f x+c) = fun x => f x+d+(c-d) := by funext x; ring
  rw [he,H.cost_shift ht hn (f:=fun x => f x+d) (hf.add continuous_const),
    H.centered ht hn hf,zero_mul,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg
    (N.integrate_nonneg K L t (fun _ => zero_le_one) μ) (sq_nonneg _))

theorem reduced_eq (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    N.reduced K L μ f t =
      sInf (range (fun c : ℝ => N.scalarEnergy K L μ (fun x => f x+c) t)) := by
  symm
  exact IsLeast.csInf_eq ⟨⟨N.shift K L μ f t,rfl⟩,by
    rintro _ ⟨c,rfl⟩
    exact H.reduced_le ht hn hf c μ⟩

theorem reduced_continuous (H : Pair K L) (ha : IsCompact A) (hi : A ⊆ Ico (0:ℝ) 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f)
    (μ : Measure X) [μ.IsAddHaarMeasure] : ContinuousOn (N.reduced K L μ f) A := by
  have hc (g : X → ℝ) (hg : Continuous g) : ContinuousOn (N.integrate K L μ g) A :=
    H.moment_continuous ha hi hn hg _ μ
  have h₂ : ContinuousOn (N.scalarEnergy K L μ f) A := hc _ (hf.pow 2)
  intro t ht
  by_cases he : N.integrate K L μ (fun _ => 1) t = 0
  · have hz : N.reduced K L μ f t = 0 := H.mass_zero (hi ht) hn he _
    have hz' : N.scalarEnergy K L μ f t = 0 := H.mass_zero (hi ht) hn he _
    have h₁ := h₂ t ht
    rw [ContinuousWithinAt,hz'] at h₁
    rw [ContinuousWithinAt,hz]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (Eventually.of_forall fun _ => N.integrate_nonneg _ _ _ (fun _ => sq_nonneg _) _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [add_zero] using H.reduced_le (hi hs) hn hf 0 μ
  have hs : ContinuousWithinAt (N.shift K L μ f) A t :=
    (((hc f hf) t ht).div (hc _ continuous_const t ht) he).neg
  have hd := ((h₂ t ht).add (((hc f hf) t ht).mul
    ((continuousWithinAt_const (b:=(2:ℝ))).mul hs))).add
    ((hc (fun _ => 1) continuous_const t ht).mul (hs.pow 2))
  exact hd.congr (fun s hv => H.cost_shift (hi hv) hn hf (N.shift K L μ f s) μ)
    (H.cost_shift (hi ht) hn hf _ μ)

end Pair

end NormalChart
end Paper
end
