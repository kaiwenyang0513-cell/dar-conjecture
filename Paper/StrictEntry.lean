module

public import Paper.ScalarMass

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

/-! ## The closed contact set at an earlier time is strictly inside a later one -/

def scalarClass (N : NormalChart X Y I) (K L : Set Y) (t : ℝ) (f : X → ℝ) :=
  Continuous f ∧ ∀ x ∈ N.domain K L t, ∀ᶠ y in 𝓝 x, f y = f x

namespace Pair
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem strict_entry (H : Pair K L) (hu : ‖u‖ = 1) (hs : s < t) (ht : t < 1)
    (hy : point K L s u ∈ L) : point K L t u ∈ interior L := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hi := (fractions hs.le ht).1
  have hp : (1-t)/(1-s) < 1 := (div_lt_one (sub_pos.mpr (hs.trans ht))).mpr (by linarith)
  have hj := sub_pos.mpr hp
  have hm : point K L t u ∈ L := by
    rw [point_mix K L u hs.le ht]
    exact H.second.convex hy (H.right.contact_mem hn).1 hi.le hj.le (by linarith)
  by_contra he
  obtain ⟨w,hw,hf⟩ := Gauge.exposed H.second ⟨subset_closure hm,he⟩
  have hv := hf.2
  rw [point_mix K L u hs.le ht,inner_add_right,real_inner_smul_right,
    real_inner_smul_right] at hv
  have h₁ := H.second.toSolid.le w hy
  have h₂ := H.second.toSolid.le w (H.right.contact_mem hn).1
  have h₃ : ⟪w,point K L s u⟫ = ConvexVol.Caps.ht L w := h₁.eq_or_lt.elim id fun h =>
    False.elim (by linarith only [hv,mul_lt_mul_of_pos_left h hi,mul_le_mul_of_nonneg_left h₂ hj.le])
  have h₄ : ⟪w,contact L u⟫ = ConvexVol.Caps.ht L w := h₂.eq_or_lt.elim id fun h =>
    False.elim (by linarith only [hv,mul_le_mul_of_nonneg_left h₁ hi.le,mul_lt_mul_of_pos_left h hj])
  obtain ⟨r,hr⟩ := H.right.padded
  obtain rfl := hr.unique H.right.toSolid hu hw (H.right.contact_mem hn)
    ⟨(H.right.contact_mem hn).1,h₄⟩
  exact H.no_contact hu (hs.trans ht) ⟨hy,h₃⟩

theorem compact_inside (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) :
    IsCompact (closure (N.domain K L s)) ∧ closure (N.domain K L s) ⊆ N.domain K L t := by
  have hi : s ∈ Ico (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  obtain ⟨U,hu,hh⟩ := H.confines isCompact_singleton (singleton_subset_iff.mpr hi) hn
  refine ⟨hu.of_isClosed_subset isClosed_closure (closure_minimal (hh _ rfl) hu.isClosed),?_⟩
  have hl : closure (N.domain K L s) ⊆ {x | point K L s (N.u x) ∈ L} :=
    closure_minimal (fun x hx => show point K L s (N.u x) ∈ L from interior_subset (H.at_inside hx))
      (H.second.compact.isClosed.preimage ((H.position_smooth N).continuous.comp
        (continuous_const.prodMk continuous_id')))
  exact fun x hx => sub_pos.mpr ((Gauge.inside H.second).mp
    (H.strict_entry (N.unit x) hst ht (hl hx)))

end Pair

end NormalChart
end Paper
end
