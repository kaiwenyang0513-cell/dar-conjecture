module

public import Paper.ImageEstimate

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

variable [Nontrivial Y] {δ ε : ℝ} {q₀ : ℝ → Y}

/-! ## Extendible segments in a fiber of the joint gradient -/

def along (x v : Y) (s : ℝ) := x+s • v

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem along_cont (x v : Y) : Continuous (along x v) := continuous_const.add
  (continuous_id.smul continuous_const)

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem along_deriv (x v : Y) (s : ℝ) : HasDerivAt (along x v) v s := by
  simpa only [one_smul,along] using! ((hasDerivAt_id' s).smul_const v).const_add x

structure Ruling (K L : Set Y) (T : ℝ) (x v : Y) (δ : ℝ) : Prop where
  pos : 0 < δ
  inside : ∀ s ∈ Icc (-δ) (1+δ), along x v s ∈ region K L T
  same : ∀ s ∈ Icc (-δ) (1+δ), gradient K L (along x v s) = gradient K L x

namespace Ruling
variable (h : Ruling K L T x v δ)
include h

theorem central (hs : s ∈ Icc (0:ℝ) 1) : s ∈ Icc (-δ) (1+δ) :=
  ⟨(neg_nonpos.mpr h.pos.le).trans hs.1,hs.2.trans (le_add_of_nonneg_right h.pos.le)⟩

theorem here (hs : s ∈ Icc (0:ℝ) 1) : along x v s ∈ region K L T :=
  h.inside s (h.central hs)

theorem start : x ∈ region K L T := by
  simpa [along] using h.here (left_mem_Icc.mpr zero_le_one)

theorem past (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    s+δ*(s-t) ∈ Icc (-δ) (1+δ) := by
  constructor
  · nlinarith [h.pos,hs.1,ht.2]
  nlinarith [h.pos,hs.2,ht.1]

theorem ahead (hs : s ∈ Icc (0:ℝ) 1) : s+δ ∈ Icc (-δ) (1+δ) :=
  ⟨(h.central hs).1.trans (le_add_of_nonneg_right h.pos.le),add_le_add_left hs.2 _⟩

theorem behind (hs : s ∈ Icc (0:ℝ) 1) : s-δ ∈ Icc (-δ) (1+δ) :=
  ⟨by linarith [hs.1],(sub_le_self _ h.pos.le).trans (h.central hs).2⟩

theorem affine (ht : Tube K L T) (hs : s ∈ Icc (-δ) (1+δ)) :
    time K L (along x v s) = time K L x + ⟪gradient K L x,along x v s - x⟫ := by
  have hh := ht.supports (h.inside s hs) h.start
  rw [h.same s hs,← neg_sub (along x v s) x,inner_neg_right] at hh
  linarith [ht.supports h.start (h.inside _ hs)]

theorem near (ht : Tube K L T) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-δ) (1+δ),
      closedBall (along x v s) (Blur.radius n) ⊆ region K L T := by
  filter_upwards [Blur.interior_margin (isCompact_Icc.image (along_cont x v)) ht.opened
    (show along x v '' Icc (-δ) (1+δ) ⊆ region K L T from (show MapsTo (along x v) _ _
      from fun _ hs => h.inside _ hs).image_subset)] with n hn s hs
  exact (hn _ ⟨s,hs,rfl⟩).self_of_nhds

end Ruling

end Sweep
end Paper
end
