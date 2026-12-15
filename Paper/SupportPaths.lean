module

public import Paper.SupportSelection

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

/-! ## Normalizing the approximating support point on a neighborhood of the sphere -/

omit [FiniteDimensional ℝ X] in
theorem Initial.moving_segments (h : R.Initial N K L) (hz : Limit P K)
    (hd : SmoothBody D) (ho : IsOpen W) (hs : R.SegmentCondition K L K D W) :
    ∀ᶠ i in atTop, R.SegmentCondition K L (P i) D W := by
  obtain ⟨a,ha⟩ := h.left
  have ht : ∀ᶠ i in atTop, ∀ z ∈ closure (R.contactDomain K L) ×ˢ Icc (0:ℝ) 1,
      (1-z.2) • R.u z.1 + z.2 • contact D (R.normal (P i) z.1) ∈ over W := by
    apply compact_test (h.compact.prod isCompact_Icc)
    intro k hk q _ z hz' hq
    have hx := (R.smooth.continuous.tendsto _).comp ((continuous_fst.tendsto z).comp hq)
    have ht' := (continuous_snd.tendsto z).comp hq
    have hn := (hz.subseq hk).normal ha hx (fun i => R.ne_zero _) (R.ne_zero _)
    have hd' := (hd.smooth_contact (Gauge.normal_ne h.first (R.ne_zero _))).continuousAt.tendsto.comp hn
    have hu := ((tendsto_const_nhds (x:=(1:ℝ))).sub ht').smul hx |>.add (ht'.smul hd')
    exact hu.eventually ((open_over ho).mem_nhds (hs _ hz'.1 _ hz'.2))
  exact ht.mono fun i hi x hx t ht' => hi (x,t) ⟨hx,ht'⟩

omit [Nontrivial Y] in
theorem support_map (hd : SmoothBody D) (hw : Window D) :
    ∃ g : Y → Y, ContDiff ℝ ∞ g ∧ ∀ u : Y, ‖u‖ = 1 → g u = unitize (contact D u) := by
  have ht (u : Y) (hu : u ≠ 0) : contact D u ≠ 0 := by
    intro he
    have hh := (hd.contact_mem hu).2
    rw [he,inner_zero_right] at hh
    exact (ht_pos hw hu).ne hh
  obtain ⟨g,hg,he⟩ := extension (f:=unitize ∘ contact D) (isCompact_sphere (0:Y) 1)
    (isOpen_ne_fun continuous_id continuous_const)
    (fun y hy => norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hy).trans_ne one_ne_zero))
    (fun u hu => by
      have h := hd.smooth_contact hu
      exact ((h.norm ℝ (ht u hu)).inv (norm_ne_zero_iff.mpr (ht u hu))).smul h)
  exact ⟨g,hg,fun u hu => (he u (mem_sphere_zero_iff_norm.mpr hu)).eq_of_nhds⟩

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem same_period {T : Current X p} {f g : X → Y}
    (h : T.Cycle) (hb : T.BoundedOn S) (ha : ClosedOn ξ W)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : EqOn f g S)
    (hw : MapsTo f S W) : T (pull g hg ξ) = T (pull f hf ξ) := by
  let F (q : X × ℝ) := f q.1 + q.2 • (g q.1 - f q.1)
  have hh : ContDiff ℝ ∞ F := (hf.comp contDiff_fst).add (contDiff_snd.smul
    ((hg.comp contDiff_fst).sub (hf.comp contDiff_fst)))
  apply h.transport hb ha hf hg hh (by ext; simp [F]) (by ext; simp [F])
  intro x hx t _
  simpa only [F,← he hx,sub_self,smul_zero,add_zero] using hw hx

end NormalChart
end Paper
end
