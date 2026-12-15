module

public import Paper.SupportCone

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

/-! ## One smooth support-point map valid on the entire closed domain -/

open Rotations

omit [FiniteDimensional ℝ X] [LinearOrder I] in
theorem window_smoothing (hd : Window D) (b : OrthonormalBasis (Option I) ℝ Y) :
    Limit (roundedAverage b D) D := by
  have hw (i : ℕ) : Window (roundedAverage b D i) := by
    have h := dual_window b (polar_window hd) (Rotations.radius_pos i) i
    rw [involution hd] at h
    exact h
  exact ⟨hw,hd,tendsto_iff_dist_tendsto_zero.mpr (round_close b hd.toSolid)⟩

omit [FiniteDimensional ℝ X] in
theorem Initial.support_limit (h : R.Initial N K L) (hz : Limit Z (K ∩ L))
    (hx : x ∈ closure (R.contactDomain K L)) {w : ℕ → Y} (hw : Tendsto w atTop (𝓝 (R.normal K x)))
    {v : ℕ → Y} (hv : Tendsto v atTop (𝓝 y)) (hf : ∀ i, v i ∈ face (Z i) (w i)) :
    y ∈ face K (R.normal K x) ∧ y ∈ L := by
  have hy := hz.on_face hw hv hf
  have he := R.ray_face h.first x
  have hu : R.ray K x ∈ K ∩ L := ⟨he.1,R.closure_ray h.first h.second hx⟩
  refine ⟨⟨hy.1.1,le_antisymm (h.first.le _ hy.1.1) ?_⟩,hy.1.2⟩
  rw [hy.2,← he.2]
  exact hz.target.le _ hu

def SegmentCondition (R : NormalChart X Y I) (K L D Z : Set Y) (W : Set Y) :=
  ∀ x ∈ closure (R.contactDomain K L), ∀ t ∈ Icc (0:ℝ) 1,
    (1-t) • R.u x + t • contact Z (R.normal D x) ∈ over W

theorem Initial.support_choice (h : R.Initial N K L) (he : R.Seed K L S W ξ) :
    ∃ D : Set Y, SmoothBody D ∧ Window D ∧ R.SegmentCondition K L K D W := by
  let Z := roundedAverage R.b (K ∩ L)
  have hz : Limit Z (K ∩ L) := window_smoothing (h.first.inter h.second) R.b
  have hs (i) : SmoothBody (Z i) := round_smooth R.b hz.target.toSolid i
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨V,hV,hv⟩ := hz.bounded
  let U := closure (R.contactDomain K L) ×ˢ Icc (0:ℝ) 1
  have ht : ∀ᶠ i in atTop, ∀ z ∈ U, (1-z.2) • R.u z.1 +
      z.2 • contact (Z i) (R.normal K z.1) ∈ over W := by
    apply compact_test (h.compact.prod isCompact_Icc)
    intro k hk q _ z hz' hq
    by_contra hn
    obtain ⟨m,hm,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    let v (i : ℕ) := contact (Z (k i)) (R.normal K (q i).1)
    have hv' (i) : v i ∈ face (Z (k i)) (R.normal K (q i).1) :=
      (hs _).contact_mem (Gauge.normal_ne h.first (R.ne_zero _))
    obtain ⟨y,hy,φ,hφ,ht'⟩ := hV.tendsto_subseq (x:=v ∘ m)
      (fun i => hv _ (hv' _).1)
    have ht₀ := hm.comp hφ.tendsto_atTop
    have hx := (continuous_fst.tendsto z).comp (hq.comp ht₀)
    have ht₁ := (continuous_snd.tendsto z).comp (hq.comp ht₀)
    have hw := ((R.normal_continuous h.first ha).tendsto _).comp hx
    obtain ⟨h₁,h₂⟩ := h.support_limit (hz.subseq (hk.comp ht₀)) hz'.1 hw ht'
      (fun i => hv' (m (φ i)))
    have hu := ((tendsto_const_nhds (x:=(1:ℝ))).sub ht₁).smul
      ((R.smooth.continuous.tendsto _).comp hx) |>.add (ht₁.smul ht')
    obtain ⟨i,hi⟩ := (hu.eventually ((open_over he.opened).mem_nhds
      (he.segment h.first h.second hz'.1 h₁ h₂ hz'.2))).exists
    exact hf (φ i) hi
  obtain ⟨i,hi⟩ := ht.exists
  exact ⟨Z i,hs i,hz.each i,fun x hx t ht => hi (x,t) ⟨hx,ht⟩⟩

end NormalChart
end Paper
end
