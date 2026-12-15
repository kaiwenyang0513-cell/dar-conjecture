module

public import Paper.TimeLimit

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

variable [Nontrivial Y] {S : Set Y} {k : ℕ → ℕ}
namespace Converges
variable (h : Converges P Z K L T)
include h

/-! ## Convergence of the first derivatives on moving graphs -/

theorem gradient_limit (hy : y ∈ region K L T) (hq : Tendsto q atTop (𝓝 y))
    (hi : ∀ i, q i ∈ region (P i) (Z i) T) :
    Tendsto (fun i => gradient (P i) (Z i) (q i)) atTop (𝓝 (gradient K L y)) := by
  have hh := h.left.mixture h.right (fun i =>
    Ico_subset_Icc_self ((h.each i).occurs (hi i)).2.1) (h.time_limit hy hq hi)
  obtain ⟨a,ha⟩ := h.limit.ball (h.limit.occurs hy).2.1
  have hu : Tendsto (fun i => outward (P i) (Z i) (q i)) atTop (𝓝 (outward K L y)) :=
    hh.normal ha hq (fun i => (h.each i).nonzero (hi i)) (h.limit.nonzero hy)
  have hv (i : ℕ) := (h.each i).unit (hi i)
  exact (((h.right.height hv hu).sub (h.left.height hv hu)).inv₀
    (h.limit.gap_pos hy).ne').smul hu

def jet (K L : Set Y) (y : Y) :=
  (time K L y,gradient K L y)

theorem jet_limit (hs : IsCompact S) (hi : S ⊆ region K L T) :
    TendstoUniformlyOn (fun i => jet (P i) (Z i)) (jet K L) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually (h.inner hs hi))
  have hh (n) : ∃ b ∈ S, b ∈ region (P (k n)) (Z (k n)) T ∧
      δ ≤ dist (jet K L b) (jet (P (k n)) (Z (k n)) b) := by
    have hn := (hk' n).1
    push Not at hn
    obtain ⟨b,hb,hb'⟩ := hn
    exact ⟨b,hb,(hk' n).2 hb,hb'⟩
  choose q hq hh hl using hh
  obtain ⟨y,hy,φ,hφ,hc⟩ := hs.tendsto_subseq hq
  have h₀ := h.subseq (hk.comp hφ.tendsto_atTop)
  have h₁ : Converges (fun _ => K) (fun _ => L) K L T :=
    ⟨h.limit,fun _ => h.limit,constant h.left.target,constant h.right.target⟩
  have ha := (h₁.time_limit (hi hy) hc (fun i => hi (hq _))).prodMk_nhds
    (h₁.gradient_limit (hi hy) hc (fun i => hi (hq _)))
  have hb := (h₀.time_limit (hi hy) hc (fun i => hh _)).prodMk_nhds
    (h₀.gradient_limit (hi hy) hc (fun i => hh _))
  have hp := ha.dist hb
  rw [dist_self] at hp
  exact hδ.not_ge (ge_of_tendsto hp (Eventually.of_forall fun i => hl (φ i)))

theorem uniform_grad (hs : IsCompact S) (hi : S ⊆ region K L T) :
    TendstoUniformlyOn (fun i => gradient (P i) (Z i)) (gradient K L) atTop S :=
  uniformContinuous_snd.comp_tendstoUniformlyOn (h.jet_limit hs hi)

theorem uniform_time (hs : IsCompact S) (hi : S ⊆ region K L T) :
    TendstoUniformlyOn (fun i => time (P i) (Z i)) (time K L) atTop S :=
  uniformContinuous_fst.comp_tendstoUniformlyOn (h.jet_limit hs hi)

end Converges
end Sweep
end Paper
end
