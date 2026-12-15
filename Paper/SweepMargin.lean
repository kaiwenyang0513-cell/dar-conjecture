module

public import Paper.TimeGraph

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

/-! ## A common positive lower bound for the support speed -/

def Separated (K L : Set Y) (T : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) T, Transverse (blend K L t) L

def Margin (K L : Set Y) (T c : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) T, ∀ u, ‖u‖ = 1 → ∀ y ∈ L, y ∈ face (blend K L t) u →
    c ≤ gap K L u

theorem short (hk : Window K) (hl : Window L) (ha : Transverse K L) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), Separated K L T := by
  by_contra hn
  obtain ⟨τ,hτ,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [Separated,not_forall] at hh
  choose s hs hb using hh
  have ht : Tendsto s atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (hτ.mono_right nhdsWithin_le_nhds) (fun i => (hs i).1) (fun i => (hs i).2)
  obtain ⟨k,hk',he⟩ := exists_seq_forall_of_frequently
    (ht.eventually (gt_mem_nhds zero_lt_one)).frequently
  have ht' := (constant hk).mixture (constant hl) (s₀:=s ∘ k)
    (fun i => ⟨(hs _).1,(he i).le⟩) (ht.comp hk')
  rw [blend_zero K hl.ne] at ht'
  obtain ⟨i,hi⟩ := (ht'.transverse (constant hl) ha).exists
  exact hb (k i) hi

omit [FiniteDimensional ℝ Y] in
theorem Separated.positive (h : Separated K L T) (hk : Window K) (hl : Window L)
    (hT : T < 1) (ht' : t ∈ Icc (0:ℝ) T) (hu : ‖u‖ = 1) (hy : y ∈ L)
    (hf : y ∈ face (blend K L t) u) : 0 < gap K L u := by
  have hs := ht'.2.trans_lt hT
  have he := (h t ht').positive hl.toSolid hu hf hy
  rw [gap,blend_height hk hl ⟨ht'.1,hs.le⟩] at he
  apply pos_of_mul_pos_right (a:=1-t) _ (sub_nonneg.mpr hs.le)
  unfold gap
  linarith

theorem margin_limit (hP : Limit P K) (hZ : Limit Z L) (hT : T < 1)
    (hs : Separated K L T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, Margin (P i) (Z i) T c := by
  by_contra! hn
  have h (i : ℕ) : ∃ n ≥ i, ¬ Margin (P n) (Z n) T (Blur.radius i) :=
    frequently_atTop.mp (hn _ (Blur.positive i)) i
  choose n hn' hh using h
  have ht' : Tendsto n atTop atTop := tendsto_atTop_mono hn' tendsto_id
  simp only [Margin,not_forall,not_le] at hh
  choose t ht₁ w hw y hy hf hg using hh
  obtain ⟨V,hV,hv⟩ := hZ.bounded
  obtain ⟨⟨s,u,x⟩,⟨hs',hu,_⟩,φ,hφ,hc⟩ :=
    (isCompact_Icc.prod ((isCompact_sphere (0:Y) 1).prod hV)).tendsto_subseq
      (x:=fun i => (t i,w i,y i)) (fun i => ⟨ht₁ i,mem_sphere_zero_iff_norm.mpr (hw i),hv _ (hy i)⟩)
  have h₀ := ht'.comp hφ.tendsto_atTop
  have ht₂ : Tendsto (t ∘ φ) atTop (𝓝 s) := (continuous_fst.tendsto (s,u,x)).comp hc
  have hw' : Tendsto (w ∘ φ) atTop (𝓝 u) := (continuous_snd.fst.tendsto (s,u,x)).comp hc
  have hy' : Tendsto (y ∘ φ) atTop (𝓝 x) := (continuous_snd.snd.tendsto (s,u,x)).comp hc
  have hm := (hP.subseq h₀).mixture (hZ.subseq h₀) (s₀:=t ∘ φ)
    (fun i => ⟨(ht₁ _).1,(ht₁ _).2.trans hT.le⟩) ht₂
  have hx : x ∈ L := Selection.limit_mem (hZ.subseq h₀).near hy' (fun i => hy _)
  have hp := hs.positive hP.target hZ.target hT hs' (mem_sphere_zero_iff_norm.mp hu) hx
    (hm.on_face hw' hy' (fun i => hf _))
  have hh₀ := ((hZ.subseq h₀).height (fun i => hw _) hw').sub
    ((hP.subseq h₀).height (fun i => hw _) hw')
  exact hp.not_ge (le_of_tendsto_of_tendsto hh₀ (Blur.shrink.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => (hg (φ i)).le))

end Sweep
end Paper
end
