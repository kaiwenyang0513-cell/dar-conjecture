module

public import Paper.VolumeLayer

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

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [μ.IsAddHaarMeasure] {ν : Measure Y} [ν.IsAddHaarMeasure]

/-! ## The midpoint consequence of Brunn–Minkowski for the perturbed intersections -/

def offset (F : Y → ℝ) (t q : ℝ) (u : Y) := t+q*F u

omit [Nontrivial Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Offset.small (h : ∃ C, ∀ u, |F u| ≤ C) (ht : t ∈ Ioo a b) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (t,0), Offset F (offset F z.1 z.2) a b := by
  obtain ⟨C,hC⟩ := h
  have hh : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,0), a < z.1-|z.2| * C ∧ z.1+|z.2| * C < b :=
    ((isOpen_lt continuous_const (continuous_fst.sub
      (continuous_snd.abs.mul continuous_const))).inter (isOpen_lt
        (continuous_fst.add (continuous_snd.abs.mul continuous_const)) continuous_const)
          ).eventually_mem (by simpa using ht)
  filter_upwards [hh] with z hz
  refine ⟨fun u _ => ?_,fun u w h => by rw [offset,offset,h]⟩
  have he := abs_le.mp ((abs_mul z.2 (F u)).trans_le
    (mul_le_mul_of_nonneg_left (hC u) (abs_nonneg _)))
  unfold offset
  constructor <;> linarith [hz.1,hz.2]

namespace Pair

omit [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] in
theorem cut_contains (H : Pair K L) (h : ∀ u : Y, ‖u‖ = 1 → G u ∈ Icc (0:ℝ) 1) :
    K ∩ L ⊆ cut K L G := by
  have he : K ∩ L ⊆ stage K L 0 := by
    intro y hy
    rw [H.stage_iff ⟨le_rfl,zero_le_one⟩,blend_zero K H.second.ne]
    exact ⟨hy.2,hy.1⟩
  exact he.trans (H.cut_mono (fun u hu => (h _ hu).1) fun u hu => (h _ hu).2)

omit [Nontrivial Y] [BorelSpace Y] in
theorem cut_pos (H : Pair K L) (h : ∀ u : Y, ‖u‖ = 1 → G u ∈ Icc (0:ℝ) 1)
    (ν : Measure Y) [ν.IsAddHaarMeasure] : 0 < ν.real (cut K L G) :=
  ((H.first.inter H.second).toSolid.pos ν).trans_le
    (measureReal_mono (H.cut_contains h) (H.cut_compact G).measure_lt_top.ne)

theorem midpoint (H : Pair K L) (ν : Measure Y) [ν.IsAddHaarMeasure] (F : Y → ℝ)
    (hp : ∀ u : Y, ‖u‖ = 1 → offset F t q u ∈ Icc (0:ℝ) 1)
    (hm : ∀ u : Y, ‖u‖ = 1 → offset F t (-q) u ∈ Icc (0:ℝ) 1) :
    ν.real (cut K L (offset F t q)) * ν.real (cut K L (offset F t (-q))) ≤
      (ν.real (cut K L (offset F t 0)))^2 := by
  let D (s : ℝ) := cut K L (offset F t s)
  let n := finrank ℝ Y
  have hn : n ≠ 0 := (finrank_pos (R:=ℝ) (M:=Y)).ne'
  have h₁ : 0 < (1/2:ℝ) := by norm_num
  have he : image2 (fun y w : Y => (1/2:ℝ) • y + (1/2:ℝ) • w) (D q) (D (-q)) ⊆ D 0 := by
    rintro _ ⟨y,hy,w,hw,rfl⟩
    refine ⟨H.second.convex hy.1 hw.1 h₁.le h₁.le (by norm_num),fun u hu => ?_⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h₂ := hy.2 u hu
    have h₃ := hw.2 u hu
    unfold level offset at h₂ h₃ ⊢
    linarith only [h₂,h₃]
  have h₂ := Brunn.compact_bm ν hn h₁ h₁ (H.cut_compact _) (H.cut_compact _)
    ((H.first.inter H.second).ne.mono (H.cut_contains hp))
    ((H.first.inter H.second).ne.mono (H.cut_contains hm))
  let r (s : ℝ) := root n (ν.real (D s))
  have hb : 1/2*r q + 1/2*r (-q) ≤ r 0 := h₂.trans
    (root_mono n measureReal_nonneg (measureReal_mono he (H.cut_compact _).measure_lt_top.ne))
  have hr : 0 < r q := root_pos _ (H.cut_pos hp ν)
  have hl : 0 < r (-q) := root_pos _ (H.cut_pos hm ν)
  have hh : r q * r (-q) ≤ (r 0)^2 := by
    have h₃ := pow_le_pow_left₀ (by positivity) hb 2
    nlinarith only [h₃,sq_nonneg (r q - r (-q))]
  have hh' := pow_le_pow_left₀ (mul_pos hr hl).le hh n
  rw [mul_pow,← pow_mul,mul_comm 2 n,pow_mul] at hh'
  simpa only [r,root_pow hn measureReal_nonneg] using hh'

end Pair

end NormalChart
end Paper
end
