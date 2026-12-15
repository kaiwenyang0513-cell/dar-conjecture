module

public import Paper.EqualBlocks

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open WithLp

/-! ## Cutting the interval fibers by a convex function -/
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem thin_convex (hr : 0 < r) (ht : 0 ≤ t) (hf : ConvexOn ℝ D f) :
    Convex ℝ (thin D r f t) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hf.1 hx.1 hy.1 ha hb hab,?_⟩
  change |a*x.snd + b*y.snd| ≤ r*(1-t*f (a • x.fst + b • y.fst))
  have h₁ := hf.2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at h₁
  calc
    _ ≤ |a*x.snd| + |b*y.snd| := abs_add_le _ _
    _ = a*|x.snd| + b*|y.snd| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*(r*(1-t*f x.fst)) + b*(r*(1-t*f y.fst)) :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = r*(1-t*(a*f x.fst+b*f y.fst)) := by
      linear_combination r*hab
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ ht) _) hr.le

theorem thin_closed (hd : IsClosed D) (hf : Continuous f) (r t : ℝ) :
    IsClosed (thin D r f t) := by
  have hp := (fstL 2 ℝ X ℝ).continuous
  have hq := (sndL 2 ℝ X ℝ).continuous
  exact (hd.preimage hp).inter (isClosed_le hq.abs (continuous_const.mul
    (continuous_const.sub (continuous_const.mul (hf.comp hp)))))

variable {M : ℝ}

theorem thin_shell (hd : Window D) (hr : 0 < r) (ht : 0 ≤ t) (hf : ∀ x ∈ D, 0 ≤ f x)
    (hM : 0 < M) (hb : ∀ x ∈ D, f x ≤ M) (h : M*t ≤ 1/2) :
    Laplace.Shell (block D r) (thin D r f t) (M*t) := by
  have hp := mul_nonneg hM.le ht
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := hd.convex.smul_mem_of_zero_mem (interior_subset hd.zero) hx.1
      (show 1-M*t ∈ Icc (0:ℝ) 1 by constructor <;> linarith)
    refine ⟨hx',?_⟩
    change |(1-M*t) * x.snd| ≤ r*(1-t*f ((1-M*t) • x.fst))
    have hh : 0 ≤ 1-M*t := by linarith
    rw [abs_mul,abs_of_nonneg hh]
    apply (mul_le_mul_of_nonneg_left hx.2 hh).trans
    rw [mul_comm (1-M*t)]
    have hv := mul_le_mul_of_nonneg_left (hb _ hx') ht
    rw [mul_comm t M] at hv
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left hv _) hr.le
  have h' := Laplace.nested (block_window hd hr) zero_le_one (le_add_of_nonneg_right hp : 1 ≤ 1+M*t)
  rw [one_smul] at h'
  exact (thin_subset hr ht hf).trans h'

theorem thin_window (hd : Window D) (hr : 0 < r) (ht : 0 ≤ t) (hc : Continuous f)
    (hv : ConvexOn ℝ D f) (hf : ∀ x ∈ D, 0 ≤ f x)
    (hM : 0 < M) (hb : ∀ x ∈ D, f x ≤ M) (h : M*t ≤ 1/2) :
    Window (thin D r f t) := by
  have hs := (thin_shell hd hr ht hf hM hb h).1
  have hk := block_window hd hr
  have hz := interior_mono hs (hk.smul (show 0 < 1-M*t by linarith)).zero
  exact ⟨⟨hk.compact.of_isClosed_subset (thin_closed hd.compact.isClosed hc _ _)
    (thin_subset hr ht hf),thin_convex hr ht hv,0,hz⟩,hz⟩

omit [InnerProductSpace ℝ X] in
theorem small_width (hd : IsCompact D) (hf : Continuous f) :
    ∃ M : ℝ, 0 < M ∧ (∀ x ∈ D, f x ≤ M) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), M*t ≤ 1/2 := by
  obtain ⟨C,hC⟩ := hd.exists_bound_of_continuousOn hf.continuousOn
  let M := max 1 C
  refine ⟨M,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro x hx
    exact (le_abs_self _).trans ((hC x hx).trans (le_max_right _ _))
  have hm : Tendsto (fun t : ℝ => M*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul M
  exact hm.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

end Equality

end Paper
end
