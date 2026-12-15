module

public import Paper.IntegratedSegment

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

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

namespace Ruling
variable {e} (h : Ruling K L T x v δ)
include h

/-! ## A uniform line inequality independent of the smoothing scale -/

theorem smoothed (hβ : Solution e K L T β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∀ b : Idx J p → ℝ,
      ‖mix volume (fine n) (residual e K L T β b) (along x v t) -
        mix volume (fine n) (residual e K L T β b) x‖^2 ≤
        D * ∫ s in Ioc (0:ℝ) t, mix volume n (errorEnergy e K L T β b) (along x v s) := by
  obtain ⟨a,c,M,hc⟩ := hβ.controls
  obtain ⟨D,hD,hd⟩ := hβ.moll
  have hδ := h.pos
  let F := 2*(Control.constantGrad T a c M : ℝ)/δ
  have hF : 0 ≤ F := by unfold F;positivity
  refine ⟨D^2 * F,by positivity,?_⟩
  filter_upwards [h.near hc.toTube] with n hn t ht b
  have hr := Blur.positive n
  have h₀ (s) (hs : s ∈ Icc (0:ℝ) 1) := hn s (h.central hs)
  have hm := (mix_smooth (hc.bending_mem v).locallyIntegrable n).continuous
  have he := (mix_smooth (hβ.error_mem b).locallyIntegrable n).continuous
  have hp (s : ℝ) := mix_positive (hc.bending_nonneg v) n (along x v s)
  have hq (s : ℝ) := mix_positive (μ:=volume)
    (f:=errorEnergy e K L T β b) (Eventually.of_forall (error_nonneg e K L T β b)) n (along x v s)
  have hg := (mix_smooth ((hβ.residual_mem b).locallyIntegrable (by norm_num)) (fine n)).of_le
    (by simp : (1:WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  apply (integrated_segment (x:=x) (v:=v) (hm.comp (along_cont x v)) (he.comp (along_cont x v))
    hp hq hg (div_nonneg hD hr.le) ht (fun _ hs => hd _ _ _ (h₀ _ hs) b)).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hq)
  have hs := h.integrated hc h₀ (left_mem_Icc.mpr zero_le_one) ht ht.1
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  unfold F
  field_simp

end Ruling

end Sweep
end Paper
end
