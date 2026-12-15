module

public import Paper.RadialHessian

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

open Rotations
variable {f g : Y → ℝ}

/-! ## Adding a strictly positive multiple of the spherical metric -/

omit [FiniteDimensional ℝ X] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem hess_add (hf : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ f u)
    (hg : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ g u) (η : ℝ) (x : X) :
    hess (fun u => η * f u + g u) (R.u x) = η • hess f (R.u x) + hess g (R.u x) := by
  have he : fderiv ℝ (fun u => η*f u + g u) =ᶠ[𝓝 (R.u x)]
      η • fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [eventually_ne_nhds (R.ne_zero x)] with u hu
    have h := (hf _ hu).differentiableAt (by simp)
    have k := (hg _ hu).differentiableAt (by simp)
    exact ((h.hasFDerivAt.const_smul η).add k.hasFDerivAt).fderiv
  have h := ((hf _ (R.ne_zero x)).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have k := ((hg _ (R.ne_zero x)).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  rw [hess,he.fderiv_eq,((h.hasFDerivAt.const_smul η).add k.hasFDerivAt).fderiv]

omit [FiniteDimensional ℝ X] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem block_add (hf : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ f u)
    (hg : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ g u) (η : ℝ) (x : X) :
    R.block (fun u => η * f u + g u) x = η • R.block f x + R.block g x := by
  ext i j
  exact congrArg (fun H : Y →L[ℝ] Y →L[ℝ] ℝ => H (R.tangentMap x j) (R.tangentMap x i))
    (R.hess_add hf hg η x)

omit [FiniteDimensional ℝ X] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem block_cont (hf : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ f u) : Continuous (R.block f) := by
  have hc : Continuous (fun x => hess f (R.u x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((hf _ (R.ne_zero x)).fderiv_right (m:=∞) (by simp)).continuousAt_fderiv
        (by simp)).comp (f:=R.u) R.smooth.continuous.continuousAt
  have ht (i : I) : Continuous (R.tangentMap · i) :=
    (R.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  exact continuous_matrix fun i j => (hc.clm_apply (ht j)).clm_apply (ht i)

omit [FiniteDimensional ℝ X]

theorem avg_regular (hd : Window D) (n : ℕ) (u : Y) (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (avg R.b n (rate D)) u := by
  rw [← height_polar hd]
  have h := polar_window hd
  exact avg_smooth R.b (fun _ ha => h.hom ha) h.continuous hu n

theorem avg_psd (hd : Window D) (n : ℕ) (x : X) :
    (R.block (avg R.b n (rate D)) x).PosSemidef := by
  refine Bochner.second_psd ?_ (R.avg_regular hd n _ (R.ne_zero x)) _
  rw [← height_polar hd]
  have h := (polar_window hd).toSolid
  refine ⟨convex_univ,fun y _ z _ a b ha hb _ => ?_⟩
  apply (avg_subadd R.b h n _ _).trans
  rw [avg_hom R.b h n a ha,avg_hom R.b h n b hb,smul_eq_mul,smul_eq_mul]

theorem block_approx (hd : Window D) (he : 0 < η) (n : ℕ) (x : X) :
    R.block (rate (approx R.b D n η)) x =
      η • R.block (fun y => ‖y‖) x + R.block (avg R.b n (rate D)) x := by
  rw [approx_rate R.b hd he]
  exact R.block_add (fun _ hu => contDiffAt_id.norm ℝ hu) (R.avg_regular hd n) _ _

end NormalChart
end Paper
end
