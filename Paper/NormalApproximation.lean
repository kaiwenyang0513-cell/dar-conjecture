module

public import Paper.NormalJets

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

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## A smooth approximation for the normal pullback trial -/

theorem normal_approximation (R : NormalChart X Y I) (hk : Window K) (hp : Padded K a) :
    ∃ (P : ℕ → Set Y) (b : ℝ), Limit P K ∧ (∀ i, SmoothBody (P i)) ∧
      (∀ i, Padded (P i) b) ∧ ∀ᵐ x ∂volume,
      Tendsto (fun i => fderiv ℝ (R.normal (P i)) x) atTop (𝓝 (fderiv ℝ (R.normal K) x)) := by
  obtain ⟨φ,hφ,hφ'⟩ := hess_subsequence R.b hk hp
  obtain ⟨B,hB,h⟩ := difference hk hp
  let A (i) := R.low K (φ i) (Blur.radius i)
  have ha : Limit A K := regularized_limit R.b hk hφ.tendsto_atTop Blur.positive Blur.shrink
  have hs (i) : SmoothBody (A i) ∧ Padded (A i) (2*(B+2))⁻¹ :=
    approx_smooth R.b hk (Blur.positive i) ((Blur.upper _).trans (by norm_num)) hB h _
  refine ⟨A,_,ha,fun i => (hs i).1,fun i => (hs i).2,
    R.jet_convergence hk hp ha (fun i => (hs i).1) ?_⟩
  have ht := R.directions_limit (F:=fun i => hess (Rotations.avg R.b (φ i) (rate K)))
    (G:=hess (rate K)) (fun _ => measurable_fderiv ℝ _) (measurable_fderiv ℝ _) hφ'
  filter_upwards [ht] with x hx
  have hu := (Blur.shrink.smul
    (tendsto_const_nhds (x:=hess (fun y : Y => ‖y‖) (R.u x)))).add hx
  rw [zero_smul,zero_add] at hu
  refine hu.congr fun i => ?_
  have he : rate (A i) = fun y => Blur.radius i * ‖y‖ +
      Rotations.avg R.b (φ i) (rate K) y := approx_rate R.b hk (Blur.positive i) _
  rw [he]
  exact (R.hess_add (f:=fun y => ‖y‖) (fun _ hu => contDiffAt_id.norm ℝ hu)
    (R.avg_regular hk (φ i)) (Blur.radius i) x).symm

end NormalChart
end Paper
end
