module

public import Paper.NormalDomination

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
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

open scoped NNReal
variable {F : ℕ → X → Y} {e : X → Y} {v : X → Idx J p → ℝ}
    {w : ℕ → X → Idx J p → ℝ} {l : ℝ≥0} {σ : Measure Y}

/-! ## Uniform bounds on the second fundamental forms in a fixed inner set -/

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem normals_tend (R : NormalChart X Y I) (hP : Limit P K) (hp : Padded K a)
    (hs : IsCompact S) : TendstoUniformlyOn (fun i => R.normal (P i)) (R.normal K) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply compact_test hs
  intro k hk q _ x _ ht
  have hn := (hP.subseq hk).normal hp ((R.smooth.continuous.tendsto _).comp ht)
    (fun _ => R.ne_zero _) (R.ne_zero x)
  have he := (((R.normal_continuous hP.target hp).tendsto x).comp ht).dist hn
  change Tendsto _ _ (𝓝 (dist (R.normal K x) (R.normal K x))) at he
  rw [dist_self] at he
  exact he.eventually (gt_mem_nhds hε)

omit [FiniteDimensional ℝ X] in
theorem normal_control (R : NormalChart X Y I) (hP : Limit P K) (hp : Padded K a)
    (hb : ∀ i, Padded (P i) b) (hs : IsCompact S) :
    ∃ C : ℝ≥0, LipschitzOnWith C (R.normal K) S ∧
      ∀ᶠ i in atTop, LipschitzOnWith C (R.normal (P i)) S := by
  obtain ⟨A,hA⟩ := R.normal_lipschitz (constant hP.target) (fun _ => hp) hs
  obtain ⟨B,hB⟩ := R.normal_lipschitz hP hb hs
  obtain ⟨i,hi⟩ := hA.exists
  exact ⟨max A B,hi.weaken (le_max_left _ _),hB.mono fun _ hh => hh.weaken (le_max_right _ _)⟩

omit [FiniteDimensional ℝ X] in
theorem second_bound (R : NormalChart X Y I) (hP : Limit P K)
    (hp : ∀ i, Padded (P i) a) (hw : IsOpen W) (hs : IsCompact (closure W)) (p : ℕ) :
    ∃ B, 0 < B ∧ ∀ᶠ n in atTop, ∀ x ∈ W, ∀ i : Idx I p, lift p (R.second (P n) x) i i ≤ B := by
  obtain ⟨A,hA⟩ := R.normal_lipschitz hP hp hs
  obtain ⟨D,hD⟩ := R.ray_lipschitz hP hs
  obtain ⟨B,hB,hh⟩ := bounded_minors (I:=I) p ((D:ℝ)*A)
  refine ⟨B,hB,?_⟩
  filter_upwards [hA,hD] with n hn hd
  intro x hx i
  apply (le_abs_self _).trans (hh _ ?_ _ _)
  have hu := mem_of_superset (hw.mem_nhds hx) subset_closure
  intro j k
  have h₁ := (fderiv ℝ (R.ray (P n)) x).le_of_opNorm_le
    (norm_fderiv_le_of_lipschitzOn ℝ hu hd) (R.e j)
  have h₂ := (fderiv ℝ (R.normal (P n)) x).le_of_opNorm_le
    (norm_fderiv_le_of_lipschitzOn ℝ hu hn) (R.e k)
  rw [R.e.orthonormal.1,mul_one] at h₁ h₂
  exact (norm_inner_le_norm _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))

end NormalChart
end Paper
end
