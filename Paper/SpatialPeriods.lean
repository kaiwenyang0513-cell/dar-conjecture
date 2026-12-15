module

public import Paper.TestPairing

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

/-! ## Periods on a spatial slice before taking the weak limit -/

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem Track.spatial_trial (h : R.Track K L T) (ha : N.Front K L T)
    (hz : z ∈ R.radialSlab K L T) (α : Smooth X p) :
    R.spatialPull d (blend K L z.1) (N.trial d K L T α) z.2 =
      R.transport N (blend K L z.1) α z.2 := by
  have hi : z.1 ∈ Ioo (0:ℝ) 1 := ⟨hz.1.1,(h.in_interval hz).2⟩
  have hr := (R.ray_smooth (h.toTube.window (h.in_interval hz))
    (ha.pair.smooth_blend hi)).differentiable (by simp) z.2
  have hn := (ha.label_smooth (h.into hz)).differentiableAt (by simp)
  have he : R.transfer N (blend K L z.1) =ᶠ[𝓝 z.2] N.label K L ∘ R.ray (blend K L z.1) :=
    (h.normal_along hz).mono fun x hx => congrArg N.proj hx
  rw [spatialPull,transport,pullField,pullField,he.eq_of_nhds,he.fderiv_eq,
    fderiv_comp z.2 (f:=R.ray (blend K L z.1)) hn hr,pull_comp _ d.toBasis]
  exact congrArg (pullVector R.e.toBasis d.toBasis _)
    (N.trial_on d α (h.into hz))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem Approx.test_period (h : R.Approx N K L Q T h₀ P Z τ) (i : ℕ)
    (hi : R.Track (P i) (Z i) T) (ht : t ∈ Ioo (0:ℝ) T)
    (hw : MeasurableSet W) (hx : W ⊆ R.contactDomain (blend (P i) (Z i) t) (Z i))
    (hc : R.ceiling Q W g r) :
    R.pairing d (P i) (Z i) W (N.trials d P Z T τ i) g t ≤ r := by
  let t₀ : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
  let C := (h.recover.journey i).maps t₀
  have hh := h.recover.periods i t₀
  apply le_trans _ (hc (pull C.out C.forward (τ i))
    ⟨fun _ h' => hh.1 _ (hx h'),hh.2⟩)
  apply le_of_eq
  apply setIntegral_congr_fun hw
  intro x h'
  have hz : (t,x) ∈ R.radialSlab (P i) (Z i) T := ⟨ht,hx h'⟩
  exact congrArg (fun v => v ⬝ᵥ g x)
    ((hi.spatial_trial d (h.front i) hz (τ i)).trans (C.pull_field (τ i) (hx h')))

end NormalChart
end Paper
end
