module

public import Paper.SliceBounds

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

/-! ## Returning to time zero on relatively compact subsets of the contact domain -/

variable [Nonempty I] {d} {t₀ : ℕ → ℝ}

theorem Track.pull_limit (h : R.Track K L T) (hw : IsOpen W) (hs : IsCompact (closure W))
    (ha : Measurable α₀) (h₀ : MemLp (R.radialPull d K α₀) 2 (volume.restrict W))
    (ht : ∀ i, t₀ i ∈ Ioo (0:ℝ) T) (hz : Tendsto t₀ atTop (𝓝 0))
    (hi : ∀ i, closure W ⊆ R.contactDomain (blend K L (t₀ i)) L)
    (he : ∀ i, R.pulledEnergy d K L (t₀ i) α₀ ≤ ENNReal.ofReal C)
    (hg : MemLp g 2 (volume.restrict W)) :
    Tendsto (fun i => ∫ x in W, R.radialPull d (blend K L (t₀ i)) α₀ x ⬝ᵥ g x)
      atTop (𝓝 (∫ x in W, R.radialPull d K α₀ x ⬝ᵥ g x)) := by
  let D (i) := blend K L (t₀ i)
  have ht' (i) := h.toTube.in_bounds (Ioo_subset_Icc_self (ht i))
  have hs' (i) := Ico_subset_Icc_self (ht' i)
  have hD : Limit D K := by
    have hh := (constant h.first).mixture (constant h.second) hs' hz
    rwa [blend_zero K h.second.ne] at hh
  obtain ⟨a,ha'⟩ := h.rolling
  have hb (i) : Padded (D i) ((1-T)*a) :=
    reduce_ball (blend_ball ha' h.second (ht' i)) (mul_pos (sub_pos.mpr h.duration.2) ha'.1)
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (ht i).2.le _) ha'.1.le)
  have H₀ : Area.marginal K ≤ Area.marginal (K+L) := by
    have he' := R.area_dominates h.first h.second (left_mem_Icc.mpr zero_le_one)
    rwa [blend_zero K h.second.ne] at he'
  obtain ⟨c,hc,hc₀,hc'⟩ := R.area_floor hD ha' hs
  have hn := R.normal_dominated h.first ha' hw.measurableSet hc
    (fun x hx => hc₀ x (subset_closure hx)) H₀
  have hn' : ∀ᶠ i in atTop, DominatedMap (volume.restrict W) (Area.marginal (K+L))
      c⁻¹ (R.normal (D i)) := by
    filter_upwards [hc'] with i hi'
    exact R.normal_dominated (hD.each i) (hb i) hw.measurableSet hc
      (fun x hx => hi' x (subset_closure hx)) (R.area_dominates h.first h.second (hs' i))
  obtain ⟨l,hl,hl'⟩ := R.normal_control hD ha' hb hs
  obtain ⟨B,hB⟩ := h.pull_bounds hw hs ha hD hb ht (fun i => rfl) hi he
  exact R.dominated_pull d hw hs ha hl hl' (R.normals_tend hD ha' hs)
    (inv_pos.mpr hc) hn hn' h₀ hB hg

end NormalChart
end Paper
end
