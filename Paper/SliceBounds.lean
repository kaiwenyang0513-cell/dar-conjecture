module

public import Paper.RadialBounds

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

/-! ## A uniform local square bound along energy-bounded times -/

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem local_square (R : NormalChart X Y I) (hw : MeasurableSet W)
    (hi : W ⊆ R.contactDomain D L) (hβ : Measurable β)
    (ha : 0 < a) (hf : ∀ x ∈ W, a ≤ R.area D x)
    (hc : 0 < c) (hg : ∀ x ∈ W, c ≤ gap K L (R.normal D x))
    (hb : 0 < B) (hm : ∀ x ∈ W, ∀ i : Idx I p, lift p (R.second D x) i i ≤ B)
    (he : R.radialEnergy K L D β ≤ ENNReal.ofReal C) :
    MemLp β 2 (volume.restrict W) ∧
    size (volume.restrict W) β ≤ (ENNReal.ofReal C).toReal / (c^(p+1)*a*B⁻¹) := by
  have hp : 0 < c^(p+1)*a*B⁻¹ := by positivity
  have hh : (∫⁻ x in W, R.radialDensity K L D β x) ≤ ENNReal.ofReal C :=
    (lintegral_mono_set hi).trans he
  have hx : ∀ᵐ x ∂volume.restrict W, ENNReal.ofReal ((c^(p+1)*a*B⁻¹)*‖β x‖^2) ≤
      R.radialDensity K L D β x := by
    filter_upwards [ae_restrict_mem hw] with x hx
    rw [radialDensity,mul_assoc,ENNReal.ofReal_mul (mul_pos (pow_pos hc _) ha).le]
    apply mul_le_mul' _ (norm_lower hb (hm x hx) _)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ hc.le (hg x hx) _)
      (hf x hx) ha.le (pow_nonneg (hc.le.trans (hg x hx)) _))
  obtain ⟨h₁,h₂⟩ := l2_lower hp hx hβ.aestronglyMeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)
  exact ⟨h₁,(le_div_iff₀' hp).mpr ((ENNReal.ofReal_le_iff_le_toReal
    ENNReal.ofReal_ne_top).mp (h₂.trans hh))⟩

variable {t₀ : ℕ → ℝ} {d}

theorem Track.pull_bounds (h : R.Track K L T) (hw : IsOpen W) (hs : IsCompact (closure W))
    (ha : Measurable α₀) (hP : Limit P K) (hb : ∀ i, Padded (P i) b)
    (ht : ∀ i, t₀ i ∈ Ioo (0:ℝ) T) (hd : ∀ i, P i = blend K L (t₀ i))
    (hi : ∀ i, closure W ⊆ R.contactDomain (P i) L)
    (he : ∀ i, R.radialEnergy K L (P i) (R.radialPull d (P i) α₀) ≤ ENNReal.ofReal C) :
    ∃ M, ∀ᶠ i in atTop, MemLp (R.radialPull d (P i) α₀) 2 (volume.restrict W) ∧
      size (volume.restrict W) (R.radialPull d (P i) α₀) ≤ M := by
  obtain ⟨a,h₀⟩ := h.rolling
  obtain ⟨c,hc,_,hA⟩ := R.area_floor hP h₀ hs
  obtain ⟨B,hB,hB'⟩ := R.second_bound hP hb hw hs p
  obtain ⟨a',c',M,H⟩ := h.bounds
  refine ⟨(ENNReal.ofReal C).toReal / (c'^(p+1)*c*B⁻¹),?_⟩
  filter_upwards [hA,hB'] with i h₁ h₂
  refine R.local_square hw.measurableSet (subset_closure.trans (hi i))
    (R.radialPull_measurable d (hP.each i) (hb i) ha) hc
    (fun x hx => h₁ x (subset_closure hx)) H.speed_pos ?_ hB h₂ (he i)
  intro x hx
  have hv : R.ray (P i) x ∈ interior L := hi i (subset_closure hx)
  exact H.margin (t₀ i) (Ioo_subset_Icc_self (ht i)) _ (R.normal_unit (hP.each i) x)
    _ (interior_subset hv) (by rw [← hd];exact R.ray_face (hP.each i) x)

end NormalChart
end Paper
end
