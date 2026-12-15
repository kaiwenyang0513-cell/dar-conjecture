module

public import Paper.NormalDensity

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

open Bochner.Minimum DeRham Compound
variable {p : ℕ} {P : Periods X p} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

variable {l : ℕ} {α β : Smooth X p}

/-! ## One terminal trial controls every earlier time -/

theorem Pair.energy_order (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (hp : p+l = Fintype.card I) (hs : s ∈ Icc 0 t) (ht : t < 1)
    (μ : Measure X) [μ.IsAddHaarMeasure] (α : Smooth X p) :
    N.energy K L μ s α ≤ ((1-s)/(1-t))^l * N.energy K L μ t α := by
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,hs.2.trans_lt ht⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hs.2,ht⟩
  have hi : N.domain K L s ⊆ N.domain K L t := H.domain_nested N hs.2 ht
  have h₁ := H.integrable hs' hn μ α
  have h₂ := H.integrable ht' hn μ α
  have h₃ : 0 ≤ᵐ[μ.restrict (N.domain K L t)] N.energyDensity K L t α :=
    (ae_restrict_mem (H.domain_open N t).measurableSet).mono fun _ hx =>
      H.density_nonneg (Ico_subset_Icc_self ht') (H.gap_on ht hx) α
  have ha := setIntegral_mono_set h₂ h₃ (Eventually.of_forall fun _ hx => hi hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (pow_nonneg
    (div_nonneg (sub_nonneg.mpr hs'.2.le) (sub_nonneg.mpr ht.le)) l))
  rw [← integral_const_mul]
  exact setIntegral_mono_on h₁ ((h₂.mono_set hi).const_mul _) (H.domain_open N s).measurableSet
    (fun _ hx => H.density_order hp hs ht (H.gap_on hs'.2 hx) α)

theorem Pair.upper_positive [Nonempty I] (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hp : 0 < p) (hl : p+l = Fintype.card I)
    (hw : ∃ J, IsCompact J ∧ J ⊆ N.domain K L 0 ∧ P.supported J)
    (hne : ∃ α, P.represents (N.domain K L t) α)
    (ha : P.represents (N.domain K L 0) α) (hr : 0 < r)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ β, P.represents (N.domain K L t) β ∧ ∀ s ∈ Icc 0 t,
      N.energy K L μ s β ≤ ((1-s)/(1-t))^l * (N.energy K L μ 0 α + r) := by
  obtain ⟨β,hβ,h⟩ := H.trial ht hn hp hw hne ha hr μ
  refine ⟨β,hβ,fun s hs => (H.energy_order hn hl hs ht.2 μ β).trans ?_⟩
  exact mul_le_mul_of_nonneg_left h.le (pow_nonneg
    (div_nonneg (sub_nonneg.mpr (hs.2.trans ht.2.le)) (sub_nonneg.mpr ht.2.le)) l)

theorem Pair.upper_zero (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) {α : Smooth X 0} (ha : ClosedOn α (N.domain K L t))
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, ∀ s ∈ Icc 0 t, N.energy K L μ s (α+c • DeRham.one X) ≤
      ((1-s)/(1-t))^(Fintype.card I) * N.energy K L μ 0 α := by
  have hf := H.scalar_class ha
  have hh := H.zero_degree ht hn hf μ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hu := H.reduced_le ⟨le_rfl,zero_lt_one⟩ hn hf.1 0 μ
  simp only [add_zero] at hu
  let c := N.shift K L μ (readZero α) t
  refine ⟨c,fun s hs => (H.energy_order hn (zero_add _) hs ht.2 μ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg
    (div_nonneg (sub_nonneg.mpr (hs.2.trans ht.2.le)) (sub_nonneg.mpr ht.2.le)) _)
  rw [shift_energy,energy_zero]
  exact hh.trans hu

end NormalChart
end Paper
end
