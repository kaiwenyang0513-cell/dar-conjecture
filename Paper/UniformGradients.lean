module

public import Paper.GraphConvergence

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T O : Set Y}

/-! ## Common compact sets and uniform local Lipschitz constants -/

open scoped NNReal

theorem common_compact (ha : Tendsto A atTop (𝓝 U₀)) (hd : Rounded (U₀ : Set X))
    (hA : ∀ k, Rounded (A k : Set X)) (ho : IsCompact O) :
    ∃ S T, IsCompact S ∧ IsCompact T ∧ T ⊆ interior S ∧ S ⊆ H.base U₀ ∧
      H.pull U₀ O ⊆ T ∧ ∀ᶠ k in atTop, S ⊆ H.base (A k) ∧ H.pull (A k) O ⊆ T := by
  obtain ⟨T,ht,hT,hb⟩ := exists_compact_between (H.pull_compact hd ho)
    (show IsOpen (H.base U₀) from isOpen_interior) inter_subset_left
  obtain ⟨S,hs,hS,hi⟩ := exists_compact_between ht isOpen_interior hb
  refine ⟨S,T,hs,ht,hS,hi,hT.trans interior_subset,?_⟩
  filter_upwards [H.base_eventually ha (fun k => (hA k).toSolid) hs hi,
    H.pull_eventually ha hd hA ho isOpen_interior hT] with k hk hk'
  exact ⟨hk,hk'.trans interior_subset⟩

theorem grad_limit (ha : Tendsto A atTop (𝓝 U₀)) (hd : Rounded (U₀ : Set X))
    (hA : ∀ k, Rounded (A k : Set X)) (hs : IsCompact S) (hi : S ⊆ H.base U₀) :
    TendstoUniformlyOn (fun k => H.grad (A k)) (H.grad U₀) atTop S :=
  uniformContinuous_snd.comp_tendstoUniformlyOn (H.jet_limit ha hd hA hs hi)

theorem uniform_lip (ha : Tendsto A atTop (𝓝 U₀)) (hd : Rounded (U₀ : Set X))
    (hA : ∀ k, Rounded (A k : Set X)) (hp : Padded (U₀ : Set X) a)
    (hq : ∀ k, Padded (A k : Set X) a) (hs : IsCompact S) (hi : S ⊆ H.base U₀) :
    ∃ C : ℝ≥0, LipschitzOnWith C (H.grad U₀) S ∧
      ∀ᶠ k in atTop, LipschitzOnWith C (H.grad (A k)) S := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn ((H.grad_continuous hd).mono hi)
  let R := max M 0 + 1
  have hr : 0 ≤ R := add_nonneg (le_max_right _ _) zero_le_one
  refine ⟨lip R a,(H.lipschitz hd.toSolid hp hr).mono (fun x hx =>
    ⟨hi hx,((hM x hx).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩),?_⟩
  filter_upwards [H.base_eventually ha (fun k => (hA k).toSolid) hs hi,
    Metric.tendstoUniformlyOn_iff.mp (H.grad_limit ha hd hA hs hi) 1 zero_lt_one] with k hk hd'
  apply (H.lipschitz (hA k).toSolid (hq k) hr).mono
  intro x hx
  refine ⟨hk hx,?_⟩
  have hh := hd' x hx
  rw [dist_comm,dist_eq_norm] at hh
  exact (sub_lt_iff_lt_add'.mp ((norm_sub_norm_le _ _).trans_lt hh)).trans_le
    (add_le_add_left ((hM x hx).trans (le_max_left _ _)) _)

end Upper

end Sections
end Paper
end
