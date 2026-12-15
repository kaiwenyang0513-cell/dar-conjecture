module

public import Paper.LevelIncrements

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

namespace Cuts
variable {r₁ r₂ : ℝ}

/-! ## All intermediate quantiles have the same translation -/

variable (h : MidCase K L D)
include h

theorem MidCase.increment (hu : u ≠ 0) (ha : a ∈ Ioo 0 (size K)) (hb : b ∈ Ioo 0 (size K))
    (hab : a < b) : level K u b - level K u a ≤ level L u b - level L u a := by
  have hl : b ∈ Ioo 0 (size L) := by rwa [← h.sizes.1]
  by_contra! hh
  obtain ⟨y,hy,hy'⟩ := exists_between (show level L u b <
    level K u b - level K u a + level L u a by linarith only [hh])
  have h₁ := above_level h.right hu hl hy
  let d₀ := min (size K) (ordinate L u y) - b
  have hp : 0 < d₀ := sub_pos.mpr (lt_min hb.2 h₁)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d₀)
  have hn' : 0 < (n:ℝ) := (div_pos (sub_pos.mpr hab) hp).trans hn
  let δ := (b-a) / (n:ℝ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hab) hn'
  have he : a+n*δ = b := by rw [show (n:ℝ)*δ = b-a from mul_div_cancel₀ _ hn'.ne'];ring
  have hl' : b+δ < min (size K) (ordinate L u y) := by
    have hh : δ < d₀ := (div_lt_iff₀ hn').mpr (by
      rw [mul_comm];exact (div_lt_iff₀ hp).mp hn)
    exact (lt_sub_iff_add_lt'.mp hh)
  have hx (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ n+1) :
      a+v*δ ∈ Ioo 0 (size K) := by
    refine ⟨add_pos_of_pos_of_nonneg ha.1 (mul_nonneg hv hd.le),?_⟩
    have hm := mul_le_mul_of_nonneg_right hv' hd.le
    rw [add_mul,one_mul] at hm
    linarith only [hm,he,hl'.trans_le (min_le_left _ _)]
  have ht := telescoping (f:=level K u) (g:=level L u) (N:=n) (a:=a) (δ:=δ)
    (fun k hk => by
      have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
      apply h.cross hu (hx k (by positivity) (by linarith only [hk'])) _
        (hx (k+1) (by positivity) (by linarith only [hk']))
      · ring
      · rw [← h.sizes.1]
        exact hx (k+2) (by positivity) (by linarith only [hk']))
  rw [he,add_mul,one_mul,← add_assoc,he] at ht
  have hb' : b+δ ∈ Ioo 0 (size L) := by
    rw [← h.sizes.1]
    exact ⟨add_pos hb.1 hd,hl'.trans_le (min_le_left _ _)⟩
  have h₂ := (level_le h.right hu hb').mpr (hl'.le.trans (min_le_right _ _))
  have h₃ := level_mono h.right hu (show a ∈ Ioo 0 (size L) by rwa [← h.sizes.1])
    (show a+δ ∈ Ioo 0 (size L) from ⟨add_pos ha.1 hd,by linarith only [hb'.2,hab]⟩)
    (by linarith only [hd])
  linarith only [hy',ht,h₂,h₃]

theorem MidCase.difference (hu : u ≠ 0) :
    ∃ c : ℝ, ∀ r ∈ Ioo 0 (size K), level K u r = level L u r + c := by
  obtain ⟨a,ha⟩ := nonempty_Ioo.mpr (size_pos h.left)
  have aux {r s : ℝ} (hr : r ∈ Ioo 0 (size K)) (hs : s ∈ Ioo 0 (size K)) (hlt : r < s) :
      level K u s - level K u r = level L u s - level L u r :=
    (h.increment hu hr hs hlt).antisymm
      (h.symm.increment hu (by rwa [← h.sizes.1]) (by rwa [← h.sizes.1]) hlt)
  refine ⟨level K u a - level L u a,fun r hr => ?_⟩
  rcases lt_trichotomy a r with hlt|rfl|hlt
  · linarith only [aux ha hr hlt]
  · ring
  linarith only [aux hr ha hlt]

end Cuts

end Area

end Paper
end
