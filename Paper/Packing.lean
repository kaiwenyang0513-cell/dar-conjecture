module

public import Paper.Faces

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace DirectionsLemma

/-! ## The null-set estimate used in the contact and lifting arguments

Each index has a small region in a boundary layer and a corresponding
larger region in the space of differences. If two small regions meet,
either larger region captures the other difference. Greedily remove one
small region at a time. A uniform lower bound makes the process finite.
-/

theorem packing {Y ι : Type*} [MeasurableSpace Y] (μ : Measure Y) (T U : Set Y)
    (B C : ι → Set Y) (point : ι → Y) {a b : ℝ} (ha : 0 < a)
    (ht : μ T < ∞) (hu : μ U < ∞)
    (hb : ∀ i, MeasurableSet (B i)) (hc : ∀ i, μ (C i) < ∞)
    (lower : ∀ i, a ≤ μ.real (B i)) (upper : ∀ i, μ.real (C i) ≤ b * μ.real (B i))
    (cover : ∀ x ∈ T, ∃ i, point i = x ∧ B i ⊆ U)
    (meet : ∀ i j, ¬Disjoint (B i) (B j) → point j ∈ C i)
    (nn : 0 ≤ b) : μ.real T ≤ b * μ.real U := by
  obtain ⟨n,hn⟩ := exists_nat_gt (μ.real U / a)
  replace hn := (div_lt_iff₀ ha).mp hn
  induction n generalizing T U with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact (hn.not_ge measureReal_nonneg).elim
  | succ n ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · rw [measureReal_empty]
      exact mul_nonneg nn measureReal_nonneg
    obtain ⟨i,_,hi⟩ := cover x hx
    have hv : ∀ y ∈ T \ C i, ∃ j, point j = y ∧ B j ⊆ U \ B i := by
      rintro y ⟨hy,hnc⟩
      obtain ⟨j,rfl,hj⟩ := cover y hy
      refine ⟨j,rfl,fun z hz => ⟨hj hz,fun he => hnc (meet i j ?_)⟩⟩
      exact not_disjoint_iff.mpr ⟨z,he,hz⟩
    have hts : μ (T \ C i) < ∞ := measure_lt_top_mono sdiff_subset ht
    have he := measureReal_sdiff hi (hb i) hu.ne
    have hh : μ.real (U \ B i) < (n:ℝ) * a := by
      rw [he]
      rw [Nat.cast_succ] at hn
      linarith [lower i]
    have hr := ih _ _ hts (measure_lt_top_mono sdiff_subset hu) hv hh
    rw [he] at hr
    have hm : T ⊆ (T \ C i) ∪ C i := by rw [sdiff_union_self];exact subset_union_left
    apply (measureReal_mono hm (measure_union_lt_top hts (hc i)).ne).trans
    apply (measureReal_union_le _ _).trans
    linarith [upper i]

/-- Half of the centrally symmetric part of D about p. -/
def patch (D : Set X) (p : X) :=
  {w | (2:ℝ) • w - p ∈ D ∧ (3:ℝ) • p - (2:ℝ) • w ∈ D}

/-- Enlarged region in the space of differences. -/
def enlarged (D : Set X) (x y : X) :=
  (x-y-(8:ℝ) • (x+y)) +ᵥ ((8:ℝ) • patch D (x+y))

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem patch_sub (hd : Convex ℝ D) (p : X) : patch D p ⊆ D := by
  intro w hw
  have h := hd hw.1 hw.2 (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)
  convert h using 1
  module

theorem patch_compact (hd : Solid D) (p : X) : IsCompact (patch D p) := by
  apply hd.compact.of_isClosed_subset _ (patch_sub hd.convex p)
  exact (hd.compact.isClosed.preimage
    ((continuous_const.smul continuous_id).sub continuous_const)).inter
      (hd.compact.isClosed.preimage (continuous_const.sub (continuous_const.smul continuous_id)))

theorem enlarged_compact (hd : Solid D) (x y : X) : IsCompact (enlarged D x y) :=
  ((patch_compact hd _).smul _).vadd _

theorem cross (hd : Convex ℝ D) {x y a b : X} (ha : a+y ∈ D) (hb : x+b ∈ D)
    (h : ¬Disjoint (patch D (x+y)) (patch D (a+b))) : a-b ∈ enlarged D x y := by
  obtain ⟨w,h₁,h₂⟩ := not_disjoint_iff.mp h
  let r := (1/2:ℝ) • ((3:ℝ) • (x+y) - (a+b))
  have hr : r ∈ D := by
    have hh := hd h₁.2 h₂.1 (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    unfold r
    convert hh using 1
    module
  let z := (x+y)+(1/8:ℝ) • ((a-b)-(x-y))
  have hz : z ∈ patch D (x+y) := by
    constructor
    · have hh := hd hr ha (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
      convert hh using 1
      unfold z r
      module
    have hh := hd hr hb (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    convert hh using 1
    unfold z r
    module
  refine ⟨(8:ℝ) • z,mem_smul_set.mpr ⟨z,hz,rfl⟩,?_⟩
  simp only [vadd_eq_add,z]
  module

end

end DirectionsLemma

end Paper
end
