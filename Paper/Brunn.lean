module

public import Paper.Foundation

@[expose] public section

section PartBoxes

/-!
The elementary Brunn–Minkowski proof by successive parallel cuts.
This first file is the minimum-volume inequality for coordinate boxes.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ConvexVol
namespace Boxes

variable {ι : Type*}

def rect (a b : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun i => Ioc (a i) (b i)

theorem mem_rect {a b x : ι → ℝ} : x ∈ rect a b ↔ ∀ i, a i < x i ∧ x i ≤ b i :=
  mem_univ_pi

variable [Fintype ι] {a b c d : ι → ℝ} {α β : ℝ}

theorem bounded_rect : Bornology.IsBounded (rect a b) := by
  apply (isCompact_Icc (a := a) (b := b)).isBounded.subset
  intro x hx
  exact ⟨fun i => (mem_rect.mp hx i).1.le, fun i => (mem_rect.mp hx i).2⟩

theorem vol_rect (h : a ≤ b) : volume.real (rect a b) = ∏ i, (b i - a i) :=
  Real.volume_pi_Ioc_toReal h

/-- The minimum-volume form, relative to any finite outer volume set. -/
def Test (α β : ℝ) (A B : Set (ι → ℝ)) : Prop :=
  ∀ W : Set (ι → ℝ), volume W ≠ ∞ →
    (∀ x ∈ A, ∀ y ∈ B, α • x + β • y ∈ W) →
    min (volume.real A) (volume.real B) ≤ volume.real W

omit [Fintype ι] in
theorem rect_interp (ha : ∀ i, a i < b i) (hb : ∀ i, c i < d i)
    (hα : 0 < α) (hβ : 0 < β)
    {z : ι → ℝ} (hz : z ∈ rect (α • a + β • c) (α • b + β • d)) :
    ∃ x ∈ rect a b, ∃ y ∈ rect c d, α • x + β • y = z := by
  let w := fun i => α * (b i - a i) + β * (d i - c i)
  let u := fun i => (z i - (α * a i + β * c i)) / w i
  have hw : ∀ i, 0 < w i := fun i =>
    add_pos (mul_pos hα (sub_pos.mpr (ha i))) (mul_pos hβ (sub_pos.mpr (hb i)))
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := by
    intro i
    obtain ⟨h₁,h₂⟩ := mem_rect.mp hz i
    change α * a i + β * c i < z i at h₁
    change z i ≤ α * b i + β * d i at h₂
    refine ⟨div_pos (sub_pos.mpr h₁) (hw i), (div_le_one (hw i)).mpr ?_⟩
    unfold w
    linarith
  let v := fun (p q : ι → ℝ) i => p i + u i * (q i - p i)
  have hv : ∀ p q : ι → ℝ, (∀ i, p i < q i) → v p q ∈ rect p q := by
    intro p q hpq
    apply mem_rect.mpr
    intro i
    have h := sub_pos.mpr (hpq i)
    refine ⟨lt_add_of_pos_right _ (mul_pos (hu i).1 h), ?_⟩
    unfold v
    linarith [mul_le_mul_of_nonneg_right (hu i).2 h.le]
  refine ⟨v a b,hv _ _ ha,v c d,hv _ _ hb,?_⟩
  ext i
  have he : u i * w i = z i - (α * a i + β * c i) :=
    div_mul_cancel₀ _ (hw i).ne'
  change α * (a i + u i * (b i - a i)) + β * (c i + u i * (d i - c i)) = z i
  unfold w at he
  linarith

private theorem rectangular_product (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    min (∏ i, p i) (∏ i, q i) ≤ ∏ i, (α * p i + β * q i) := by
  let m := min (∏ i, p i) (∏ i, q i)
  have hm : 0 < m := lt_min (Finset.prod_pos fun i _ => hp i) (Finset.prod_pos fun i _ => hq i)
  calc
    m = m ^ α * m ^ β := by rw [← Real.rpow_add hm, hsum, Real.rpow_one]
    _ ≤ (∏ i, p i) ^ α * (∏ i, q i) ^ β := by
      exact mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) hα.le)
        (Real.rpow_le_rpow hm.le (min_le_right _ _) hβ.le) (Real.rpow_nonneg hm.le _)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hp i).le) _)
    _ = ∏ i, (p i ^ α * q i ^ β) := by
      rw [Finset.prod_mul_distrib,
        Real.finsetProd_rpow _ p (fun i _ => (hp i).le),
        Real.finsetProd_rpow _ q (fun i _ => (hq i).le)]
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => mul_nonneg
      (Real.rpow_nonneg (hp i).le _) (Real.rpow_nonneg (hq i).le _))
      (fun i _ => Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
        (hp i).le (hq i).le hsum)

theorem rectangles (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    (a b c d : ι → ℝ) : Test α β (rect a b) (rect c d) := by
  intro W hW hsub
  by_cases hx : (rect a b).Nonempty
  · by_cases hy : (rect c d).Nonempty
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      have ha : ∀ i, a i < b i := fun i =>
        (mem_rect.mp hx i).1.trans_le (mem_rect.mp hx i).2
      have hb : ∀ i, c i < d i := fun i =>
        (mem_rect.mp hy i).1.trans_le (mem_rect.mp hy i).2
      have hab : α • a + β • c ≤ α • b + β • d := fun i => add_le_add
        (mul_le_mul_of_nonneg_left (ha i).le hα.le) (mul_le_mul_of_nonneg_left (hb i).le hβ.le)
      have hi : rect (α • a + β • c) (α • b + β • d) ⊆ W := by
        intro z hz
        obtain ⟨v,hv,w,hw,rfl⟩ := rect_interp ha hb hα hβ hz
        exact hsub v hv w hw
      refine le_trans ?_ (measureReal_mono hi hW)
      rw [vol_rect (show a ≤ b from fun i => (ha i).le),
          vol_rect (show c ≤ d from fun i => (hb i).le), vol_rect hab]
      refine (rectangular_product (fun i => b i - a i) (fun i => d i - c i)
        (fun i => sub_pos.mpr (ha i)) (fun i => sub_pos.mpr (hb i)) hα hβ hsum).trans_eq ?_
      apply Finset.prod_congr rfl
      intro i _
      change α * (b i - a i) + β * (d i - c i) = (α * b i + β * d i) - (α * a i + β * c i)
      ring
    · rw [not_nonempty_iff_eq_empty.mp hy, measureReal_empty]
      exact (min_le_right _ _).trans measureReal_nonneg
  · rw [not_nonempty_iff_eq_empty.mp hx, measureReal_empty]
    exact (min_le_left _ _).trans measureReal_nonneg

theorem Test.swap {A B : Set (ι → ℝ)} (h : Test α β A B) : Test β α B A := by
  intro W hW hs
  rw [min_comm]
  exact h W hW fun x hx y hy => by rw [add_comm]; exact hs y hy x hx

end Boxes
end ConvexVol
end

end PartBoxes

section PartCuts

/-! Synchronized parallel cuts. A cut on the second set can be chosen
so that the two minima of the volumes add to the original minimum. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ConvexVol
namespace Boxes

variable {ι : Type*}

def half (i : ι) (t : ℝ) : Set (ι → ℝ) := {x | x i ≤ t}

variable [Fintype ι] {A B : Set (ι → ℝ)} {α β : ℝ}

omit [Fintype ι] in
theorem measurable_half (i : ι) (t : ℝ) : MeasurableSet (half i t) :=
  measurableSet_le (measurable_pi_apply i) measurable_const

theorem continuous_cut (hA : Bornology.IsBounded A) (i : ι) :
    Continuous (fun t => volume.real (A ∩ half i t)) := by
  let μ := (volume : Measure (ι → ℝ)).restrict A
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  let F := fun t => (half i t).indicator (fun _ => (1 : ℝ))
  have hrep : (fun t => volume.real (A ∩ half i t)) =
      (fun t => ∫ x, F t x ∂μ) := by
    ext t
    unfold F μ
    rw [integral_indicator_const 1 (measurable_half i t), smul_eq_mul, mul_one,
      measureReal_restrict_apply (measurable_half i t), inter_comm]
  rw [hrep]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun s =>
      (measurable_const.indicator (measurable_half i s)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun s => Eventually.of_forall (fun x => by
      by_cases hx : x ∈ half i s
      · simp [F, Set.indicator_of_mem hx]
      · simp [F, Set.indicator_of_notMem hx]))
  · exact integrable_const _
  · have hzero : volume {x : ι → ℝ | x i = t} = 0 :=
      Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) i t
    have he : ∀ᵐ x ∂μ, x i ≠ t := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hzero)
    filter_upwards [he] with x hx
    rcases hx.lt_or_gt with h|h
    · refine (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with s hs
      exact Set.indicator_of_mem (show x ∈ half i s from hs.le) _
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with s hs
      exact Set.indicator_of_notMem (show x ∉ half i s from not_le.mpr hs) _

theorem bounded_coords (hA : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ A, ∀ i, -C < x i ∧ x i ≤ C := by
  obtain ⟨M, hM⟩ := hA.exists_norm_le
  refine ⟨|M| + 1, by linarith [abs_nonneg M], ?_⟩
  intro x hx i
  have h := (norm_le_pi_norm x i).trans (hM x hx)
  rw [Real.norm_eq_abs, abs_le] at h
  constructor <;> linarith [le_abs_self M]

theorem exact_cut (hA : Bornology.IsBounded A) (i : ι)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ volume.real A) :
    ∃ t, volume.real (A ∩ half i t) = m := by
  obtain ⟨C, hC, hc⟩ := bounded_coords hA
  have h₁ : A ∩ half i (-C) = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (not_le_of_gt (hc x hx.1 i).1) hx.2
  have h₂ : A ∩ half i C = A :=
    inter_eq_self_of_subset_left fun x hx => (hc x hx i).2
  have h := intermediate_value_Icc (show -C ≤ C by linarith) (continuous_cut hA i).continuousOn
  have hin : m ∈ Icc (volume.real (A ∩ half i (-C))) (volume.real (A ∩ half i C)) := by
    rw [h₁, h₂, measureReal_empty]
    exact ⟨hm,hm'⟩
  obtain ⟨t, _, ht⟩ := h hin
  exact ⟨t, ht⟩

theorem synchronized (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (i : ι) (t : ℝ) :
    ∃ r, min (volume.real A) (volume.real B) =
      min (volume.real (A ∩ half i t)) (volume.real (B ∩ half i r)) +
      min (volume.real (A \ half i t)) (volume.real (B \ half i r)) := by
  obtain ⟨r, he⟩ := exact_cut hB i
    (le_min (measureReal_nonneg (s := A ∩ half i t) (μ := volume)) measureReal_nonneg)
    (min_le_right _ _)
  have ha := measureReal_inter_add_sdiff (s := A) (μ := volume)
    (measurable_half i t) hA.measure_lt_top.ne
  have hb := measureReal_inter_add_sdiff (s := B) (μ := volume)
    (measurable_half i r) hB.measure_lt_top.ne
  refine ⟨r, ?_⟩
  rcases le_total (volume.real (A ∩ half i t)) (volume.real B) with h|h
  · rw [min_eq_left h] at he
    rw [he, min_self, ← ha, ← hb, he, min_add_add_left]
  · rw [min_eq_right h] at he
    have hm : volume.real (B \ half i r) = 0 := by linarith
    rw [he, hm, min_eq_right h, min_eq_right measureReal_nonneg, add_zero]
    rw [min_eq_right (h.trans (measureReal_mono inter_subset_left hA.measure_lt_top.ne))]

theorem cut_step (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hα : 0 < α) (hβ : 0 < β)
    (i : ι) (t : ℝ)
    (hlo : ∀ r, Test α β (A ∩ half i t) (B ∩ half i r))
    (hhi : ∀ r, Test α β (A \ half i t) (B \ half i r)) :
    Test α β A B := by
  obtain ⟨r, h⟩ := synchronized hA hB i t
  intro W hW hw
  rw [h, ← measureReal_inter_add_sdiff (measurable_half i (α * t + β * r)) hW]
  apply add_le_add
  · apply hlo r _ (measure_ne_top_of_subset inter_subset_left hW)
    intro x hx y hy
    exact ⟨hw x hx.1 y hy.1, add_le_add (mul_le_mul_of_nonneg_left hx.2 hα.le)
      (mul_le_mul_of_nonneg_left hy.2 hβ.le)⟩
  · apply hhi r _ (measure_ne_top_of_subset sdiff_subset hW)
    intro x hx y hy
    refine ⟨hw x hx.1 y hy.1, ?_⟩
    have hx' : t < x i := lt_of_not_ge hx.2
    have hy' : r < y i := lt_of_not_ge hy.2
    exact not_le_of_gt (add_lt_add (mul_lt_mul_of_pos_left hx' hα)
      (mul_lt_mul_of_pos_left hy' hβ))

end Boxes
end ConvexVol
end

end PartCuts

section PartGrid

/-!
An induction on the number of coordinate cuts defining the first set.
The second family need only be closed under taking either side of a cut.
-/
open MeasureTheory Set
noncomputable section
namespace ConvexVol
namespace Boxes

variable {ι : Type*} {A B P : Set (ι → ℝ)}

def IsRect (P : Set (ι → ℝ)) : Prop := ∃ a b, P = rect a b

def agree (J : Finset (ι × ℝ)) (x y : ι → ℝ) : Prop :=
  ∀ e ∈ J, x e.1 ≤ e.2 ↔ y e.1 ≤ e.2

def Grid (A : Set (ι → ℝ)) : Prop :=
  Bornology.IsBounded A ∧ ∃ J : Finset (ι × ℝ), ∀ x y, agree J x y → (x ∈ A ↔ y ∈ A)

theorem rect_lower (hP : IsRect P) (i : ι) (t : ℝ) : IsRect (P ∩ half i t) := by
  classical
  obtain ⟨a,b,rfl⟩ := hP
  refine ⟨a, fun j => if j = i then min (b j) t else b j, ?_⟩
  ext x
  rw [mem_inter_iff, mem_rect, mem_rect]
  constructor
  · rintro ⟨hx, h⟩ j
    refine ⟨(hx j).1,?_⟩
    split
    · subst j
      exact le_min (hx i).2 h
    · exact (hx j).2
  · intro h
    refine ⟨fun j => ⟨(h j).1, ?_⟩, ?_⟩
    · have hh := (h j).2
      split at hh
      · exact hh.trans (min_le_left _ _)
      · exact hh
    · have hh := (h i).2
      rw [ite_eq_left rfl] at hh
      exact hh.trans (min_le_right _ _)

theorem rect_upper (hP : IsRect P) (i : ι) (t : ℝ) : IsRect (P \ half i t) := by
  classical
  obtain ⟨a,b,rfl⟩ := hP
  refine ⟨fun j => if j = i then max (a j) t else a j,b,?_⟩
  ext x
  rw [Set.mem_sdiff, mem_rect, mem_rect]
  constructor
  · rintro ⟨hx, h⟩ j
    refine ⟨?_,(hx j).2⟩
    split
    · subst j
      exact max_lt (hx i).1 (lt_of_not_ge h)
    · exact (hx j).1
  · intro h
    refine ⟨fun j => ⟨?_,(h j).2⟩, ?_⟩
    · have hh := (h j).1
      split at hh
      · exact (max_lt_iff.mp hh).1
      · exact hh
    · have hh := (h i).1
      rw [ite_eq_left rfl] at hh
      exact not_le_of_gt (max_lt_iff.mp hh).2

theorem Grid.lower (h : Grid A) (i : ι) (t : ℝ) : Grid (A ∩ half i t) := by
  classical
  obtain ⟨hb, J, hJ⟩ := h
  refine ⟨hb.subset inter_subset_left, insert (i,t) J, ?_⟩
  intro x y hxy
  exact and_congr (hJ x y (fun e he => hxy e (Finset.mem_insert_of_mem he)))
    (hxy (i,t) (Finset.mem_insert_self _ _))

theorem Grid.upper (h : Grid A) (i : ι) (t : ℝ) : Grid (A \ half i t) := by
  classical
  obtain ⟨hb, J, hJ⟩ := h
  refine ⟨hb.subset sdiff_subset, insert (i,t) J, ?_⟩
  intro x y hxy
  exact and_congr (hJ x y (fun e he => hxy e (Finset.mem_insert_of_mem he)))
    (not_congr (hxy (i,t) (Finset.mem_insert_self _ _)))

theorem Grid.union (h : Grid A) (k : Grid B) : Grid (A ∪ B) := by
  classical
  obtain ⟨hb, J, hJ⟩ := h
  obtain ⟨hb', I, hI⟩ := k
  refine ⟨hb.union hb', J ∪ I, ?_⟩
  intro x y hxy
  exact or_congr (hJ x y (fun e he => hxy e (Finset.mem_union.mpr (Or.inl he))))
    (hI x y (fun e he => hxy e (Finset.mem_union.mpr (Or.inr he))))

theorem grid_empty : Grid (∅ : Set (ι → ℝ)) :=
  ⟨Bornology.isBounded_empty, ∅, fun _ _ _ => Iff.rfl⟩

variable [Fintype ι]

theorem IsRect.bounded (h : IsRect P) : Bornology.IsBounded P := by
  obtain ⟨a,b,rfl⟩ := h
  exact bounded_rect

theorem grid_rect (a b : ι → ℝ) : Grid (rect a b) := by
  classical
  let J := (Finset.univ.image (fun i => (i,a i))) ∪ (Finset.univ.image (fun i => (i,b i)))
  refine ⟨bounded_rect, J, ?_⟩
  intro x y h
  rw [mem_rect, mem_rect]
  apply forall_congr'
  intro i
  have ha : x i ≤ a i ↔ y i ≤ a i :=
    h _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have hb : x i ≤ b i ↔ y i ≤ b i :=
    h _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  exact and_congr (by simpa only [not_le] using not_congr ha) hb

section Reduction
variable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (C : Set (ι → ℝ) → Prop) (hC : ∀ Q, C Q → Bornology.IsBounded Q)
    (lo : ∀ Q, C Q → ∀ i t, C (Q ∩ half i t))
    (hi : ∀ Q, C Q → ∀ i t, C (Q \ half i t))
    (base : ∀ P, IsRect P → ∀ Q, C Q → Test α β P Q)
include hα hβ hC lo hi base

private theorem grid_reduce_aux (J : Finset (ι × ℝ)) :
    ∀ P, IsRect P → ∀ A ⊆ P,
    (∀ x ∈ P, ∀ y ∈ P, agree J x y → (x ∈ A ↔ y ∈ A)) →
    ∀ Q, C Q → Test α β A Q := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro P hP A hA hdet Q hQ
    by_cases hne : A.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hPA : P ⊆ A := fun y hy =>
        (hdet x (hA hx) y hy (fun e he => (Finset.notMem_empty e he).elim)).mp hx
      rw [Subset.antisymm hA hPA]
      exact base P hP Q hQ
    · intro W _ _
      rw [not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
      exact (min_le_left _ _).trans measureReal_nonneg
  | @insert e J _ ih =>
    intro P hP A hA hdet Q hQ
    obtain ⟨i,t⟩ := e
    apply cut_step (hP.bounded.subset hA) (hC Q hQ) hα hβ i t
    · intro r
      refine ih _ (rect_lower hP i t) _ (inter_subset_inter_left _ hA) ?_ _ (lo Q hQ i r)
      intro x hx y hy hxy
      have hh : agree (insert (i,t) J) x y := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h|h
        · subst k
          exact iff_of_true hx.2 hy.2
        · exact hxy k h
      exact and_congr (hdet x hx.1 y hy.1 hh) (iff_of_true hx.2 hy.2)
    · intro r
      refine ih _ (rect_upper hP i t) _ (sdiff_subset_sdiff_left hA) ?_ _ (hi Q hQ i r)
      intro x hx y hy hxy
      have hh : agree (insert (i,t) J) x y := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h|h
        · subst k
          exact iff_of_false hx.2 hy.2
        · exact hxy k h
      exact and_congr (hdet x hx.1 y hy.1 hh) (iff_of_true hx.2 hy.2)

theorem grid_reduce (h : Grid A) (hB : C B) : Test α β A B := by
  obtain ⟨hb,J,hJ⟩ := h
  obtain ⟨M,_,hM⟩ := bounded_coords hb
  refine grid_reduce_aux hα hβ C hC lo hi base J _
    ⟨(fun _ => -M), (fun _ => M),rfl⟩ A (fun x hx => mem_rect.mpr (hM x hx))
    (fun x _ y _ => hJ x y) B hB

end Reduction

theorem grids {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    (hA : Grid A) (hB : Grid B) : Test α β A B := by
  refine grid_reduce hα hβ Grid (fun _ h => h.1) (fun _ h => h.lower)
    (fun _ h => h.upper) ?_ hA hB
  intro P hP Q hQ
  apply Test.swap
  refine grid_reduce hβ hα IsRect (fun _ h => h.bounded) (fun _ => rect_lower)
    (fun _ => rect_upper) ?_ hQ hP
  rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
  exact rectangles hβ hα ((add_comm β α).trans hsum) a b c d

end Boxes
end ConvexVol
end

end PartGrid

section PartMinBM

/-! From an arbitrary finite union of boxes to compact sets,
first for product volume and then for arbitrary additive Haar measure. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ConvexVol
namespace Boxes

variable {ι : Type*}

theorem grid_union {I : Type*} (s : Finset I) (F : I → Set (ι → ℝ))
    (h : ∀ i ∈ s, Grid (F i)) : Grid (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (grid_empty (ι := ι))
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self _ _)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

section Coordinates
variable [Fintype ι] {A B O : Set (ι → ℝ)} {α β : ℝ}

theorem grid_approximation (hA : IsCompact A) (hO : IsOpen O) (hsub : A ⊆ O) :
    ∃ P, Grid P ∧ A ⊆ P ∧ P ⊆ O := by
  classical
  have hr : ∀ x : A, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : ι → ℝ) r ⊆ O :=
    fun x => Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds (hsub x.property))
  choose r hr₁ hr₂ using hr
  let G := fun x : A => Metric.ball (x : ι → ℝ) (r x)
  let F := fun x : A => rect (fun i => x.val i - r x) (fun i => x.val i + r x)
  have hc : A ⊆ ⋃ x : A, G x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr₁ _)⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover G (fun _ => Metric.isOpen_ball) hc
  refine ⟨_,grid_union s F (fun i _ => grid_rect _ _),hs.trans ?_,?_⟩
  · apply iUnion₂_mono
    intro x _ y hy
    apply mem_rect.mpr
    intro i
    have h := (dist_pi_lt_iff (hr₁ x)).mp (Metric.mem_ball.mp hy) i
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> linarith
  · apply iUnion₂_subset
    intro x _ y hy
    apply hr₂
    apply (dist_pi_le_iff (hr₁ x).le).mpr
    intro i
    have h := mem_rect.mp hy i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem add_compact {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K L : Set Y} (hK : IsCompact K) (hL : IsCompact L) (α β : ℝ) :
    IsCompact (image2 (fun x y => α • x + β • y) K L) := by
  rw [← image_prod]
  exact (hK.prod hL).image ((continuous_const.smul continuous_fst).add
    (continuous_const.smul continuous_snd))

theorem compact_min_pi (hA : IsCompact A) (hB : IsCompact B)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    min (volume.real A) (volume.real B) ≤
      volume.real (image2 (fun x y => α • x + β • y) A B) := by
  by_contra! hlt
  have hc := add_compact hA hB α β
  have hu := (ENNReal.lt_ofReal_iff_toReal_lt (a := volume _) hc.measure_lt_top.ne).mpr hlt
  obtain ⟨W,hsub,hW,hvol⟩ := exists_isOpen_lt_of_lt _ _ hu
  let f := fun p : (ι → ℝ) × (ι → ℝ) => α • p.1 + β • p.2
  have hf : Continuous f := by unfold f; fun_prop
  have hs : A ×ˢ B ⊆ f ⁻¹' W :=
    fun p hp => hsub (mem_image2.mpr ⟨p.1,hp.1,p.2,hp.2,rfl⟩)
  obtain ⟨U,V,hoU,hoV,hU,hV,hUV⟩ := generalized_tube_lemma hA hB (hW.preimage hf) hs
  obtain ⟨P,hP,hAP,hPU⟩ := grid_approximation hA hoU hU
  obtain ⟨Q,hQ,hBQ,hQV⟩ := grid_approximation hB hoV hV
  have hmix := grids hα hβ hsum hP hQ W (ne_top_of_lt hvol)
    (fun x hx y hy => hUV (show (x,y) ∈ U ×ˢ V from ⟨hPU hx,hQV hy⟩))
  have hlow := min_le_min (measureReal_mono (μ := volume) hAP hP.1.measure_lt_top.ne)
    (measureReal_mono (μ := volume) hBQ hQ.1.measure_lt_top.ne)
  exact not_le_of_gt hvol (ENNReal.ofReal_le_of_le_toReal (hlow.trans hmix))
end Coordinates

section Haar
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {A B : Set X} {α β : ℝ}

theorem compact_min (hA : IsCompact A) (hB : IsCompact B)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    min (μ.real A) (μ.real B) ≤ μ.real (image2 (fun x y => α • x + β • y) A B) := by
  let I := Fin (Module.finrank ℝ X)
  let e : X ≃L[ℝ] (I → ℝ) := (Module.finBasis ℝ X).equivFunL
  let K := TopologicalSpace.PositiveCompacts.piIcc01 I
  let c := (μ.map e) (K : Set (I → ℝ))
  have hm : μ.map e = c • (volume : Measure (I → ℝ)) := by
    rw [← addHaarMeasure_eq_volume_pi I]
    exact Measure.addHaarMeasure_unique (μ.map e) K
  have he : ∀ Z : Set X, IsCompact Z → μ.real Z = c.toReal * volume.real (e '' Z) := by
    intro Z hZ
    rw [← measureReal_ennreal_smul_apply, ← hm, measureReal_def (μ := μ.map e),
      Measure.map_apply e.continuous.measurable (hZ.image e.continuous).measurableSet,
      preimage_image_eq Z e.injective]
    rfl
  have he' : e '' image2 (fun x y => α • x + β • y) A B =
      image2 (fun x y => α • x + β • y) (e '' A) (e '' B) := by
    ext z
    constructor
    · rintro ⟨w, ⟨x,hx,y,hy,rfl⟩, rfl⟩
      exact mem_image2.mpr ⟨e x,mem_image_of_mem _ hx,e y,mem_image_of_mem _ hy,
        by rw [map_add,map_smul,map_smul]⟩
    · rintro ⟨w, ⟨x,hx,rfl⟩, z, ⟨y,hy,rfl⟩, rfl⟩
      exact ⟨_,mem_image2.mpr ⟨x,hx,y,hy,rfl⟩, by rw [map_add,map_smul,map_smul]⟩
  rw [he A hA, he B hB, he _ (add_compact hA hB α β), he',
    ← mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (compact_min_pi (hA.image e.continuous) (hB.image e.continuous) hα hβ hsum)
      ENNReal.toReal_nonneg
end Haar
end Boxes
end ConvexVol
end

end PartMinBM

section PartBrunn

/-! Ordinary Brunn–Minkowski for compact sets, including sets of volume zero. -/
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace ConvexVol
namespace Brunn
open Boxes

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {A B W : Set X} {α β : ℝ}

local notation "d" => Module.finrank ℝ X

theorem rescale (K : Set X) {t : ℝ} (ht : 0 ≤ t) :
    μ.real ((fun x : X => t • x) '' K) = t ^ d * μ.real K := by
  change μ.real (t • K) = _
  rw [measureReal_def, μ.addHaar_smul_of_nonneg ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]
  rfl

theorem translate_sub (hW : μ W ≠ ∞) {t : ℝ} (ht : 0 ≤ t)
    (v : X) (hs : ∀ x ∈ A, t • x + v ∈ W) : t ^ d * μ.real A ≤ μ.real W := by
  have hsub : (fun x : X => t • x) '' A ⊆ (fun x => x + v) ⁻¹' W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hs x hx
  have hl := measureReal_mono (μ := μ) hsub (by rw [measure_preimage_add_right]; exact hW)
  rw [rescale μ A ht, measureReal_def (s := (fun x => x + v) ⁻¹' W), measure_preimage_add_right] at hl
  exact hl

private theorem normalized_volume {T : ℝ} (ht : 0 < T) (hn : d ≠ 0)
    {a : ℝ} (ha : 0 < a) (ha' : a = μ.real A ^ (d : ℝ)⁻¹) :
    μ.real ((fun x : X => (T / a) • x) '' A) = T ^ d := by
  have hp : a ^ d = μ.real A := by
    rw [ha', Real.rpow_inv_natCast_pow measureReal_nonneg hn]
  rw [rescale μ A (div_pos ht ha).le, div_pow, ← hp,
    div_mul_cancel₀ _ (pow_pos ha _).ne']

private theorem positive_case (hA : IsCompact A) (hB : IsCompact B)
    (hα : 0 < α) (hβ : 0 < β) (hn : d ≠ 0)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B) :
    (α * μ.real A ^ (d : ℝ)⁻¹ + β * μ.real B ^ (d : ℝ)⁻¹) ^ d ≤
      μ.real (image2 (fun x y => α • x + β • y) A B) := by
  let a := μ.real A ^ (d : ℝ)⁻¹
  let b := μ.real B ^ (d : ℝ)⁻¹
  have ha' : 0 < a := Real.rpow_pos_of_pos ha _
  have hb' : 0 < b := Real.rpow_pos_of_pos hb _
  let T := α * a + β * b
  have hT : 0 < T := add_pos (mul_pos hα ha') (mul_pos hβ hb')
  let r := α * a / T
  let s := β * b / T
  have hr : 0 < r := div_pos (mul_pos hα ha') hT
  have hs : 0 < s := div_pos (mul_pos hβ hb') hT
  have hsum : r + s = 1 := by
    unfold r s
    rw [← add_div]
    exact div_self hT.ne'
  let U := (fun x : X => (T / a) • x) '' A
  let V := (fun y : X => (T / b) • y) '' B
  have hu : IsCompact U := hA.image (continuous_const.smul continuous_id)
  have hv : IsCompact V := hB.image (continuous_const.smul continuous_id)
  have h := compact_min μ hu hv hr hs hsum
  have hva : μ.real U = T ^ d := normalized_volume μ hT hn ha' rfl
  have hvb : μ.real V = T ^ d := normalized_volume μ hT hn hb' rfl
  rw [hva, hvb, min_self] at h
  have hra : r * (T / a) = α := by unfold r; field_simp
  have hsb : s * (T / b) = β := by unfold s; field_simp
  refine h.trans (measureReal_mono ?_ (add_compact hA hB α β).measure_lt_top.ne)
  rintro _ ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, rfl⟩
  change r • ((T / a) • x) + s • ((T / b) • y) ∈ _
  rw [smul_smul, smul_smul, hra, hsb]
  exact mem_image2.mpr ⟨x,hx,y,hy,rfl⟩

/-- The classical compact-set inequality from parallel cuts and scaling. -/
theorem compact_bm (hn : d ≠ 0) (hα : 0 < α) (hβ : 0 < β)
    (hA : IsCompact A) (hB : IsCompact B) (hne : A.Nonempty) (hne' : B.Nonempty) :
    α * μ.real A ^ (d : ℝ)⁻¹ + β * μ.real B ^ (d : ℝ)⁻¹ ≤
      μ.real (image2 (fun x y => α • x + β • y) A B) ^ (d : ℝ)⁻¹ := by
  have hroot : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hroot' : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  have hW := (add_compact hA hB α β).measure_lt_top (μ := μ)
  have hpow : (α * μ.real A ^ (d : ℝ)⁻¹ + β * μ.real B ^ (d : ℝ)⁻¹) ^ d ≤
      μ.real (image2 (fun x y => α • x + β • y) A B) := by
    rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with ha|ha
    · obtain ⟨x,hx⟩ := hne
      rw [← ha, Real.zero_rpow hroot', mul_zero, zero_add, mul_pow,
        Real.rpow_inv_natCast_pow measureReal_nonneg hn]
      exact translate_sub μ hW.ne hβ.le (α • x)
        (fun y hy => by rw [add_comm]; exact mem_image2.mpr ⟨x,hx,y,hy,rfl⟩)
    rcases (measureReal_nonneg (μ := μ) (s := B)).eq_or_lt with hb|hb
    · obtain ⟨y,hy⟩ := hne'
      rw [← hb, Real.zero_rpow hroot', mul_zero, add_zero, mul_pow,
        Real.rpow_inv_natCast_pow measureReal_nonneg hn]
      exact translate_sub μ hW.ne hα.le (β • y)
        (fun x hx => mem_image2.mpr ⟨x,hx,y,hy,rfl⟩)
    exact positive_case μ hA hB hα hβ hn ha hb
  have hnn := add_nonneg (mul_nonneg hα.le (Real.rpow_nonneg (measureReal_nonneg
    (μ := μ) (s := A)) (d : ℝ)⁻¹)) (mul_nonneg hβ.le (Real.rpow_nonneg
      (measureReal_nonneg (μ := μ) (s := B)) (d : ℝ)⁻¹))
  have h := Real.rpow_le_rpow (pow_nonneg hnn _) hpow hroot
  rw [Real.pow_rpow_inv_natCast hnn hn] at h
  exact h

end Brunn
end ConvexVol
end

end PartBrunn
