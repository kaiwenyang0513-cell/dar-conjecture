module

public import Paper.MixedCover
public import Paper.MixedScale

@[expose] public section

section PartPolynomials

/-!
Volume functions on the open unit interval lie in a common
finite-dimensional space, independent of the number of vertices.
-/
open MeasureTheory Set Filter Topology
open scoped Pointwise
noncomputable section
namespace ConvexVol
namespace Volumes

abbrev Interval := Ioo (0:ℝ) 1

def basisFn (d : ℕ) (i : Fin (d+1)) (s : Interval) : ℝ :=
  (1 - s.val) ^ i.val * s.val ^ (d-i.val)

def space (d : ℕ) : Submodule ℝ (Interval → ℝ) :=
  Submodule.span ℝ (range (basisFn d))

theorem closed_space (d : ℕ) : IsClosed (space d : Set (Interval → ℝ)) := by
  have hf : FiniteDimensional ℝ (space d) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  exact (space d).closed_of_finiteDimensional

open Polynomial in
theorem degree_basis {m : ℕ} {f : Volumes.Interval → ℝ} (hf : f ∈ space m) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧
      ∀ s : Volumes.Interval, p.eval s.val = f s := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨(1 - Polynomial.X) ^ i.val * Polynomial.X ^ (m-i.val),?_,fun s => by simp [basisFn]⟩
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow,natDegree_X,mul_one]
    have h₁ : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (le_refl (m-i.val))).trans (by omega)
  | zero => exact ⟨0,by simp,fun _ => by simp⟩
  | add f g _ _ h1 h2 =>
    obtain ⟨p,hp',hp⟩ := h1
    obtain ⟨q,hq',hq⟩ := h2
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp' hq'),fun s =>
      by rw [eval_add,hp,hq]; rfl⟩
  | smul a f _ h =>
    obtain ⟨p,hp',hp⟩ := h
    exact ⟨Polynomial.C a * p,natDegree_mul_le.trans (by simpa using hp'),
      fun s => by rw [eval_mul,eval_C,hp]; rfl⟩

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {A B D H : Set X} {p : Set X × Set X}
local notation "d" => Module.finrank ℝ X

def curve (μ : Measure X) (A B : Set X) (t : Interval) : ℝ :=
  μ.real (mix (1-t.val) t.val A B)

theorem Tile.polynomial (h : Tile D H p) (hd : Convex ℝ D) (hh : Convex ℝ H) :
    curve μ p.1 p.2 ∈ space d := by
  rcases p.1.eq_empty_or_nonempty with hn|hn
  · have he : curve μ p.1 p.2 = 0 := by ext; simp [curve,hn,mix]
    rw [he]
    exact (space d).zero_mem
  rcases p.2.eq_empty_or_nonempty with hn'|hn'
  · have he : curve μ p.1 p.2 = 0 := by ext; simp [curve,hn',mix]
    rw [he]
    exact (space d).zero_mem
  let i : Fin (d+1) := ⟨_,Nat.lt_succ_of_le (vectorSpan ℝ p.1).finrank_le⟩
  have hd' := h.disjoint hd hh hn hn'
  by_cases hc : Codisjoint (vectorSpan ℝ p.1) (vectorSpan ℝ p.2)
  case neg =>
    have he : curve μ p.1 p.2 = 0 := by
      ext s
      exact zero_volume μ hc _ _
    rw [he]
    exact (space d).zero_mem
  have hedim : d-i.val = Module.finrank ℝ (vectorSpan ℝ p.2) := by
    have hsum := Submodule.finrank_add_eq_of_isCompl (show
      IsCompl (vectorSpan ℝ p.1) (vectorSpan ℝ p.2) from ⟨hd',hc⟩)
    change d - Module.finrank ℝ (vectorSpan ℝ p.1) = _
    omega
  have hmem : basisFn d i ∈ space d := Submodule.subset_span (mem_range_self _)
  have he : curve μ p.1 p.2 = μ.real (p.1+p.2) • basisFn d i := by
    ext s
    rw [curve,scale_volume μ (h.disjoint hd hh hn hn') (sub_nonneg.mpr s.property.2.le)
      s.property.1.le,mul_comm,Pi.smul_apply,smul_eq_mul,basisFn,hedim]
  rw [he]
  exact (space d).smul_mem _ hmem

def pieces {ι : Type*} (μ : Measure X) (F : Finset ι) (G : ι → Set X × Set X) (s : Interval) :=
  μ.real (⋃ i ∈ F, mix (1 - s.val) s.val (G i).1 (G i).2)

theorem finite_pieces {ι : Type*} (F : Finset ι) (hd : Convex ℝ D) (hh : Convex ℝ H)
    (G : ι → Set X × Set X) (ht : ∀ i ∈ F, Tile D H (G i)) : pieces μ F G ∈ space d := by
  classical
  induction F using Finset.induction_on generalizing G with
  | empty =>
    have he : pieces μ ∅ G = 0 := by ext; simp [pieces]
    rw [he]
    exact (space d).zero_mem
  | @insert i F hi ih =>
    have h := ht i (Finset.mem_insert_self _ _)
    have h' : ∀ j ∈ F, Tile D H (G j) := fun _ hj => ht _ (Finset.mem_insert_of_mem hj)
    let U := fun j => G i ⊓ G j
    have hu : ∀ j ∈ F, Tile D H (U j) := fun _ hj => h.inf (h' _ hj)
    have he : pieces μ (insert i F) G =
        curve μ (G i).1 (G i).2 + pieces μ F G - pieces μ F U := by
      ext s
      let a := 1 - s.val
      let b := s.val
      have ha : 0 < a := sub_pos.mpr s.property.2
      have hb : 0 < b := s.property.1
      let W := fun j => mix a b (G j).1 (G j).2
      have h1 : IsCompact (W i) := compact_mix _ _ h.compact₁ h.compact₂
      have h2 : IsCompact (⋃ j ∈ F, W j) :=
        (Finset.finite_toSet F).isCompact_biUnion
          (fun j hj => compact_mix _ _ (h' j hj).compact₁ (h' j hj).compact₂)
      have heq : W i ∩ (⋃ j ∈ F, W j) = ⋃ j ∈ F, mix a b (U j).1 (U j).2 := by
        rw [inter_iUnion₂]
        refine iUnion₂_congr (fun j hj => ?_)
        exact h.inter (h' j hj) hd hh ha hb
      change μ.real (⋃ j ∈ insert i F, W j) =
        μ.real (W i) + μ.real (⋃ j ∈ F, W j) - μ.real (⋃ j ∈ F, mix a b (U j).1 (U j).2)
      rw [Finset.set_biUnion_insert,← heq,eq_sub_iff_add_eq]
      exact measureReal_union_add_inter h2.measurableSet h1.measure_lt_top.ne h2.measure_lt_top.ne
    rw [he]
    exact (space d).sub_mem ((space d).add_mem (h.polynomial μ hd hh) (ih G h')) (ih U hu)

theorem polytopes (ha : A.Finite) (hb : B.Finite) :
    curve μ (convexHull ℝ A) (convexHull ℝ B) ∈ space d := by
  obtain ⟨F,hf,he⟩ := finite_cover ha hb
  have hh : curve μ (convexHull ℝ A) (convexHull ℝ B) = pieces μ F id := by
    ext s
    rw [curve,he _ _ (sub_pos.mpr s.property.2) s.property.1]
    rfl
  rw [hh]
  exact finite_pieces μ F (convex_convexHull _ _) (convex_convexHull _ _) id hf

end Volumes
end ConvexVol
end

end PartPolynomials
