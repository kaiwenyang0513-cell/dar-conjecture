module

public import Paper.SlopeControl

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

open Metric SectionData
variable {f : E → ℝ} {K J : Set E} {M R Δ η : ℝ}

/-! ## Remove empty strict cells and number the remaining labels -/

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {m : ℕ}

structure Partition (μ : Measure E) (J : Set E) (f : E → ℝ) (η : ℝ) (m : ℕ) where
  L : Fin (m+1) → E →L[ℝ] ℝ
  a : Fin (m+1) → ℝ
  part : Fin (m+1) → Set E
  injective : Function.Injective L
  open_part : ∀ i, IsOpen (part i)
  convex_part : ∀ i, Convex ℝ (part i)
  nonempty : ∀ i, (part i).Nonempty
  sub : ∀ i, part i ⊆ J ∩ cell L a i
  cover : ∀ᵐ x ∂μ.restrict J, ∃ i, x ∈ part i
  near : ∀ i, ∀ x ∈ part i, ‖L i - fderiv ℝ f x‖ ≤ η

theorem partition [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ConvexOn ℝ S f) (ho : IsOpen S) (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hj : IsOpen J) (hv : Convex ℝ J) (hn : J.Nonempty)
    (hk : IsCompact (closure J)) (hs : closure J ⊆ S) (hη : 0 < η) :
    ∃ m : ℕ, Nonempty (Partition μ J f η m) := by
  classical
  obtain ⟨T,ht,hne,a,ha⟩ := tangent_net hc hk ho hs hf hη
  let := ht.fintype
  let := (hne hn.closure).to_subtype
  let L := fun i : T => i.val
  let P := fun i : T => J ∩ cell L a i
  let U := {i : T | (P i).Nonempty}
  have h₀ : ∀ᵐ x ∂μ.restrict J, ∃ i : U, x ∈ P i.val := by
    filter_upwards [ae_restrict_mem hj.measurableSet,cover_on μ
      (show Function.Injective L from Subtype.val_injective) a J] with x hx h
    obtain ⟨i,hi⟩ := h
    exact ⟨⟨i,x,hx,hi⟩,hx,hi⟩
  obtain ⟨_,_,i,hi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hj.measure_pos μ hn).ne' h₀
  let : Nonempty U := ⟨i⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=U)).ne'
  let e := (Fintype.equivFinOfCardEq hm).symm
  let q : Fin (m+1) ↪ T := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  refine ⟨m,⟨⟨L ∘ q,a ∘ q,P ∘ q,Subtype.val_injective.comp q.injective,
    fun j => hj.inter (isOpen_cell _ _ _),fun j => hv.inter (convex _ _ _),
    fun j => (e j).property,fun j _ h => ⟨h.1,restrict_cell q j h.2⟩,?_,?_⟩⟩⟩
  · filter_upwards [h₀] with x h
    obtain ⟨u,hu⟩ := h
    obtain ⟨j,rfl⟩ := e.surjective u
    exact ⟨j,hu⟩
  · intro j x h
    exact ha (q j) x ⟨subset_closure h.1,h.2⟩

namespace Partition

variable (P : Partition μ J f η m)

omit [BorelSpace E] in
theorem disjoint : Pairwise (Function.onFun Disjoint P.part) := by
  intro i j h
  exact (pairwise P.L P.a (mem_univ i) (mem_univ j) h).mono
    ((P.sub i).trans inter_subset_right) ((P.sub j).trans inter_subset_right)

omit [BorelSpace E] in
theorem union_ae (hj : MeasurableSet J) : (⋃ i, P.part i) =ᵐ[μ] J := by
  have hc := (ae_restrict_iff' hj).mp P.cover
  filter_upwards [hc] with x hx
  exact propext ⟨fun he => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact (P.sub i hi).1,fun h => mem_iUnion.mpr (hx h)⟩

theorem sum_integrals (hj : MeasurableSet J) {g : E → ℝ} (hg : IntegrableOn g J μ) :
    ∑ i, ∫ x in P.part i, g x ∂μ = ∫ x in J, g x ∂μ := by
  rw [← setIntegral_congr_set (f:=g) (P.union_ae hj)]
  exact (integral_iUnion_fintype (fun i => (P.open_part i).measurableSet)
    P.disjoint (fun i => hg.mono_set ((P.sub i).trans inter_subset_left))).symm

omit [BorelSpace E] in
theorem error (i : Fin (m+1)) (hx : x ∈ P.part i) {F : Set E}
    (hb : Bornology.IsBounded F) (hj : J ⊆ F) (hy : y ∈ F) (hη : 0 ≤ η) :
    P.L i (y-x) - fderiv ℝ f x (y-x) ≤ η * diam F := by
  rw [← _root_.sub_apply]
  have h := (P.L i - fderiv ℝ f x).le_opNorm (y-x)
  have ht := dist_le_diam_of_mem hb hy (hj (P.sub i hx).1)
  rw [dist_eq_norm] at ht
  exact (le_abs_self _).trans
    (h.trans (mul_le_mul (P.near i x hx) ht (norm_nonneg _) hη))

end Partition

end Cells
end Paper
end
