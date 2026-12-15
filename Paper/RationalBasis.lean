module

public import Paper.RootConcavity

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Sections

open Module
namespace Samples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U S : Set E} {x y : E} {n : ℕ}

/-! ## Countably many bases with rational coordinates -/

def grid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Set E :=
  range ((finBasis ℝ E).equivFun.symm ∘
    Pi.map (fun _ : Fin (finrank ℝ E) => (Rat.cast : ℚ → ℝ)))

theorem countable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (grid E).Countable := countable_range _

theorem dense (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Dense (grid E) :=
  ((finBasis ℝ E).equivFun.symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast)
    (finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv.continuous)

theorem combination (hx : x ∈ grid E) (hy : y ∈ grid E) (t : ℚ) :
    (1-(t:ℝ)) • x + (t:ℝ) • y ∈ grid E := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  refine ⟨fun i => (1-t)*p i + t*q i,?_⟩
  simp only [Function.comp_apply,← map_smul,← map_add]
  congr 1
  ext i
  simp [Pi.map]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem dense_relative (h : Dense U) (hs : IsOpen S) : S ⊆ closure (U ∩ S) := by
  intro z hz
  apply mem_closure_iff.mpr
  intro T ht hzt
  obtain ⟨w,hw,hw'⟩ := h.exists_mem_open (ht.inter hs) ⟨z,hzt,hz⟩
  exact ⟨w,hw'.1,hw,hw'.2⟩

def Pool (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) := {b : Basis (Fin n) ℝ E // ∀ i, b i ∈ grid E}

instance : Countable (Pool E n) := by
  let : Countable (grid E) := (countable E).to_subtype
  let f : Pool E n → Fin n → grid E := fun b i => ⟨b.val i,b.property i⟩
  have hi : Function.Injective f := by
    intro b c h
    exact Subtype.ext (DFunLike.ext _ _ fun i => congrArg Subtype.val (congrFun h i))
  exact hi.countable

theorem basis (hn : finrank ℝ E = n) (hs : IsOpen S) (hS : S.Nonempty) :
    ∃ b : Pool E n, ∀ i, b.val i ∈ S := by
  let U := grid E ∩ S
  let V := Submodule.span ℝ U
  have hv : S ⊆ (V : Set E) := (dense_relative (dense E) hs).trans
    (closure_minimal Submodule.subset_span V.closed_of_finiteDimensional)
  have ht : V = ⊤ := V.eq_top_of_nonempty_interior'
    (hS.mono (interior_maximal hv hs))
  obtain ⟨s,h,h₁,h₂⟩ := exists_linearIndependent ℝ U
  let : Finite s := h₂.finite
  let : Fintype s := Fintype.ofFinite _
  let b := Basis.mk h₂ (show ⊤ ≤ Submodule.span ℝ (range (fun x : s => (x:E))) from by
    rw [Subtype.range_coe,h₁]; exact ht.ge)
  let e : s ≃ Fin n := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans hn)
  have he : ∀ i, b.reindex e i ∈ U := by
    intro i
    rw [Basis.reindex_apply]
    simpa only [b,Basis.mk_apply] using h (e.symm i).property
  exact ⟨⟨b.reindex e,fun i => (he i).1⟩,fun i => (he i).2⟩

end Samples

end Sections
end Paper
end
