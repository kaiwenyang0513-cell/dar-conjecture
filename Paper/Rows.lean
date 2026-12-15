module

public import Paper.ZeroSum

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

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## The Euclidean measure on the space of rows is product volume -/

theorem curry_real (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun _ : ι => fun _ : κ => ℝ))
      volume volume := by
  let e := MeasurableEquiv.piCurry (fun _ : ι => fun _ : κ => ℝ)
  suffices h : MeasurePreserving e.symm volume volume from h.symm
  refine ⟨e.symm.measurable,Eq.symm ?_⟩
  apply Measure.pi_eq
  intro s _
  have he : e.symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies]
    exact ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩
  rw [MeasurableEquiv.map_apply,he,volume_pi_pi,Fintype.prod_sigma]
  simp only [volume_pi_pi]

theorem volume_rows (X ι : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] :
    MeasurePreserving (@ofLp 2 (ι → X)) volume volume := by
  let b := stdOrthonormalBasis ℝ X
  let κ := Fin (Module.finrank ℝ X)
  let E := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : ι => b.repr)
  let C := LinearIsometryEquiv.piLpCurry ℝ 2 (fun _ : ι => fun _ : κ => ℝ)
  have h₁ := (curry_real ι κ).comp ((PiLp.volume_preserving_ofLp _).comp
    (C.symm.measurePreserving.comp E.measurePreserving))
  let f := fun _ : ι => (fun y : κ → ℝ => b.repr.symm (toLp 2 y))
  have h₂ := measurePreserving_pi (f:=f) (fun _ => volume) (fun _ => volume)
    (fun _ => b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _))
  have he : (fun x i => f i (x i)) ∘ (MeasurableEquiv.piCurry
      (fun _ : ι => fun _ : κ => ℝ) ∘ (ofLp ∘ (C.symm ∘ E))) = @ofLp 2 (ι → X) := by
    funext x i
    change b.repr.symm (b.repr (x i)) = _
    exact b.repr.symm_apply_apply _
  rw [← he]
  exact h₂.comp h₁

theorem integrate_rows (f : (ZMod N → X) → ℝ) :
    (∫ x : Slots X N, f (ofLp x)) = ∫ y, f y :=
  (volume_rows X (ZMod N)).integral_comp
    (MeasurableEquiv.toLp 2 (ZMod N → X)).symm.measurableEmbedding f

theorem independent (f : ZMod N → X → ℝ) :
    (∫ x : Slots X N, ∏ i, f i (x i)) = ∏ i, ∫ x, f i x := by
  rw [integrate_rows (N:=N) (fun x => ∏ i, f i (x i))]
  exact integral_fintype_prod_volume_eq_prod f

end SectionSpace

end Paper
end
