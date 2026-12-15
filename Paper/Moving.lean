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

/-! ## Closed graphs for support faces with varying parameters -/

variable {Y : Type*} [TopologicalSpace Y]

omit [MeasurableSpace X] [BorelSpace X] in
theorem Face.moving (D : Y → Set X) (hd : ∀ y, Solid (D y))
    (hc : Continuous (fun p : Y × X => ht (D p.1) p.2)) :
    IsClosed {p : Y × X × X | p.2.2 ∈ face (D p.1) p.2.1} := by
  have hD : IsClosed {p : Y × X × X | p.2.2 ∈ D p.1} := by
    have he : {p : Y × X × X | p.2.2 ∈ D p.1} =
        ⋂ w, {p | ⟪w,p.2.2⟫ ≤ ht (D p.1) w} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
      exact (congrArg (p.2.2 ∈ ·) (represents_solid (hd p.1)).eq_window).to_iff
    rw [he]
    refine isClosed_iInter (fun w => isClosed_le (continuous_const.inner continuous_snd.snd) ?_)
    exact hc.comp (continuous_fst.prodMk (continuous_const (y:=w)))
  exact hD.inter (isClosed_eq (continuous_snd.fst.inner continuous_snd.snd)
    (hc.comp (continuous_fst.prodMk continuous_snd.fst)))

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Face.compact_event {P Q : Y → Set X} {S : Set Y} {B V : Set X}
    (hs : IsCompact S) (hb : IsCompact B) (hv : IsCompact V)
    (bound : ∀ z ∈ S, P z ⊆ B)
    (hp : IsClosed {p : Y × X × X | p.2.2 ∈ face (P p.1) p.2.1})
    (hq : IsClosed {p : Y × X × X | p.2.2 ∈ face (Q p.1) p.2.1}) :
    IsCompact {z ∈ S | ∃ u ∈ V, ∃ x ∈ face (P z) u, x ∈ face (Q z) u} := by
  have he : {z ∈ S | ∃ u ∈ V, ∃ x ∈ face (P z) u, x ∈ face (Q z) u} =
      Prod.fst '' ((S ×ˢ (V ×ˢ B)) ∩ ({p : Y × X × X | p.2.2 ∈ face (P p.1) p.2.1} ∩
        {p | p.2.2 ∈ face (Q p.1) p.2.1})) := by
    ext z
    constructor
    · rintro ⟨hz,u,hu,x,hx,hy⟩
      exact ⟨(z,u,x),⟨⟨hz,hu,bound z hz hx.1⟩,hx,hy⟩,rfl⟩
    rintro ⟨⟨z,u,x⟩,⟨⟨hz,hu,_⟩,hx,hy⟩,rfl⟩
    exact ⟨hz,u,hu,x,hx,hy⟩
  rw [he]
  exact ((hs.prod (hv.prod hb)).inter_right (hp.inter hq)).image continuous_fst

end Paper
end
