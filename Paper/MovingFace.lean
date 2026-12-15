module

public import Paper.TimeScaling

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace FaceGrowth
open Real Scalar Compound SectionData Cells
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G J : Set E} {x y z : E} {a b α β γ δ s t : ℝ} {p : ℕ}
    {I : Type*} [LinearOrder I] [Fintype I]
    {S : Set (ℝ × ℝ × E)} {ρ : (ℝ × ℝ × E) → ℝ} {A : (ℝ × ℝ × E) → Matrix I I ℝ}
    {ω : Idx I p → ℝ}

/-! ## Marked portions of the moving face in affine coordinates -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : (ℝ × ℝ × E) →L[ℝ] X} {L : Set X}

/-- The affine lift of a point with parameters (a,b) is T (a,b,x).
In the chart, T is linear in all three variables together. -/
def mark (T : (ℝ × ℝ × E) →L[ℝ] X) (L : Set X) (F : Set E) (γ : ℝ) :=
  F ∩ {x | γ • T (point 1 0 x) ∈ interior L}

def moving (T : (ℝ × ℝ × E) →L[ℝ] X) (L : Set X) (F G : Set E) (γ t : ℝ) :=
  ((γ*(1-t)) • F+t • G) ∩ {z | T (point (γ*(1-t)) t z) ∈ interior L}

theorem mark_open (ho : IsOpen F) : IsOpen (mark T L F γ) := by
  exact ho.inter (isOpen_interior.preimage
    (show Continuous (fun x => γ • T (point 1 0 x)) by unfold point; fun_prop))

theorem mark_convex (hF : Convex ℝ F) (hL : Convex ℝ L) : Convex ℝ (mark T L F γ) := by
  apply hF.inter
  intro x hx y hy a b ha hb hab
  have h := hL.interior (show γ • T (point 1 0 x) ∈ interior L from hx)
    (show γ • T (point 1 0 y) ∈ interior L from hy) ha hb hab
  change γ • T (point 1 0 (a • x + b • y)) ∈ interior L
  rw [← combo a b _ _ hab,map_add,map_smul,map_smul,smul_add,smul_comm γ a,smul_comm γ b]
  exact h

theorem moving_open (ho : IsOpen F) (hγ : 0 < γ) (ht : t < 1) :
    IsOpen (moving T L F G γ t) :=
  (ho.smul₀ (mul_pos hγ (sub_pos.mpr ht)).ne').add_right.inter
    (isOpen_interior.preimage
      (show Continuous (fun z => T (point (γ*(1-t)) t z)) by unfold point; fun_prop))

theorem moving_zero (T : (ℝ × ℝ × E) →L[ℝ] X) (L : Set X) (F : Set E)
    (hg : G.Nonempty) (γ : ℝ) : moving T L F G γ 0 = γ • mark T L F γ := by
  unfold moving
  rw [sub_zero,mul_one,zero_smul_set hg,add_zero]
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,ht⟩
    exact ⟨x,⟨hx,by simpa only [mem_ofPred_eq,first_scaled,map_smul] using ht⟩,rfl⟩
  · rintro ⟨x,⟨hx,ht⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by simpa only [mem_ofPred_eq,first_scaled,map_smul] using ht⟩

theorem inside (ht : t ∈ Ioo (0:ℝ) 1) (hl : Convex ℝ L)
    (hG : ∀ z ∈ G, T (point 0 1 z) ∈ L) :
    (γ*(1-t)) • mark T L F γ + t • G ⊆ moving T L F G γ t := by
  rintro _ ⟨_,⟨x,⟨hx,hi⟩,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨Set.add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hz),?_⟩
  change T (point (γ*(1-t)) t ((γ*(1-t)) • x + t • z)) ∈ interior L
  rw [← point_mix,map_add,map_smul,map_smul,mul_comm γ,← smul_smul]
  exact hl.openSegment_interior_self_subset_interior
    (show γ • T (point 1 0 x) ∈ interior L from hi) (hG z hz)
    ⟨1-t,t,sub_pos.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩

theorem on_face [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Faces S F G) (h : Data S ρ A) (hγ : 0 < γ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (1:ℝ) 2)
    (hl : p < Fintype.card I + Module.finrank ℝ E) (ω : Idx I p → ℝ)
    (hL : Convex ℝ L) (hG : ∀ z ∈ G, T (point 0 1 z) ∈ L)
    (hm : (mark T L F γ).Nonempty → Margin μ (mark T L F γ) F G (alongFace ρ 1 0)
      (alongFace ρ 0 1) (alongFace ρ 1 1) s δ (Fintype.card I)) :
    Growth.gain (Fintype.card I + Module.finrank ℝ E - p) δ γ t *
      mass μ (moving T L F G γ 0) (weighted ρ A ω) (γ*(1-0)) 0 ≤
      mass μ (moving T L F G γ t) (weighted ρ A ω) (γ*(1-t)) t := by
  rw [moving_zero _ _ _ e.nonempty_right,sub_zero,mul_one]
  exact growth_time e h hγ ht hs hl ω (mark_open e.open_left)
    (mark_convex e.convex_left hL) inter_subset_left hm (inside ht hL hG) inter_subset_left
    (moving_open e.open_left hγ ht.2).measurableSet

end FaceGrowth
end Paper
end
