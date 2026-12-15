module

public import Paper.LevelOrder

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

/-! ## Matched parallel cuts for equality in Brunn–Minkowski -/

structure MidCase (K L D : Set X) : Prop where
  left : Solid K
  right : Solid L
  mid : Solid D
  volumes : volume.real K = volume.real L
  total : volume.real D = volume.real K
  included : ∀ x ∈ K, ∀ y ∈ L, (1/2:ℝ) • x + (1/2:ℝ) • y ∈ D

variable (h : MidCase K L D)
include h

omit [Nontrivial X] in
theorem MidCase.symm : MidCase L K D :=
  ⟨h.right,h.left,h.mid,h.volumes.symm,h.total.trans h.volumes,fun x hx y hy => by
    rw [add_comm]; exact h.included y hy x hx⟩

theorem MidCase.parts (hk : (below K u s).Nonempty) (hl : (below L u t).Nonempty) :
    (ordinate K u s + ordinate L u t)/2 ≤ ordinate D u ((s+t)/2) := by
  have hp : 0 < (1/2:ℝ) := by norm_num
  have he : image2 (fun x y : X => (1/2:ℝ) • x + (1/2:ℝ) • y)
      (below K u s) (below L u t) ⊆ below D u ((s+t)/2) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨h.included x hx.1 y hy.1,?_⟩
    change ⟪u,(1/2:ℝ) • x + (1/2:ℝ) • y⟫ ≤ (s+t)/2
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [show ⟪u,x⟫ ≤ s from hx.2,show ⟪u,y⟫ ≤ t from hy.2]
  have hh := Brunn.compact_bm volume (Module.finrank_pos (R:=ℝ) (M:=X)).ne' hp hp
    (compact h.left u s) (compact h.right u t) hk hl
  apply le_trans _ (hh.trans (root_mono d measureReal_nonneg
    (measureReal_mono he (compact h.mid u _).measure_lt_top.ne)))
  unfold ordinate root
  exact le_of_eq (by ring)

theorem MidCase.part_lower (hk : (below K u s).Nonempty) (hl : (below L u t).Nonempty)
    (he : volume.real (below K u s) = volume.real (below L u t)) :
    volume.real (below K u s) ≤ volume.real (below D u ((s+t)/2)) := by
  have hh := h.parts hk hl
  unfold ordinate at hh
  rw [← he,add_self_div_two] at hh
  exact le_of_not_gt fun hg =>
    (not_lt.mpr hh) (root_strict Module.finrank_pos.ne' measureReal_nonneg hg)

theorem MidCase.matched (hu : u ≠ 0) (hk : (below K u s).Nonempty)
    (hl : (below L u t).Nonempty) (he : volume.real (below K u s) = volume.real (below L u t))
    (hs : volume.real (below K u s) < volume.real K) :
    volume.real (below D u ((s+t)/2)) = volume.real (below K u s) := by
  have h₁ := complement h.left hu s
  have h₂ := complement h.right hu t
  have h₃ := complement h.mid hu ((s+t)/2)
  have h₄ : volume.real (below K (-u) (-s)) = volume.real (below L (-u) (-t)) := by
    linarith only [h₁,h₂,he,h.volumes]
  have hp : 0 < volume.real (below K (-u) (-s)) := by linarith only [hs,h₁]
  have hn {A : Set X} (h : 0 < volume.real A) : A.Nonempty :=
    nonempty_iff_ne_empty.mpr fun he => by simp [he] at h
  have hl' := h.part_lower (hn hp) (hn (hp.trans_eq h₄)) h₄
  rw [show (-s + -t)/2 = -((s+t)/2) by ring] at hl'
  exact (show _ ≤ _ by linarith only [hl',h₁,h₃,h.total]).antisymm (h.part_lower hk hl he)

omit h in
theorem level_inside (hd : Solid D) (hu : u ≠ 0) (hr : r ∈ Ioo 0 (size D)) :
    (below D u (level D u r)).Nonempty ∧
    volume.real (below D u (level D u r)) < volume.real D := by
  have hh := level_eq hd hu hr
  exact ⟨inhabited (hr.1.trans_eq hh.symm),lt_of_not_ge fun hn =>
    (not_le.mpr hr.2) ((root_mono d measureReal_nonneg hn).trans_eq hh)⟩

end Cuts

end Area

end Paper
end
