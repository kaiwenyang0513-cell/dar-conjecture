module

public import Paper.LevelVolumes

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

/-! ## Attainment of every intermediate volume level -/

omit [Nontrivial X] in
theorem size_pos (hd : Solid D) : 0 < size D := root_pos _ (hd.pos volume)

omit [Nontrivial X] in
theorem mono (hd : Solid D) (u : X) : Monotone (ordinate D u) := by
  intro s t h
  exact root_mono d measureReal_nonneg
    (measureReal_mono (fun _ hx => ⟨hx.1,le_trans hx.2 h⟩) (compact hd u t).measure_lt_top.ne)

omit [Nontrivial X] in
theorem ordinate_le (hd : Solid D) (u : X) (t : ℝ) : ordinate D u t ≤ size D :=
  root_mono d measureReal_nonneg
    (measureReal_mono inter_subset_left hd.compact.measure_lt_top.ne)

theorem zero_level (hd : Solid D) (hu : u ≠ 0) :
    ordinate D u (-ht D (-u)) = 0 := by
  have hh := complement hd hu (-ht D (-u))
  rw [neg_neg,full hd le_rfl] at hh
  have hn := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  rw [ordinate,show volume.real (below D u (-ht D (-u))) = 0 by linarith,
    root,Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]

theorem ordinate_pow (D : Set X) (u : X) (t : ℝ) :
    ordinate D u t ^ d = volume.real (below D u t) :=
  root_pow Module.finrank_pos.ne' measureReal_nonneg

theorem exists_level (hd : Solid D) (hu : u ≠ 0) (hr : r ∈ Ioo 0 (size D)) :
    ∃ s, ordinate D u s = r := by
  obtain ⟨x,hx⟩ := hd.ne
  have he : -ht D (-u) ≤ ht D u := (lower hd hx u).trans (hd.le u hx)
  have ht : ordinate D u (ht D u) = size D := by rw [ordinate,full hd le_rfl];rfl
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc he (continuous hd hu).continuousOn
    (show r ∈ Icc _ _ by rw [zero_level hd hu,ht]; exact ⟨hr.1.le,hr.2.le⟩)
  exact ⟨s,hs⟩

open scoped Classical in
def level (D : Set X) (u : X) (r : ℝ) :=
  if h : ∃ s, ordinate D u s = r then h.choose else 0

theorem level_eq (hd : Solid D) (hu : u ≠ 0) (hr : r ∈ Ioo 0 (size D)) :
    ordinate D u (level D u r) = r := by
  rw [level,dite_eq_left (exists_level hd hu hr)]
  exact (exists_level hd hu hr).choose_spec

theorem inhabited (hp : 0 < ordinate D u t) : (below D u t).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro he
  have hn := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  rw [ordinate,he,measureReal_empty,root,Real.zero_rpow
    (inv_ne_zero (Nat.cast_ne_zero.mpr hn))] at hp
  exact lt_irrefl _ hp

end Cuts

end Area

end Paper
end
