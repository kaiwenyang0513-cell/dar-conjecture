module

public import Paper.LevelRange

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

/-! ## Uniqueness and order of the cutting level -/

theorem increase (hd : Solid D) (hne : (below D u s).Nonempty)
    (hs : ordinate D u s < size D) (h : s < t) : ordinate D u s < ordinate D u t := by
  have hv : ∀ᶠ r : ℝ in 𝓝[>] 0, (1-r)*s + r*ht D u < t := by
    apply mem_nhdsWithin_of_mem_nhds
    have hc : Continuous (fun r : ℝ => (1-r)*s + r*ht D u) := by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using h)
  obtain ⟨r,hr,hp⟩ := (hv.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1))).exists
  have hh := Brunn.compact_bm volume (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
    (sub_pos.mpr hp.2) hp.1 (compact hd u s) hd.compact hne hd.ne
  have he : image2 (fun x y : X => (1-r) • x + r • y) (below D u s) D ⊆ below D u t := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨hd.convex hx.1 hy (sub_nonneg.mpr hp.2.le) hp.1.le (sub_add_cancel _ _),?_⟩
    change ⟪u,(1-r) • x + r • y⟫ ≤ t
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hp.2.le))
      (mul_le_mul_of_nonneg_left (hd.le _ hy) hp.1.le)).trans hr.le
  apply lt_of_lt_of_le _ (hh.trans (root_mono d measureReal_nonneg
    (measureReal_mono he (compact hd u t).measure_lt_top.ne)))
  change ordinate D u s < (1-r)*ordinate D u s + r*size D
  linarith only [mul_pos hp.1 (sub_pos.mpr hs)]

theorem level_le (hd : Solid D) (hu : u ≠ 0) (hr : r ∈ Ioo 0 (size D)) :
    level D u r ≤ t ↔ r ≤ ordinate D u t := by
  have eq := level_eq hd hu hr
  constructor
  · exact fun h => eq.symm.trans_le (mono hd u h)
  intro h
  by_contra! ht
  have he := level_eq hd hu hr
  have hh : ordinate D u t ≤ r := (mono hd u ht.le).trans_eq he
  exact (not_lt.mpr h) ((increase hd (inhabited (hr.1.trans_le h))
    (hh.trans_lt hr.2) ht).trans_eq he)

theorem above_level (hd : Solid D) (hu : u ≠ 0) (hr : r ∈ Ioo 0 (size D))
    (ht : level D u r < t) : r < ordinate D u t := by
  have he := level_eq hd hu hr
  exact he.symm.trans_lt (increase hd (inhabited (hr.1.trans_eq he.symm)) (he.trans_lt hr.2) ht)

theorem level_mono (hd : Solid D) (hu : u ≠ 0) :
    MonotoneOn (level D u) (Ioo 0 (size D)) := by
  intro r hr s hs h
  rw [level_le hd hu hr,level_eq hd hu hs]
  exact h

end Cuts

end Area

end Paper
end
