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

/-! ## The radial gauge and outer normals on the whole boundary -/

namespace Gauge
omit [MeasurableSpace X] [BorelSpace X]
variable {x y u v : X}

omit [FiniteDimensional ℝ X] in
theorem interior_lt (hd : Solid D) (hx : x ∈ interior D) (hu : u ≠ 0) :
    ⟪u,x⟫ < ht D u := by
  have h : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • u) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,ht,hh⟩ := ((h.eventually (mem_interior_iff_mem_nhds.mp hx)).and self_mem_nhdsWithin).exists
  have hs := hd.le u ht
  rw [inner_add_right,real_inner_smul_right] at hs
  exact (lt_add_of_pos_right _ (mul_pos (show 0 < t from hh) (real_inner_self_pos.mpr hu))).trans_le hs

omit [FiniteDimensional ℝ X] in
theorem boundary (hd : Solid D) (hx : x ∈ face D u) (hu : u ≠ 0) : x ∈ frontier D :=
  ⟨subset_closure hx.1,fun h => (interior_lt hd h hu).ne hx.2⟩

variable [Nontrivial X]

theorem inside (hd : Window D) : x ∈ interior D ↔ rate D x < 1 := by
  constructor
  · intro hx
    obtain ⟨w,hw,he⟩ := reaches hd x
    have hh := interior_lt hd.toSolid hx (section_ne_zero hd hw)
    exact he.symm.trans_lt (hh.trans_eq hw)
  intro h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(rate_continuous hd).continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact (rate_iff hd).mp (le_of_lt hy)

theorem edge (hd : Window D) : x ∈ frontier D ↔ rate D x = 1 := by
  rw [frontier,hd.compact.isClosed.closure_eq ,Set.mem_sdiff,inside hd,← rate_iff hd,not_lt,le_antisymm_iff]

theorem exposed (hd : Window D) (hx : x ∈ frontier D) :
    ∃ u : X, ‖u‖ = 1 ∧ x ∈ face D u := by
  obtain ⟨w,hw,he⟩ := reaches hd x
  have hp := norm_pos_iff.mpr (section_ne_zero hd hw)
  have hh : x ∈ face D w := ⟨(rate_iff hd).mp ((edge hd).mp hx).le,
    he.trans (((edge hd).mp hx).trans (show ht D w = 1 from hw).symm)⟩
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hp.ne']
  rwa [Face.direction hd.toSolid (inv_pos.mpr hp)]

theorem projected (hd : Window D) (hx : x ≠ 0) : project D x ∈ frontier D :=
  (edge hd).mpr (project_unit hd hx)

theorem project_eq (hd : Window D) (hx : x ∈ frontier D) : project D x = x := by
  rw [project,(edge hd).mp hx,inv_one,one_smul]

omit [Nontrivial X] in
theorem continuous_project (hd : Window D) (hx : x ≠ 0) : ContinuousAt (project D) x :=
  ((rate_continuous hd).continuousAt.inv₀ (rate_pos hd hx).ne').smul continuousAt_id

theorem normal_exists (hd : Window D) (hx : x ≠ 0) :
    ∃ u : X, ‖u‖ = 1 ∧ project D x ∈ face D u := exposed hd (projected hd hx)

open scoped Classical in
def normal (D : Set X) (x : X) :=
  if h : Window D ∧ x ≠ 0 then (normal_exists h.1 h.2).choose else 0

theorem normal_spec (hd : Window D) (hx : x ≠ 0) :
    ‖normal D x‖ = 1 ∧ project D x ∈ face D (normal D x) := by
  rw [normal,dite_eq_left (And.intro hd hx)]
  exact (normal_exists hd hx).choose_spec

theorem unit (hd : Window D) (hx : x ≠ 0) : ‖normal D x‖ = 1 := (normal_spec hd hx).1

theorem normal_ne (hd : Window D) (hx : x ≠ 0) : normal D x ≠ 0 :=
  norm_ne_zero_iff.mp ((unit hd hx).trans_ne one_ne_zero)

theorem normal_face (hd : Window D) (hx : x ∈ frontier D) : x ∈ face D (normal D x) := by
  have hn : x ≠ 0 := fun he => hx.2 (he.symm ▸ hd.zero)
  simpa only [project_eq hd hx] using (normal_spec hd hn).2

end Gauge

end Paper
end
