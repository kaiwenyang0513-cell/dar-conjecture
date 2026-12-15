module

public import Paper.Rows
public import Paper.Split
public import Paper.Overlap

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

/-! ## Sections of Cartesian powers by the normalized sum -/

def power (N : ℕ) (D : Set X) : Set (Slots X N) := {x | ∀ i, x i ∈ D}

def slice (N : ℕ) [NeZero N] (D : Set X) (y : X) : Set (E X N) :=
  {z | z.val + lift N y ∈ power N D}

def flat (N : ℕ) [NeZero N] (D : Set X) : Set (E X N) := slice N D 0

section geometry
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem compact_power (N : ℕ) [NeZero N] (hd : IsCompact D) :
    IsCompact (power N D) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod N => X)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_pi_infinite fun _ => hd)

omit [FiniteDimensional ℝ X] in
theorem convex_power (N : ℕ) [NeZero N] (hd : Convex ℝ D) : Convex ℝ (power N D) :=
  fun _ hx _ hy _ _ ha hb hab i => hd (hx i) (hy i) ha hb hab

omit [FiniteDimensional ℝ X] in
theorem power_window (N : ℕ) [NeZero N] (hd : Window D) : Window (power N D) := by
  have ho : IsOpen (power N (interior D)) := by
    have he : power N (interior D) =
        ⋂ i : ZMod N, (fun x : Slots X N => x i) ⁻¹' interior D := by
      ext x
      simp only [power,mem_ofPred_eq,mem_iInter,mem_preimage]
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_interior.preimage (PiLp.continuous_apply 2 (fun _ => X) i)
  have hz : (0:Slots X N) ∈ interior (power N D) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (ho.mem_nhds (show (0:Slots X N) ∈ power N (interior D) from fun _ => hd.zero))
      fun _ h i => interior_subset (h i))
  exact ⟨⟨compact_power N hd.compact,convex_power N hd.convex,0,hz⟩,hz⟩

theorem compact_slice (N : ℕ) [NeZero N] (hd : IsCompact D) (y : X) :
    IsCompact (slice N D y) := by
  have h : IsCompact ((fun z : Slots X N => z + lift N y) ⁻¹' power N D) :=
    (Homeomorph.addRight (lift N y)).isCompact_preimage.mpr (compact_power _ hd)
  exact (E X N).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage h

omit [FiniteDimensional ℝ X] in
theorem flat_mem {z : E X N} : z ∈ flat N D ↔ ∀ i, z.val i ∈ D := by
  rw [flat,slice,mem_ofPred_eq,lift_zero,add_zero]
  rfl

theorem flat_window (N : ℕ) [NeZero N] (hd : Window D) : Window (flat N D) := by
  have hi := (power_window N hd).zero
  have hz : (0:E X N) ∈ interior (flat N D) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (show power N D ∈ 𝓝 (↑(0:E X N) : Slots X N) from mem_interior_iff_mem_nhds.mp hi))
      (fun _ hx => flat_mem.mpr hx))
  refine ⟨⟨compact_slice N hd.compact 0,?_,0,hz⟩,hz⟩
  intro x hx y hy a b ha hb hab
  exact flat_mem.mpr (fun i => hd.convex (flat_mem.mp hx i) (flat_mem.mp hy i) ha hb hab)

section linear
omit [FiniteDimensional ℝ X]

theorem invariant_flat (hp : N.Prime) (hn : 5 ≤ N) (D : Set X) :
    (shifts X hp hn).Invariant (flat N D) := by
  intro a
  have h (b : ZMod N) (x : E X N) (hx : x ∈ flat N D) : rotate b x ∈ flat N D :=
    flat_mem.mpr (fun i => flat_mem.mp hx _)
  refine Subset.antisymm (image_subset_iff.mpr (fun _ hx => h _ _ hx)) ?_
  intro x hx
  exact ⟨_, h (-a) x hx, show rotate a (rotate (-a) x) = x by
    rw [← rotate_add,add_neg_cancel,rotate_zero]⟩

theorem flat_inter (N : ℕ) [NeZero N] (K L : Set X) :
    flat N K ∩ flat N L = flat N (K ∩ L) := by
  ext x
  simp only [mem_inter_iff,flat_mem,forall_and]

theorem flat_sum (N : ℕ) [NeZero N] (K L : Set X) :
    flat N K + flat N L ⊆ flat N (K+L) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact flat_mem.mpr fun i => add_mem_add (flat_mem.mp ha i) (flat_mem.mp hb i)

theorem slice_fibers (N : ℕ) [NeZero N] (hd : Convex ℝ D) : Fibers (slice N D) := by
  intro y z a b ha hb hab x hx
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := mem_add.mp hx
  change (a • u.val + b • v.val) + lift N (a • y + b • z) ∈ power N D
  rw [lift_add,lift_smul,lift_smul,add_add_add_comm,← smul_add,← smul_add]
  exact convex_power N hd hu hv ha.le hb.le hab

theorem normalized_mem (hd : Convex ℝ D) {x : Slots X N} (hx : x ∈ power N D) :
    normalized X N x ∈ scaleN N • D := by
  rw [mem_smul_set_iff_inv_smul_mem₀ (scale_pos N).ne',normalized_apply,smul_smul,
    ← mul_inv,scale_sq,total_apply]
  have ha := hd.centerMass_mem (t:=Finset.univ) (w:=fun _ : ZMod N => (1:ℝ))
    (z:=fun i => x i) (fun _ _ => zero_le_one) (by simp [ZMod.card,NeZero.pos]) (fun i _ => hx i)
  simpa [Finset.centerMass,ZMod.card] using ha

theorem slice_empty (N : ℕ) [NeZero N] (hd : Convex ℝ D) {y : X}
    (hy : y ∉ scaleN N • D) : slice N D y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := normalized_mem hd (show z.val + lift N y ∈ power N D from hz)
  rw [normalized_add] at h
  exact hy h

end linear
end geometry

def area (N : ℕ) [NeZero N] (D : Set X) (y : X) := volume.real (slice N D y)

theorem area_concave [Nontrivial X] (hN : 5 ≤ N) (hd : Window D) :
    ConcaveOn ℝ {y | 0 < area N D y}
      (fun y => root (Module.finrank ℝ (E X N)) (area N D y)) :=
  root_concave (X:=E X N) (Y:=X) (F:=slice N D) volume
    (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) (rank_large (X:=X) hN)))
    (slice_fibers N hd.convex) (compact_slice N hd.compact)

theorem area_measurable (N : ℕ) [NeZero N] (hd : IsCompact D) : Measurable (area N D) := by
  let G : X × (E X N) → ℝ := fun p => (power N D).indicator (fun _ => (1:ℝ))
    (p.2.val + lift N p.1)
  have h : Measurable G := (measurable_const.indicator (compact_power N hd).measurableSet).comp
    ((splitMeasurable X N).measurable.comp measurable_swap)
  have he : area N D = fun y => ∫ z : E X N, G (y,z) := by
    funext y
    have hu : (fun z : E X N => G (y,z)) =
        (slice N D y).indicator (fun _ => (1:ℝ)) := by
      ext z
      by_cases h : z.val + lift N y ∈ power N D
      · rw [indicator_of_mem (show z ∈ slice N D y from h)]
        exact indicator_of_mem h _
      rw [indicator_of_notMem (show z ∉ slice N D y from h)]
      exact indicator_of_notMem h _
    rw [hu,integral_indicator (compact_slice N hd y).measurableSet,setIntegral_const,smul_eq_mul,
      mul_one]
    rfl
  rw [he]
  exact h.stronglyMeasurable.integral_prod_right.measurable

end SectionSpace

end Paper
end
