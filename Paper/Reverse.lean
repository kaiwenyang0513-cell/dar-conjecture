module

public import Paper.Foundation

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Reverse

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
def over (C : X → Set X) (D : Set X) : Set X := {z | ∃ s ∈ D, z ∈ C s}

def MonoRel (C : X → Set X) : Prop :=
  ∀ s t : X, ∀ x ∈ C s, ∀ y ∈ C t, 0 ≤ ⟪s - t, x - y⟫
variable [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable {C : X → Set X}

def split (C : X → Set X) (d : X) (r : ℝ) :=
  over C {s | ⟪s,d⟫ < r} ∩ over C {s | r < ⟪s,d⟫}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem along_line (hm : MonoRel C) (d : X) (r : ℝ) (x : X)
    {a b : ℝ} (h : a < b) (ha : x + a • d ∈ split C d r) (hb : x + b • d ∈ split C d r) :
    False := by
  obtain ⟨s, hs, hxs⟩ := hb.1
  obtain ⟨t, ht, hxt⟩ := ha.2
  have hpos := hm s t _ hxs _ hxt
  rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_right, inner_sub_left] at hpos
  exact (not_le_of_gt (mul_neg_of_pos_of_neg (sub_pos.mpr h)
    (sub_neg.mpr (lt_trans hs ht)))) hpos

variable (μ : Measure X) [μ.IsAddHaarMeasure]

theorem split_null (hm : MonoRel C) (hC : ∀ D, IsOpen D → MeasurableSet (over C D))
    (d : X) (r : ℝ) : μ (split C d r) = 0 := by
  have hs : MeasurableSet (split C d r) :=
    (hC _ (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).inter
      (hC _ (isOpen_lt continuous_const (continuous_id.inner continuous_const)))
  let F := fun a : ℝ => (fun x => x + a • d) ⁻¹' split C d r
  have hf : ∀ a, MeasurableSet (F a) := fun _ =>
    hs.preimage (measurable_id.add measurable_const)
  have hdis : Pairwise (fun a b => Disjoint (F a) (F b)) := by
    intro a b h
    apply disjoint_left.mpr
    intro x ha hb
    rcases h.lt_or_gt with h|h
    · exact along_line hm d r x h ha hb
    · exact along_line hm d r x h hb ha
  have hct := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hf hdis
  by_contra hn
  apply not_countable_univ (α := ℝ)
  apply hct.mono
  intro a _
  change 0 < μ ((fun x => x + a • d) ⁻¹' split C d r)
  rw [measure_preimage_add_right]
  exact pos_iff_ne_zero.mpr hn

theorem unique_ae (hm : MonoRel C) (hC : ∀ D, IsOpen D → MeasurableSet (over C D)) :
    ∀ᵐ z ∂μ, ∀ s t, z ∈ C s → z ∈ C t → s = t := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  have good : ∀ᵐ z ∂μ, ∀ i : ℕ, ∀ r : ℚ, z ∉ split C (d i) r :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun r =>
      measure_eq_zero_iff_ae_notMem.mp (split_null μ hm hC (d i) r)
  filter_upwards [good] with z hz s t hs ht
  by_contra h
  have hne : {x : X | ⟪s,x⟫ < ⟪t,x⟫}.Nonempty := by
    refine ⟨t - s, ?_⟩
    have hpos := real_inner_self_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
    rw [inner_sub_left] at hpos
    exact sub_pos.mp hpos
  obtain ⟨i, hi⟩ := hd.exists_mem_open
    (isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) hne
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show ⟪s,d i⟫ < ⟪t,d i⟫ from hi)
  exact hz i r ⟨⟨s,hr,hs⟩,⟨t,hr',ht⟩⟩

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem full_set {σ : Measure X} {p : X → Prop} (h : ∀ᵐ s ∂σ, p s) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ s ∂σ, s ∈ D) ∧ ∀ s ∈ D, p s := by
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨Nᶜ, hm.compl, measure_eq_zero_iff_ae_notMem.mp hn,
    fun _ hs => by_contra fun he => hs (hN he)⟩

/-- There is a Borel reverse selector giving the actual label at
almost every physical point with any label at all. -/
theorem reverse (hm : MonoRel C) (hC : ∀ D, IsOpen D → MeasurableSet (over C D)) :
    ∃ f : X → X, Measurable f ∧ ∀ᵐ z ∂μ, ∀ s, z ∈ C s → f z = s := by
  classical
  obtain ⟨D, hD, hfull, huni⟩ := full_set (unique_ae μ hm hC)
  let P := D ∩ over C univ
  have hP : MeasurableSet P := hD.inter (hC _ isOpen_univ)
  have hex : ∀ z ∈ P, ∃ s, z ∈ C s := by
    intro z hz
    obtain ⟨s,_,hs⟩ := hz.2
    exact ⟨s,hs⟩
  let f := fun z => if h : z ∈ P then (hex z h).choose else 0
  have hf : ∀ z ∈ P, z ∈ C (f z) := by
    intro z hz
    unfold f
    rw [dite_eq_left hz]
    exact (hex z hz).choose_spec
  have hu : ∀ z ∈ D, ∀ s, z ∈ C s → f z = s := by
    intro z hz s hs
    exact huni z hz (f z) s (hf z ⟨hz,⟨s,mem_univ _,hs⟩⟩) hs
  refine ⟨f, measurable_of_isOpen (fun O hO => ?_), ?_⟩
  · have he : f ⁻¹' O = (P ∩ over C O) ∪ (Pᶜ ∩ (fun _ : X => (0 : X)) ⁻¹' O) := by
      ext z
      constructor
      · intro hz
        by_cases hp : z ∈ P
        · exact Or.inl ⟨hp, f z, hz, hf z hp⟩
        · change f z ∈ O at hz
          simp [f, hp] at hz
          exact Or.inr ⟨hp,hz⟩
      · rintro (⟨hp,s,hs,hz⟩|⟨hp,hz⟩)
        · change f z ∈ O
          rw [hu z hp.1 s hz]
          exact hs
        · change f z ∈ O
          change z ∉ P at hp
          change (0 : X) ∈ O at hz
          simpa [f,hp] using hz
    rw [he]
    exact (hP.inter (hC _ hO)).union (hP.compl.inter (measurable_const hO.measurableSet))
  · filter_upwards [hfull] with z hz
    exact hu z hz

end Reverse
end ConvexVol
end
