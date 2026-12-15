module

public import Paper.Constraints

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

open ConvexVol.Radial Metric
namespace CutFamily
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-! ## Active constraints at a regular boundary point -/

variable {A : CutFamily X ι} {x w : X} {i : ι}

def Regular (A : CutFamily X ι) (x w : X) : Prop :=
  x ∈ A.body ∧ ‖w‖ = 1 ∧ ⟪w,x⟫ = ht A.body w ∧
    ∀ v : X, ‖v‖ = 1 → ⟪v,x⟫ = ht A.body v → v = w

omit [CompactSpace ι] [Nonempty ι] [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem regular_ae [Nontrivial X] (N : Normals μ A.body (ballRef X)) :
    ∀ᵐ y ∂μ, A.Regular (project A.body y) (N.dir y) := by
  filter_upwards [N.normal] with y hy
  refine ⟨project_mem N.base y,(ball_height _).symm.trans (N.unit _),
    (hy _ (N.unit y)).mpr rfl,fun v hv => ?_⟩
  exact (hy v ((ball_height v).trans hv)).mp

section localFacts
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

omit [CompactSpace ι] [Nonempty ι] in
theorem slack_nn (hx : x ∈ A.body) (i : ι) : 0 ≤ A.slack x i := sub_nonneg.mpr (hx i)

omit [CompactSpace ι] [Nonempty ι] in
theorem tight_eq : i ∈ A.tight x ↔ ⟪A.u i,x⟫ = A.b i := by
  exact sub_eq_zero.trans eq_comm

omit [CompactSpace ι] [Nonempty ι] in
theorem Regular.common (h : A.Regular x w) (hd : Window A.body) (hi : i ∈ A.tight x) :
    A.u i = w ∧ A.b i = ht A.body w := by
  have hh := tight_eq.mp hi
  obtain ⟨y,hy,he⟩ := hd.attains (A.u i)
  have hm : ⟪A.u i,x⟫ = ht A.body (A.u i) :=
    (hd.le _ h.1).antisymm (he.ge.trans ((hy i).trans_eq hh.symm))
  have hu := h.2.2.2 _ (A.unit i) hm
  exact ⟨hu,hh.symm.trans (by rw [hu,h.2.2.1])⟩

theorem Regular.active (h : A.Regular x w) (hd : Window A.body) :
    (A.tight x).Nonempty := by
  have hmin := isCompact_univ.exists_isMaxOn univ_nonempty
    ((A.normal_cont.inner (continuous_const (y:=x))).sub A.height_cont).continuousOn
  obtain ⟨i,_,hi⟩ := hmin
  rcases (h.1 i).eq_or_lt with he|hlt
  · exact ⟨i,tight_eq.mpr he⟩
  have hm : ∀ j, ⟪A.u j,x⟫ < A.b j := by
    intro j
    have h' : ⟪A.u j,x⟫-A.b j ≤ ⟪A.u i,x⟫-A.b i := hi (mem_univ j)
    linarith only [h',hlt]
  let F := fun p : ℝ × ι => ⟪A.u p.2,p.1 • x⟫ - A.b p.2
  have hf : Continuous F :=
    ((A.normal_cont.comp continuous_snd).inner (continuous_fst.smul continuous_const)).sub
      (A.height_cont.comp continuous_snd)
  have hs : ({1}:Set ℝ) ×ˢ (univ : Set ι) ⊆ F ⁻¹' Iio 0 := by
    rintro ⟨r,j⟩ ⟨hr,_⟩
    change r = 1 at hr
    change ⟪A.u j,r • x⟫ - A.b j < 0
    rw [hr,one_smul]
    exact sub_neg.mpr (hm _)
  obtain ⟨I,U,hI,_,h₀,hU,hIU⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (isOpen_Iio.preimage hf) hs
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 1, r ∈ I from
    mem_nhdsWithin_of_mem_nhds (hI.mem_nhds (h₀ rfl))).and self_mem_nhdsWithin).exists
  have hh : r • x ∈ A.body := fun j => sub_nonpos.mp (le_of_lt
    (show ⟪A.u j,r • x⟫ - A.b j < 0 from hIU (show (r,j) ∈ I ×ˢ U from ⟨hr,hU (mem_univ _)⟩)))
  have he := hd.le w hh
  rw [real_inner_smul_right,h.2.2.1] at he
  have hw : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq h.2.1.symm)
  exact (not_le_of_gt (lt_mul_of_one_lt_left (ht_pos hd hw) hr') he).elim

theorem Regular.maximizer (h : A.Regular x w) (hd : Window A.body) :
    ∃ i ∈ A.tight x, A.speed x = A.F i x := by
  have hc : IsCompact (A.tight x) :=
    (isClosed_eq (A.slack_cont x) continuous_const).isCompact
  obtain ⟨i,hi,hm⟩ := hc.exists_isMaxOn (h.active hd) (A.test_at x).continuousOn
  exact ⟨i,hi,IsGreatest.csSup_eq ⟨mem_image_of_mem _ hi,forall_mem_image.mpr fun _ h => hm h⟩⟩

omit [Nonempty ι] in
theorem le_speed (hi : i ∈ A.tight x) : A.F i x ≤ A.speed x := by
  have hc : IsCompact (A.tight x) :=
    (isClosed_eq (A.slack_cont x) continuous_const).isCompact
  exact le_csSup (hc.bddAbove_image (A.test_at x).continuousOn) (mem_image_of_mem _ hi)

end localFacts

end CutFamily

end Paper
end
