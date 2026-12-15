module

public import Paper.SectionLimit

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

/-! ## The three assertions in all dimensions and the fixed cyclic action -/

variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

section transport
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def Rotation.transport (U : Rotation X N) (e : X ≃ₗᵢ[ℝ] Y) : Rotation Y N where
  prime := U.prime
  large := U.large
  move i := (e.symm.trans (U.move i)).trans e
  zero y := by simp [U.zero]
  add i j y := by simp [U.add]
  free i hi y h := by
    have hm : U.move i (e.symm y) = e.symm y := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact h
    simpa using congrArg e (U.free i hi _ hm)

theorem Rotation.Invariant.transport (h : U.Invariant K) (e : X ≃ₗᵢ[ℝ] Y) :
    (U.transport e).Invariant (e '' K) := by
  intro i
  rw [image_image]
  change (fun x => e (U.move i (e.symm (e x)))) '' K = _
  simp_rw [e.symm_apply_apply]
  rw [← image_image,h i]

end transport

theorem volume_isometry (e : X ≃ₗᵢ[ℝ] Y) (D : Set X) :
    volume.real (e '' D) = volume.real D := by
  have h := e.measurePreserving.setIntegral_image_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _ => (1:ℝ)) D
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

theorem ratio_isometry (e : X ≃ₗᵢ[ℝ] Y) (s : ℝ) (K L : Set X) :
    ratio volume s (e '' K) (e '' L) = ratio volume s K L := by
  rw [ratio,ratio,← image_add,← image_inter e.injective,e.toLinearEquiv.finrank_eq]
  simp only [volume_isometry]

/-- The hypotheses under which we take the infimum in Proposition 2.1. -/
structure Candidate (U : Rotation X N) (K L : Set X) : Prop where
  left : Solid K
  right : Solid L
  invL : U.Invariant K
  invR : U.Invariant L

theorem Candidate.windows (h : Candidate U K L) : Window K ∧ Window L :=
  ⟨h.invL.window h.left,h.invR.window h.right⟩

theorem Candidate.maximal (h : Candidate U K L) (hd : d ≠ 0) :
    bestOverlap volume K L = volume.real (K ∩ L) :=
  h.invL.maximal h.invR hd h.left h.right

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem Candidate.transport (h : Candidate U K L) (e : X ≃ₗᵢ[ℝ] Y) :
    Candidate (U.transport e) (e '' K) (e '' L) :=
  ⟨(image_window e.toContinuousLinearEquiv h.left.compact h.left.convex h.windows.1.zero).toSolid,
    (image_window e.toContinuousLinearEquiv h.right.compact h.right.convex h.windows.2.zero).toSolid,
    h.invL.transport e,h.invR.transport e⟩

open SectionSpace

theorem from_prime [Nontrivial X] (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L)
    (h : ¬Fixed volume s K L) :
    ∃ (m : ℕ) (_ : 3 ≤ m) (n : ℕ) (_ : NeZero n) (U : Rotation (Rn m) n)
      (P Q : Set (Rn m)), Candidate U P Q ∧ ratio volume s P Q < 1 := by
  obtain ⟨n,hp,hn,hr⟩ := prime_violation hs hk hl h
  let : NeZero n := ⟨hp.ne_zero⟩
  let U := shifts X hp hn
  have hc : Candidate U (flat n K) (flat n L) :=
    ⟨(flat_window n hk).toSolid,(flat_window n hl).toSolid,invariant_flat hp hn K,
      invariant_flat hp hn L⟩
  let e := (stdOrthonormalBasis ℝ (E X n)).repr
  refine ⟨_,rank_large (X:=X) hn,n,inferInstance,_,_,_,hc.transport e,?_⟩
  rw [ratio_isometry]
  rw [ratioRoot_eq] at hr
  exact lt_of_not_ge (fun hge => hr.not_ge (Real.one_le_rpow hge (by positivity)))

theorem invariant_counterexample (h : ¬TheoremB) :
    ∃ (s : ℝ) (_ : s ∈ Ioo (1:ℝ) 2) (m : ℕ) (_ : 3 ≤ m)
      (n : ℕ) (_ : NeZero n) (U : Rotation (Rn m) n) (P Q : Set (Rn m)),
        Candidate U P Q ∧ ratio volume s P Q < 1 := by
  obtain ⟨e,he,P,Q,s,hP,hQ,hs,hf⟩ := failure_at_one_exponent h
  let : Nonempty (Fin e) := Fin.pos_iff_nonempty.mp he
  exact ⟨s,hs,from_prime hs hP hQ hf⟩

def MaximalBound : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Body K → Body L →
    rhs n (volume.real K) (volume.real L) (bestOverlap volume K L) ≤ root n (volume.real (K+L))

def AlignedBound : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Body K → Body L →
    rhs n (volume.real K) (volume.real L) (alignedOverlap volume K L) ≤ root n (volume.real (K+L))

theorem maximal_implies_B (h : MaximalBound) : TheoremB := by
  by_contra hB
  obtain ⟨s,hs,m,hm,n,hN,U,P,Q,hc,hr⟩ := invariant_counterexample hB
  have hd : Module.finrank ℝ (Rn m) ≠ 0 := by rw [finrank_euclideanSpace_fin]; omega
  have hv := violation volume hd hs hc.windows.1 hc.windows.2 hr
  rw [finrank_euclideanSpace_fin,← hc.maximal hd] at hv
  exact hv.not_ge (h m (by omega) P Q (bodyOfSolid hc.left) (bodyOfSolid hc.right))

theorem aligned_implies_maximal (h : AlignedBound) : MaximalBound := by
  intro n hn K L hk hl
  obtain ⟨hz,hz',_⟩ := aligned_max volume hk.solid hl.solid
  obtain ⟨_,ha,hb⟩ := overlap_limits volume hk.1 hl.1 hk.2.2 hl.2.2
  exact (rhs_anti hn.ne' hz hz' ha hb).trans (h n hn K L hk hl)

theorem A_implies_aligned (h : TheoremA) : AlignedBound :=
  fun n hn K L hk hl => (h n hn K L hk hl).2.2.2.2.1

theorem equivalences :
    (TheoremB ↔ TheoremA) ∧ (TheoremA ↔ AlignedBound) ∧ (AlignedBound ↔ MaximalBound) := by
  have ba := A_of_B
  have ac := A_implies_aligned
  have cm := aligned_implies_maximal
  have mb := maximal_implies_B
  exact ⟨⟨ba,mb ∘ cm ∘ ac⟩,⟨ac,ba ∘ mb ∘ cm⟩,⟨cm,ac ∘ ba ∘ mb⟩⟩

end Paper
end
