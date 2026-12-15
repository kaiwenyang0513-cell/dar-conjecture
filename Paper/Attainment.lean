module

public import Paper.Continuity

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

open TopologicalSpace Metric SupportSets
namespace Selection
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}

/-! ## Attainment of the fixed-exponent minimum (Proposition 2.1) -/

open Scalar
variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}

theorem candidate (hd : d ≠ 0) (hs : 1 < s)
    (ha : Tendsto A atTop (𝓝 P)) (hb : Tendsto B atTop (𝓝 Q))
    (hc : ∀ n, Candidate U (A n) (B n))
    (hv : ∀ n, volume.real ((A n : Set X) + (B n : Set X)) = 1)
    (hr : ∀ n, ratio volume s (A n : Set X) (B n : Set X) < 1) :
    Candidate U (P : Set X) Q := by
  have hl n := (hc n).bounds hd hs (hv n) (hr n)
  exact ⟨solid ha (fun n => (hc n).left) (floorVol_pos d hs)
      (fun n => (hl n).1.trans (hl n).2.1.1),
    solid hb (fun n => (hc n).right) (floorVol_pos d hs)
      (fun n => (hl n).1.trans (hl n).2.2.1),
    invariant ha (fun n => (hc n).invL),invariant hb (fun n => (hc n).invR)⟩

theorem vol_sum (ha : Tendsto A atTop (𝓝 P)) (hb : Tendsto B atTop (𝓝 Q))
    (hc : ∀ n, Candidate U (A n) (B n)) :
    Tendsto (fun n => volume.real ((A n : Set X) + (B n : Set X))) atTop
      (𝓝 (volume.real ((P : Set X) + (Q : Set X)))) := by
  have hh (n : ℕ) : Solid (sum (A n) (B n) : Set X) := by
    rw [sum_coe]
    exact ((hc n).windows.1.add (hc n).windows.2).toSolid
  simpa only [sum_coe] using volume_convex (sum_limit ha hb) hh

theorem ratio_limit (hs : 1 < s)
    (ha : Tendsto A atTop (𝓝 P)) (hb : Tendsto B atTop (𝓝 Q))
    (hc : ∀ n, Candidate U (A n) (B n)) (h : Candidate U P Q) :
    Tendsto (fun n => ratio volume s (A n : Set X) (B n : Set X)) atTop (𝓝 (ratio volume s (P : Set X) (Q : Set X))) := by
  have hp := coeff_pos hs
  have hl := fun n => (hc n).left
  have hr := fun n => (hc n).right
  have hn := ((vol_sum ha hb hc).rpow_const (p:=s)
    (Or.inl ((h.windows.1.add h.windows.2).pos volume).ne')).mul
    ((volume_inter ha hb hl hr).rpow_const (p:=2-s)
      (Or.inl ((h.windows.1.inter h.windows.2).pos volume).ne'))
  have hd := ((volume_convex ha hl).const_mul (coeff s^d)).mul (volume_convex hb hr)
  exact hn.div hd (mul_pos (mul_pos (pow_pos hp _) (h.left.pos volume))
    (h.right.pos volume)).ne'

end Selection

open Scalar Selection
variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}

/-- The minimum ranges over all invariant solid pairs, with no
restriction on the size, shape, or volume of the competitors. -/
structure Extremal (U : Rotation X N) (s : ℝ) (K L : Set X) : Prop extends Candidate U K L where
  dim : 3 ≤ d
  exponent : s ∈ Ioo (1:ℝ) 2
  below : ratio volume s K L < 1
  least : ∀ P Q : Set X, Candidate U P Q → ratio volume s K L ≤ ratio volume s P Q

theorem attain (hd : 3 ≤ d) (hs : s ∈ Ioo (1:ℝ) 2) (h : Candidate U K L)
    (hr : ratio volume s K L < 1) :
    ∃ P Q : Set X, Extremal U s P Q ∧ volume.real (P+Q) = 1 := by
  have hn : d ≠ 0 := by omega
  let V : Set ℝ := {r | r < 1 ∧ ∃ P Q : Set X, Candidate U P Q ∧ ratio volume s P Q = r}
  have he : ratio volume s K L ∈ V := ⟨hr,K,L,h,rfl⟩
  have hb : BddBelow V := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,P,Q,hc,rfl⟩
    exact (ratio_pos volume hs.1 hc.windows.1 hc.windows.2).le
  have hlt := (csInf_le hb he).trans_lt hr
  obtain ⟨r,_,ht,hm⟩ := exists_seq_tendsto_sInf ⟨_,he⟩ hb
  have hex (n : ℕ) : ∃ A B : NonemptyCompacts X, Candidate U A B ∧
      volume.real ((A : Set X)+(B : Set X)) = 1 ∧ ratio volume s (A : Set X) (B : Set X) = r n ∧
      (A : Set X) ⊆ closedBall (0:X) (radius X) ∧ (B : Set X) ⊆ closedBall (0:X) (radius X) := by
    obtain ⟨P,Q,hc,heq⟩ := (hm n).2
    obtain ⟨P',Q',hc',hv,hr',hp,hq⟩ := hc.round hn s
    exact ⟨⟨⟨P',hc'.left.compact⟩,hc'.left.ne⟩,⟨⟨Q',hc'.right.compact⟩,hc'.right.ne⟩,
      hc',hv,hr'.trans heq,hp,hq⟩
  choose A B hc hv heq hp hq using hex
  obtain ⟨P,Q,φ,hφ,ha,hb'⟩ := blaschke (isCompact_closedBall _ _) hp hq
  have hlim := Selection.candidate hn hs.1 ha hb' (fun n => hc (φ n)) (fun n => hv (φ n))
    (fun n => (heq (φ n)).trans_lt (hm _).1)
  have hval : ratio volume s (P : Set X) (Q : Set X) = sInf V :=
    tendsto_nhds_unique_of_eventuallyEq
      (ratio_limit hs.1 ha hb' (fun n => hc (φ n)) hlim)
      (ht.comp hφ.tendsto_atTop) (Eventually.of_forall (fun n => heq (φ n)))
  refine ⟨P,Q,⟨hlim,hd,hs,hval.trans_lt hlt,?_⟩,?_⟩
  · intro P' Q' hc'
    rw [hval]
    rcases lt_or_ge (ratio volume s P' Q') 1 with hl|hl
    · exact csInf_le hb ⟨hl,P',Q',hc',rfl⟩
    exact hlt.le.trans hl
  exact tendsto_nhds_unique_of_eventuallyEq (vol_sum ha hb' (fun n => hc (φ n)))
    tendsto_const_nhds (Eventually.of_forall (fun n => hv (φ n)))

/-- Proposition 2.1, including the normalization of the selected pair and
the attainment of maximum overlap at zero. -/
theorem proposition_2_1 (h : ¬TheoremB) :
    ∃ (s : ℝ) (m n : ℕ) (_ : NeZero n) (U : Rotation (Rn m) n) (P Q : Set (Rn m)),
      Extremal U s P Q ∧ volume.real (P+Q) = 1 ∧
        bestOverlap volume P Q = volume.real (P ∩ Q) := by
  obtain ⟨s,hs,m,hm,n,hn,U,K,L,hc,hr⟩ := invariant_counterexample h
  have hd : 3 ≤ Module.finrank ℝ (Rn m) := by rwa [finrank_euclideanSpace_fin]
  obtain ⟨P,Q,he,hv⟩ := attain hd hs hc hr
  exact ⟨s,m,n,hn,U,P,Q,he,hv,he.toCandidate.maximal (by omega)⟩

end Paper
end
