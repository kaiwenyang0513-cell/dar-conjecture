module

public import Paper.Average
public import Paper.LogRatio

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

/-! ## First variation at the minimizing pair -/

open Test

variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ} [Nontrivial X]
    {f g h : Test X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem Test.eventual_window (f : Test X) (hd : Window D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Window ((f.cut hd).perturb t) := by
  obtain ⟨_,_,he⟩ := perturb_shell (f.base hd)
  exact he.mono fun _ h => h.1

theorem Extremal.variation (H : Extremal U s K L) (hf : f.Nonneg) (hg : g.Nonneg)
    (h₀ : Compatible K L f g h)
    (hP : ∀ t, U.Invariant ((f.cut H.windows.1).perturb t))
    (hQ : ∀ t, U.Invariant ((g.cut H.windows.2).perturb t)) :
    surface volume (K+L) h.val + L₀ s K L * loss volume f g H.windows.1 H.windows.2 ≤
      1/p₀ s K L * surface volume K f.val + 1/q₀ s K L * surface volume L g.val := by
  have hk := H.windows.1
  have hl := H.windows.2
  have hs := hk.add hl
  let P (t : ℝ) := (f.cut hk).perturb t
  let Q (t : ℝ) := (g.cut hl).perturb t
  let S (t : ℝ) := (h.cut hs).perturb t
  have hP0 : P 0 = K := (f.cut hk).perturb_zero.trans (f.body hk)
  have hQ0 : Q 0 = L := (g.cut hl).perturb_zero.trans (g.body hl)
  have hS0 : S 0 = K+L := (h.cut hs).perturb_zero.trans (h.body hs)
  have ha : 0 < volume.real (P 0) := by rw [hP0];exact hk.pos volume
  have hb : 0 < volume.real (Q 0) := by rw [hQ0];exact hl.pos volume
  have hv : 0 < volume.real (S 0) := by rw [hS0];exact hs.pos volume
  have hm : 0 < volume.real (P 0 ∩ Q 0) := by rw [hP0,hQ0];exact (hk.inter hl).pos volume
  have hd := score_deriv (A:=fun t => volume.real (P t)) (B:=fun t => volume.real (Q t))
    (V:=fun t => volume.real (S t)) (M:=fun t => volume.real (P t ∩ Q t))
    s ha hb hv hm (f.volume_deriv volume hk) (g.volume_deriv volume hl)
      (h.volume_deriv volume hs) (intersection_deriv volume f g hk hl)
  simp only [hP0,hQ0,hS0] at hd
  apply scale_deriv (zero_lt_one.trans H.exponent.1) (hk.pos volume) (hl.pos volume)
    (hs.pos volume) ((hk.inter hl).pos volume)
  apply hd
  filter_upwards [f.eventual_window hk,g.eventual_window hl,h.eventual_window hs,
    self_mem_nhdsWithin] with t ht hu hw hp
  have hC : Candidate U (P t) (Q t) := ⟨ht.toSolid,hu.toSolid,hP t,hQ t⟩
  exact H.score_le hC hw (h₀.inclusion hk hl hf hg (le_of_lt hp))

/-- The four terms of (3.5) in codimension zero. -/
theorem Extremal.tests (H : Extremal U s K L) (hf : f.Nonneg) (hg : g.Nonneg)
    (hh : h.Nonneg) (h₀ : Compatible K L f g h) :
    surface volume (K+L) h.val +
      L₀ s K L * surface volume K (fun w => (interior L).indicator (f w)) ≤
      1/p₀ s K L * surface volume K f.val + 1/q₀ s K L * surface volume L g.val := by
  have hk := H.windows.1
  have hl := H.windows.2
  have hv := H.variation (avg_nonneg U hf) (avg_nonneg U hg)
    (h₀.average H.invL H.invR hf hg hh)
    (avg_perturb H.invL hk hf) (avg_perturb H.invR hl hg)
  have hlo := loss_lower volume hk hl (avg_nonneg U hf) (avg_nonneg U hg)
  rw [avg_surface H.invL hk,avg_surface H.invR hl,avg_surface (H.invL.sum H.invR) (hk.add hl)] at hv
  rw [avg_restriction H.invL hk H.invR.interior isOpen_interior.measurableSet] at hlo
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hlo
    (pos_coefficients H.exponent hk hl).2.2.le) _).trans hv

/-- The codimension j inequality. All tests are on the space of the
projected bodies, and O is the indicated part of the first body. -/
def ProjectionInequality (p q l : ℝ) (j : ℕ) (P Q O : Set X) : Prop :=
  ∀ f g h : Test X, f.Nonneg → g.Nonneg → h.Nonneg → Compatible P Q f g h →
    surface volume (P+Q) (fun u x => (h u x)^(j+1)) +
      l * surface volume P (fun u => O.indicator (fun x => (f u x)^(j+1))) ≤
    1/p * surface volume P (fun u x => (f u x)^(j+1)) +
      1/q * surface volume Q (fun u x => (g u x)^(j+1))

theorem Extremal.base (H : Extremal U s K L) :
    ProjectionInequality (p₀ s K L) (q₀ s K L) (L₀ s K L) 0 K L (interior L) := by
  intro f g h hf hg hh h₀
  simpa only [zero_add,pow_one] using H.tests hf hg hh h₀

end Paper
end
