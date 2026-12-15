module

public import Paper.LawOrder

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## The two active sets of Proposition 9.2 -/

def active (K L : Set X) := {u | ht (K ∩ L) u = ht K u}

def two (hk : Window K) (hl : Window L) (hc : Continuous φ) :=
  Test.intersection (Test.direction φ hc) (Test.zeroTest X) hk hl

section
omit [MeasurableSpace X] [BorelSpace X]

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem active_closed (hk : Window K) (hl : Window L) : IsClosed (active K L) :=
  isClosed_eq (hk.inter hl).continuous hk.continuous

omit [Nontrivial X] in
theorem two_body (hk : Window K) (hl : Window L) (hc : Continuous φ) :
    (two hk hl hc).body = K ∩ L :=
  Test.intersection_body _ _ hk hl

omit [Nontrivial X] in
theorem two_window (hk : Window K) (hl : Window L) (hc : Continuous φ) :
    Window (two hk hl hc).body := by rw [two_body]; exact hk.inter hl

variable {x u : X}

theorem two_cases (hk : Window K) (hl : Window L) (hc : Continuous φ)
    (hr : (two hk hl hc).Regular x u) :
    (u ∈ active K L ∧ (two hk hl hc).speed x = φ u) ∨
    (u ∈ active L K ∧ (two hk hl hc).speed x = 0) := by
  obtain ⟨i,hi,he⟩ := hr.maximizer (two_window hk hl hc)
  obtain ⟨h₁,h₂⟩ := hr.common (two_window hk hl hc) hi
  rw [two_body] at h₂
  cases i with
  | inl v =>
    change v.val = u at h₁
    change ht K v.val = _ at h₂
    subst u
    exact Or.inl ⟨h₂.symm,he⟩
  | inr v =>
    change v.val = u at h₁
    change ht L v.val = _ at h₂
    rw [h₁,inter_comm] at h₂
    exact Or.inr ⟨h₂.symm,he⟩

theorem active_speed (hk : Window K) (hl : Window L) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u)
    (hr : (two hk hl hc).Regular x u) :
    (two hk hl hc).speed x = (active K L).indicator φ u := by
  rcases two_cases hk hl hc hr with ⟨h,he⟩|⟨_,he⟩
  · rw [he,indicator_of_mem h]
  by_cases h : u ∈ active K L
  · rw [indicator_of_mem h]
    have hh := hr.2.2.1
    rw [two_body,show ht (K ∩ L) u = ht K u from h] at hh
    exact le_antisymm (he.trans_le (hn u))
      (Test.intersection_le hk hl (Test.direction φ hc) (Test.zeroTest X) hr.2.1 hh)
  rw [indicator_of_notMem h,he]

theorem outward_speed (hk : Window K) (hl : Window L) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u)
    (hr : (two hk hl hc.neg).Regular x u) :
    (two hk hl hc.neg).speed x = (active K L \ active L K).indicator (-φ) u := by
  by_cases h : u ∈ active L K
  · rw [indicator_of_notMem (show u ∉ active K L \ active L K from fun hh => hh.2 h)]
    have hh := hr.2.2.1
    rw [two_body,inter_comm,show ht (L ∩ K) u = ht L u from h] at hh
    have hv : 0 ≤ (two hk hl hc.neg).speed x :=
      le_speed (A:=two hk hl hc.neg) (i:=Sum.inr
        (⟨u,mem_sphere_zero_iff_norm.mpr hr.2.1⟩ : Directions X)) (tight_eq.mpr hh)
    rcases two_cases hk hl hc.neg hr with ⟨_,he⟩ | ⟨_,he⟩
    · exact (he.trans_le (neg_nonpos.mpr (hn u))).antisymm hv
    exact he
  obtain ⟨ha,he⟩ := (two_cases hk hl hc.neg hr).resolve_right (fun hh => h hh.1)
  rw [indicator_of_mem (show u ∈ active K L \ active L K from ⟨ha,h⟩),he]

theorem zero_unchanged (hl : Window L) (t : ℝ) :
    ((Test.zeroTest X).cut hl).perturb t = L := by
  ext x
  rw [Test.cut_iff]
  have he := (Test.zeroTest X).body hl
  change (∀ u, ‖u‖ = 1 → ⟪u,x⟫ + t*0 ≤ ht L u) ↔ x ∈ L
  simp only [mul_zero,add_zero]
  constructor
  · intro h
    rw [← he]
    exact fun u => h u (mem_sphere_zero_iff_norm.mp u.property)
  exact fun h u _ => hl.le u h

theorem two_perturb (hk : Window K) (hl : Window L) (hc : Continuous φ) (t : ℝ) :
    (two hk hl hc).perturb t = ((Test.direction φ hc).cut hk).perturb t ∩ L := by
  rw [two,Test.intersection,combine_perturb,zero_unchanged]

end

end Equality

end Paper
end
