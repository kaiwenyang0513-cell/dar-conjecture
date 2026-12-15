module

public import Paper.PencilSummands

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

open ConvexVol.Pencil
namespace Pencil
variable {A : Pencil X} {a b z q : ℝ} {x u : X}

/-! ## A finite positive endpoint allows extrapolation -/

open ConvexVol.Pencil
variable {k p : ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem beyond (ht : A.Good t) (hp : 0 < p)
    (hd : subadd (fun u => A.line t u - p*A.line 1 u)) :
    ∃ η : ℝ, 0 < η ∧ A.Good (t+η*(t-1)) := by
  have hc : ContinuousAt (fun η : ℝ => t+η*(t-1)) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hh : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < t+η*(t-1) :=
    mem_nhdsWithin_of_mem_nhds (hc.eventually (lt_mem_nhds (by simpa using ht.1)))
  have hq : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η ≤ p :=
    (show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp))
  obtain ⟨η,he,hh'⟩ := (hq.and hh).exists
  refine ⟨η,he.1,hh',fun u v => ?_⟩
  have h₁ := hd u v
  have h₂ := mul_le_mul_of_nonneg_left (ht.2 u v) he.1.le
  have h₃ := mul_le_mul_of_nonneg_left (A.at_one.2 u v) (sub_nonneg.mpr he.2)
  simp only [line] at h₁ h₂ h₃ ⊢
  linear_combination h₁+h₂+h₃

variable [Nontrivial X]

theorem Power.domain_open (hw : A.Power k) (H : TheoremB) (h : 1 ∈ interior A.domain) :
    IsOpen A.domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  apply mem_interior_iff_mem_nhds.mp
  rcases lt_trichotomy t 1 with hlt|rfl|hlt
  · obtain ⟨p,hp,h₁⟩ := (hw.differences H h ht A.at_one hlt).1
    obtain ⟨η,hη,h₂⟩ := beyond ht hp h₁
    exact between h₂ A.at_one (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hη
      (sub_neg.mpr hlt))) hlt
  · exact h
  obtain ⟨p,hp,h₁⟩ := (hw.differences H h A.at_one ht hlt).2
  obtain ⟨η,hη,h₂⟩ := beyond ht hp h₁
  exact between A.at_one h₂ hlt (lt_add_of_pos_right _ (mul_pos hη (sub_pos.mpr hlt)))

theorem Power.all (hw : A.Power k) (H : TheoremB) (h : 1 ∈ interior A.domain)
    (ht : 0 < t) : A.Good t := by
  have hd : Disjoint A.domain {s | subadd (A.line s)}ᶜ :=
    disjoint_left.mpr fun _ hs h' => h' (show A.Good _ from hs).2
  have hu : Ioi (0:ℝ) ⊆ A.domain ∪ {s | subadd (A.line s)}ᶜ := by
    intro s hs
    by_cases h' : subadd (A.line s)
    · exact .inl ⟨hs,h'⟩
    exact .inr h'
  have hc := isPreconnected_Ioi.subset_left_of_subset_union (hw.domain_open H h)
    (relatively_closed A).isOpen_compl hd hu ⟨1,zero_lt_one,A.at_one⟩
  exact hc ht

theorem full_power (H : TheoremB) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : A.Good r) (hb : A.Good r⁻¹) (hp : Pair (1+r) (A.body r) (r • A.body r⁻¹)) :
    ∃ k : ℝ, ∀ t : ℝ, 0 < t → A.Good t ∧ A.mass t = A.mass 1*t^k := by
  obtain ⟨k,hk⟩ := power_law H hr ha hb hp
  refine ⟨k,fun t ht => ?_⟩
  have hg := Power.all (A:=A) (k:=k) hk H (around ha hb hr.2) ht
  exact ⟨hg,hk t hg⟩

end Pencil

end Equality

end Paper
end
