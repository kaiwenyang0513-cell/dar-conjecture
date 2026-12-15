module

public import Paper.Chord
public import Paper.AnalyticMinimum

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

/-! ## Continuation of the power law to the full admissible interval -/

open ConvexVol.Volumes

variable [Nontrivial X]

theorem blend_analytic (hk : Window K) (hl : Window L) (ht : t ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun p => psi volume (blend K L p)) t := by
  refine Moments.minimum_analytic volume (A:=blend K L) ?_ ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact blend_window hk hl (Ioo_subset_Icc_self hs)
  intro v
  simpa only [mix_as_sum,blend] using
    Moments.joint volume (Moments.shape hk) (Moments.shape hl) ht v

theorem analytic (ht : t ∈ interior A.domain) : AnalyticAt ℝ A.mass t := by
  obtain ⟨l,u,htu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨a,h₁,h₂⟩ := exists_between htu.1
  obtain ⟨b,h₃,h₄⟩ := exists_between htu.2
  have ha : A.Good a := hs ⟨h₁,h₂.trans htu.2⟩
  have hb : A.Good b := hs ⟨htu.1.trans h₃,h₄⟩
  have hab := sub_pos.mpr (h₂.trans h₃)
  let f : ℝ → ℝ := fun x => (x-a)/(b-a)
  have hf : AnalyticAt ℝ f t := (analyticAt_id.sub analyticAt_const).div_const
  have hi : f t ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr h₂) hab,(div_lt_one hab).mpr (sub_lt_sub_right h₃ _)⟩
  refine ((blend_analytic ha.window hb.window hi).comp hf).congr ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hi.1 hi.2)] with x hx
  have he : (1-f x)*a+f x*b = x := by
    unfold f
    field_simp
    ring
  have hh := segment ha hb (t:=f x) (Ioo_subset_Icc_self hx)
  rw [he] at hh
  exact congrArg (psi volume) hh.symm

omit [Nontrivial X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem domain_convex (A : Pencil X) : Convex ℝ A.domain :=
  convex_iff_ordConnected.mpr ⟨fun _ ha _ hb _ h => interval ha hb h⟩

theorem power_law (H : TheoremB) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : A.Good r) (hb : A.Good r⁻¹) (hp : Pair (1+r) (A.body r) (r • A.body r⁻¹)) :
    ∃ k : ℝ, ∀ t, A.Good t → A.mass t = A.mass 1*t^k := by
  obtain ⟨k,hk⟩ := initial_power H hr ha hb hp
  let g : ℝ → ℝ := fun s => A.mass 1*s^k
  have hg (s : ℝ) (hs : A.Good s) : AnalyticAt ℝ g s := by
    have hl : AnalyticAt ℝ (fun u => log u) s := analyticAt_id.log hs.1
    have he : AnalyticAt ℝ (fun u => A.mass 1*exp (log u*k)) s :=
      analyticAt_const.mul (hl.mul analyticAt_const).rexp
    apply he.congr
    filter_upwards [lt_mem_nhds hs.1] with u hu
    exact congrArg (A.mass 1 * ·) (rpow_def_of_pos hu k).symm
  have h₁ := around ha hb hr.2
  have ha' : AnalyticOnNhd ℝ A.mass (interior A.domain) := fun _ hs => analytic hs
  have he := ha'.eqOn_of_preconnected_of_eventuallyEq
    (g:=g) (fun s hs => hg s (show s ∈ A.domain from interior_subset hs)) A.domain_convex.interior.isPreconnected h₁
    (by
      filter_upwards [Ioo_mem_nhds hr.2 ((one_lt_inv₀ hr.1).mpr hr.2)] with t ht
      exact hk t (Ioo_subset_Icc_self ht))
  have hh : EqOn A.mass g A.domain := he.of_subset_closure A.mass_cont
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt) interior_subset (by
      rw [A.domain_convex.closure_interior_eq_closure_of_nonempty_interior ⟨1,h₁⟩]
      exact subset_closure)
  exact ⟨k,fun _ ht => hh ht⟩

end Pencil

end Equality

end Paper
end
