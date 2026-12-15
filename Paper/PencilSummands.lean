module

public import Paper.PowerLaw
public import Paper.EqualitySummands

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

/-! ## Every pair of distinct parameters gives equality and mutual summands -/

open ConvexVol.Pencil

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem summand_difference (hk : Represents K f) (hl : Represents L g) (h : Summand K L) :
    subadd (fun u => f u - g u) := by
  obtain ⟨C,_,_,_,he⟩ := h
  have hu (u : X) (c : X) (hc : c ∈ C) : ⟪u,c⟫ ≤ f u - g u := by
    obtain ⟨y,hy,hy'⟩ := hl.attains u
    have h₀ := hk.upper u (y+c) (he.symm ▸ add_mem_add hy hc)
    rw [inner_add_right,hy'] at h₀
    linarith
  intro u v
  obtain ⟨x,hx,he'⟩ := hk.attains (u+v)
  rw [he] at hx
  obtain ⟨y,hy,c,hc,rfl⟩ := hx
  have hb := hl.upper (u+v) y hy
  rw [inner_add_right,inner_add_left u v c] at he'
  linarith only [he',hb,hu u c hc,hu v c hc]

def Power (A : Pencil X) (k : ℝ) := ∀ t, A.Good t → A.mass t = A.mass 1*t^k

variable {k : ℝ}

theorem Power.equality (hw : A.Power k) (h : 1 ∈ interior A.domain)
    (ha : A.Good a) (hb : A.Good b) (hab : a < b) :
    ∃ q ∈ Ioo (0:ℝ) 1, Pair (1+q) (A.body a) (q • A.body b) := by
  let q := sqrt (a/b)
  have hq : q ∈ Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr (div_pos ha.1 hb.1),(sqrt_lt_sqrt (div_pos ha.1 hb.1).le ((div_lt_one hb.1).mpr hab)).trans_eq sqrt_one⟩
  let z := q*b
  have h₁ : a = q*z := by
    unfold z
    rw [← mul_assoc,← sq,show q^2 = a/b from sq_sqrt (div_pos ha.1 hb.1).le,
      div_mul_cancel₀ _ hb.1.ne']
  have hz := middle ha hb hq h₁ rfl
  refine ⟨q,hq,(geometric_equation h ha hb hq h₁ rfl).mpr ?_⟩
  have he : a*b = z*z := by rw [h₁]; unfold z; ring
  rw [hw a ha,hw b hb,hw z hz,mul_mul_mul_comm,← mul_rpow ha.1.le hb.1.le,
    he,mul_rpow hz.1.le hz.1.le]
  ring

variable [Nontrivial X]

theorem Power.differences (hw : A.Power k) (H : TheoremB) (h : 1 ∈ interior A.domain)
    (ha : A.Good a) (hb : A.Good b) (hab : a < b) :
    (∃ p : ℝ, 0 < p ∧ subadd (fun u => A.line a u - p*A.line b u)) ∧
    (∃ p : ℝ, 0 < p ∧ subadd (fun u => A.line b u - p*A.line a u)) := by
  obtain ⟨q,hq,he⟩ := hw.equality h ha hb hab
  obtain ⟨⟨p,hp,h₁⟩,⟨r,hr,h₂⟩⟩ := he.summands H
  constructor
  · rw [smul_smul] at h₁
    have hpq := mul_pos hp hq.1
    exact ⟨p*q,hpq,summand_difference ha.rep (hb.rep.scale hpq.le) h₁⟩
  have hd := summand_difference (hb.rep.scale hq.1.le) (ha.rep.scale hr.le) h₂
  refine ⟨r/q,div_pos hr hq.1,fun u v => ?_⟩
  have hh := hd u v
  have hq' := hq.1
  field_simp
  linarith only [hh]

end Pencil

end Equality

end Paper
end
