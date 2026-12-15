module

public import Paper.PeriodLifts

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality
variable (N : NormalChart X Y I)

open DeRham
variable {R N} {S : Set X} {P : Current X p} {α β : Smooth X p}

open Bochner.Minimum
variable {Q : Periods X p}

namespace Journey
variable (h : R.Journey N K L t)
include h

/-! ## The common normal trial, for every degree -/

variable [MeasurableSpace X] [BorelSpace X]

theorem same_zero {α : Smooth X 0}
    (ha : ClosedOn α (R.contactDomain (blend K L 0) L)) :
    N.energy K L volume 0 (pull (h.maps h.finish).back (h.maps h.finish).backward α) =
      N.energy K L volume 0 (pull (h.maps h.start).back (h.maps h.start).backward α) := by
  refine setIntegral_congr_fun (h.pair.domain_open N 0).measurableSet fun x hx => ?_
  rw [energyDensity,energyDensity,h.zero_lifts ha hx h.finish]

theorem choose_trial [Nonempty I] (hp : p ≤ Fintype.card I)
    (hq : Q.supported S) (hs : IsCompact S) (hi : S ⊆ R.contactDomain (blend K L t) L)
    (ha : Q.represents (R.contactDomain (blend K L 0) L) α) (hr : 0 < r) :
    ∃ β, (h.tests Q).represents (N.domain K L t) β ∧ ∀ s ∈ Icc 0 t,
      N.energy K L volume s β ≤ ((1-s)/(1-t))^(Fintype.card I-p) *
        (N.energy K L volume 0 (pull (h.maps h.start).back (h.maps h.start).backward α) + r) := by
  have h₀ := h.initial_lift hq hi ha
  have h₁ := h.final_lift hq hs hi ha
  cases p with
  | succ k =>
    exact h.pair.upper_positive h.time h.pole (Nat.succ_pos _) (Nat.add_sub_of_le hp)
      (h.tests_inside hq hs hi) ⟨_,h₁⟩ h₀ hr volume
  | zero =>
    obtain ⟨c,hc⟩ := h.pair.upper_zero h.time h.pole h₁.1 volume
    refine ⟨_,Carried.constant h₁ c,fun s hs => (hc s hs).trans ?_⟩
    rw [h.same_zero ha.1,Nat.sub_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.le)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr (hs.2.trans h.time.2.le))
        (sub_nonneg.mpr h.time.2.le)) _)

theorem upper [Nonempty I] (hp : p ≤ Fintype.card I)
    (hq : Q.supported S) (hs : IsCompact S) (hi : S ⊆ R.contactDomain (blend K L t) L)
    (ha : Q.represents (R.contactDomain K L) α) (hr : 0 < r) :
    ∃ β : Smooth X p, ClosedOn β (N.domain K L t) ∧
      (∀ s : Icc 0 t, Q.represents (R.contactDomain (blend K L s.val) L)
        (pull (h.maps s).out (h.maps s).forward β)) ∧
      ∀ s ∈ Icc 0 t, ENNReal.ofReal (N.energy K L volume s β) ≤
        ENNReal.ofReal (((1-s)/(1-t))^(Fintype.card I-p)) *
          (R.radialEnergy K L K (R.field α) + ENNReal.ofReal r) := by
  have he := blend_zero K h.pair.second.ne
  obtain ⟨β,hb,hβ⟩ := h.choose_trial hp hq hs hi (α:=α) (by rwa [he]) hr
  refine ⟨β,hb.1,h.lifted_period hq hs hi hb,fun s hs =>
    (ENNReal.ofReal_le_ofReal (hβ s hs)).trans ?_⟩
  have hn := (h.pair.energy_integral ⟨le_rfl,zero_lt_one⟩ h.pole
    (pull (h.maps h.start).back (h.maps h.start).backward α) volume).1
  have hu : ENNReal.ofReal (N.energy K L volume 0
      (pull (h.maps h.start).back (h.maps h.start).backward α)) =
      R.radialEnergy K L (blend K L 0) (R.field α) := (h.maps h.start).energy_normal α
  rw [ENNReal.ofReal_mul (pow_nonneg (div_nonneg (sub_nonneg.mpr
    (hs.2.trans h.time.2.le)) (sub_nonneg.mpr h.time.2.le)) _),
    ENNReal.ofReal_add hn hr.le,hu,he]

end Journey

end NormalChart
end Paper
end
