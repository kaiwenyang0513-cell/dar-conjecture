module

public import Paper.RegularizedLimit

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

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

/-! ## Choice of the two poles, independent of all the regularizations -/

structure Initial (R N : NormalChart X Y I) (K L : Set Y) : Prop where
  first : Window K
  second : Window L
  left : ∃ a, Padded K a
  right : ∃ b, Padded L b
  transverse : Transverse K L
  radial : rate K R.pole < rate L R.pole
  pole : gap K L N.pole < 0
  axes : R.e = N.e
  ambient : R.b = N.b

namespace Initial
variable (h : R.Initial N K L)
include h

omit [FiniteDimensional ℝ X] in
theorem compact : IsCompact (closure (R.contactDomain K L)) :=
  R.radial_compact h.first h.second h.radial

theorem positive (p : ℕ) (hx : x ∈ closure (R.contactDomain K L)) :
    0 < R.multiplier K L p x :=
  R.multiplier_pos h.first h.second h.transverse p (R.closure_ray h.first h.second hx)

omit [FiniteDimensional ℝ X]

theorem journey (hP : Limit P K) (hZ : Limit Z L)
    (hp : ∀ i, SmoothBody (P i)) (hz : ∀ i, SmoothBody (Z i)) :
    ∀ᶠ i in atTop, ∀ t ∈ Ico (0:ℝ) 1, R.Journey N (P i) (Z i) t := by
  have hr := (hP.gauge (tendsto_const_nhds (x:=R.pole))).eventually_lt
    (hZ.gauge tendsto_const_nhds) h.radial
  have he := (hZ.height (w:=fun _ => N.pole) (fun _ => N.pole_unit) tendsto_const_nhds).sub
    (hP.height (w:=fun _ => N.pole) (fun _ => N.pole_unit) tendsto_const_nhds)
  filter_upwards [hr,hP.transverse hZ h.transverse,he.eventually (gt_mem_nhds h.pole)]
    with i hi ht hu
  exact fun t hs => ⟨⟨hp i,hz i,hP.each i,hZ.each i,ht⟩,hs,hi,le_of_lt hu,h.axes,h.ambient⟩

theorem multiplier_limit (hP : Limit P K) (hZ : Limit Z L) (hx : Tendsto q atTop (𝓝 x))
    (p : ℕ) :
    Tendsto (fun i => R.multiplier (P i) (Z i) p (q i)) atTop (𝓝 (R.multiplier K L p x)) := by
  obtain ⟨a,ha⟩ := h.left
  have hu := (R.smooth.continuous.tendsto x).comp hx
  have hn := hP.normal ha hu (fun i => R.ne_zero _) (R.ne_zero x)
  have h₀ := hP.height (fun i => R.normal_unit (hP.each i) (q i)) hn
  have h₁ := hZ.height (fun i => R.normal_unit (hP.each i) (q i)) hn
  have hh := ht_pos h.first (Gauge.normal_ne h.first (R.ne_zero x))
  have hg := h₁.sub h₀
  have hr := (hP.gauge hu).inv₀ (rate_pos h.first (R.ne_zero x)).ne'
  have hc := ((R.spherical_continuous.tendsto x).comp hx).mul (hr.pow (Fintype.card I+1))
  have hm := (hr.mul h₀).inv₀ (R.factor_pos h.first x).ne'
  exact (hm.pow p).mul ((hg.pow (p+1)).mul (hc.div h₀ hh.ne'))

end Initial

end NormalChart
end Paper
end
