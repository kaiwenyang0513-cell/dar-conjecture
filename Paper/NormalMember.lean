module

public import Paper.UniformPull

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

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## Closedness and periods of the finite trial by simultaneous smoothing -/

open scoped Bochner.MovingFrame

omit [Nonempty I] in
theorem Initial.normal_member (h : R.Initial N K L) (hP : Limit P K)
    (ha : ∀ i, Padded (P i) a) (hs : ∀ i, SmoothBody (P i))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => fderiv ℝ (R.normal (P i)) x) atTop
      (𝓝 (fderiv ℝ (R.normal K) x))) {ξ : Smooth Y p}
    (hr : ∀ᶠ i in atTop, Q.represents (R.contactDomain K L)
      (pull _ (R.normal_smooth (hP.each i) (hs i)) ξ)) :
    R.Member Q (R.contactDomain K L) (R.radialPull R.b K (ambientField R.b ξ)) := by
  obtain ⟨b,hb⟩ := h.left
  obtain ⟨C,hC⟩ := R.normal_lipschitz hP ha h.compact
  obtain ⟨B,hB,hB'⟩ := R.pull_bound R.b C p
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:Y) 1).exists_bound_of_continuousOn
    (ambient_cont R.b ξ).continuousOn
  obtain ⟨k,hk,hk'⟩ := exists_seq_forall_of_frequently (hr.and hC).frequently
  let F (i) := pull _ (R.normal_smooth (hP.each (k i)) (hs (k i))) ξ
  have he (i) : R.field (F i) = R.radialPull R.b (P (k i)) (ambientField R.b ξ) :=
    R.radial_smooth_field R.b (hP.each _) (hs _) _
  refine bounded_trials (g:=F) (C:=B*M) h.compact (R.contact_open h.first L)
    (R.radialPull_measurable R.b h.first hb (ambient_cont R.b ξ).measurable)
    (fun i => (hk' i).1) ?_ ?_
  · intro i x hx
    rw [he]
    have hD := norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset ((R.contact_open h.first L).mem_nhds hx) subset_closure) (hk' i).2
    exact (hB' _ hD _).trans (mul_le_mul_of_nonneg_left
      (hM _ (mem_sphere_zero_iff_norm.mpr (R.normal_unit (hP.each _) _))) hB.le)
  filter_upwards [ht] with x hx
  have hu := hP.normal hb (w:=fun _ => R.u x) tendsto_const_nhds
    (fun _ => R.ne_zero x) (R.ne_zero x)
  have hv := ((ambient_cont R.b ξ).tendsto _).comp hu
  have hh := ((continuous_pullVector (p:=p) R.e.toBasis R.b.toBasis).tendsto _).comp
    (hx.prodMk_nhds hv)
  refine (hh.comp hk).congr fun i => ?_
  rw [he]
  rfl

end NormalChart
end Paper
end
