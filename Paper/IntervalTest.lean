module

public import Paper.Thin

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

open WithLp

/-! ## Integrating the old tilt against the shortened intervals -/

theorem under_roof (hd : IsCompact D) {w : X → ℝ} (hw : Continuous w)
    {g : X → ℝ} (hg : ∀ x ∈ D, 0 ≤ g x)
    (hc : IsCompact {p : Tower X | p.fst ∈ D ∧ |p.snd| ≤ g p.fst}) :
    (∫ p in {p : Tower X | p.fst ∈ D ∧ |p.snd| ≤ g p.fst}, w p.fst) =
      ∫ x in D, 2*g x*w x := by
  let B := {p : Tower X | p.fst ∈ D ∧ |p.snd| ≤ g p.fst}
  let a := fun p : Tower X => w p.fst
  have hi : IntegrableOn a B volume :=
    (hw.comp (fstL 2 ℝ X ℝ).continuous).continuousOn.integrableOn_compact hc
  let F := B.indicator a
  have ht : Integrable F volume := hi.integrable_indicator hc.measurableSet
  let e := MeasurableEquiv.toLp 2 (X × ℝ)
  have hp : MeasurePreserving e ((volume : Measure X).prod volume) volume :=
    volume_preserving_toLp X ℝ
  have he (x : X) : (∫ z : ℝ, F (e (x,z))) = D.indicator (fun y => 2*g y*w y) x := by
    by_cases hx : x ∈ D
    · have h₁ : (fun z : ℝ => F (e (x,z))) =
          (Icc (-g x) (g x)).indicator (fun _ => w x) := by
        ext z
        have h₂ : e (x,z) ∈ B ↔ z ∈ Icc (-g x) (g x) := by
          change (x ∈ D ∧ |z| ≤ g x) ↔ _
          simp only [hx,true_and,abs_le,mem_Icc]
        by_cases h : z ∈ Icc (-g x) (g x)
        · exact (indicator_of_mem (h₂.mpr h) a).trans (indicator_of_mem h (fun _ => w x)).symm
        exact (indicator_of_notMem (mt h₂.mp h) a).trans (indicator_of_notMem h _).symm
      rw [h₁,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
        volume_real_Icc,max_eq_left (by linarith [hg x hx]),indicator_of_mem hx]
      ring
    rw [indicator_of_notMem hx]
    have h₁ (z : ℝ) : F (e (x,z)) = 0 :=
      indicator_of_notMem (show e (x,z) ∉ B from fun h => hx h.1) _
    simp_rw [h₁,integral_zero]
  change (∫ p in B, a p) = _
  rw [← integral_indicator hc.measurableSet,← hp.integral_comp' F,
    integral_prod (fun z => F (e z)) ((hp.integrable_comp_emb e.measurableEmbedding).mpr ht)]
  simp_rw [he,integral_indicator hd.measurableSet]

theorem thin_mass (hd : Window D) (hr : 0 < r) (hc : Continuous f)
    (hg : ∀ x ∈ D, t*f x ≤ 1) (hi : IsCompact (thin D r f t)) :
    Tilt.mass volume (thin D r f t) (tilt volume (block D r)) =
      psi volume (block D r) - t*(2*r*wtIntegral volume D (tilt volume D) f) := by
  let a := tilt volume D
  have he (p : Tower X) : exp ⟪tilt volume (block D r),p⟫ = weight a p.fst := by
    rw [block_tilt hd hr,prod_inner_apply]
    change exp (⟪a,p.fst⟫ + ⟪(0:ℝ),p.snd⟫) = _
    rw [inner_zero_left,add_zero];rfl
  have hg' (x) (hx : x ∈ D) : 0 ≤ r*(1-t*f x) := mul_nonneg hr.le (sub_nonneg.mpr (hg x hx))
  have hi' := wt_int volume hd.compact a hc
  have hi₀ : IntegrableOn (weight a) D volume :=
    (weight_cont a).continuousOn.integrableOn_compact hd.compact
  simp only [Tilt.mass,he,thin]
  rw [under_roof hd.compact (weight_cont a) hg' hi,block_psi hd hr]
  have hp : (∫ x in D, weight a x) = psi volume D := (best_tilt volume hd).best
  have h (x) : 2*(r*(1-t*f x))*weight a x =
      weight a x*(2*r) - t*(2*r*(weight a x*f x)) := by ring
  simp_rw [h]
  rw [integral_sub (hi₀.integrable.mul_const _) ((hi'.const_mul _).const_mul _),
    integral_mul_const,hp,integral_const_mul,integral_const_mul]
  rfl

end Equality

end Paper
end
