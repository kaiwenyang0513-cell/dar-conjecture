module

public import Paper.InitialInfimum
public import Paper.StereographicChart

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

/-! ## Radial and normal charts with a common choice of bases -/

open DeRham.SphereChart Submodule

def moved (R : NormalChart X Y I) (E : Y ≃ₗᵢ[ℝ] Y) : NormalChart X Y I where
  e := R.e
  b := R.b
  pole := E R.pole
  pole_unit := (E.norm_map _).trans R.pole_unit
  u := E ∘ R.u
  unit x := (E.norm_map _).trans (R.unit x)
  avoid x := E.injective.ne (R.avoid x)
  smooth := E.toContinuousLinearEquiv.contDiff.comp R.smooth
  proj := R.proj ∘ E.symm
  inverse x := by simp only [Function.comp_apply,E.symm_apply_apply,R.inverse]
  inverse_unit y hy hn := by
    have he : E.symm y ≠ R.pole := fun h => hn (by rw [← h,E.apply_symm_apply])
    rw [Function.comp_apply,Function.comp_apply,R.inverse_unit _ ((E.symm.norm_map _).trans hy)
      he,E.apply_symm_apply]
  proj_smooth y hy hn := by
    have he : E.symm y ≠ R.pole := fun h => hn (by rw [← h,E.apply_symm_apply])
    exact (R.proj_smooth _ ((E.symm.norm_map _).trans hy) he).comp y
      E.symm.toContinuousLinearEquiv.contDiff.contDiffAt

theorem charts {m : ℕ} (hY : finrank ℝ Y = m) (hm : 1 ≤ m)
    (hk : Window K) (hl : Window L) (ha : Padded K a) (hb : Padded L b)
    (ht' : Transverse K L) (hd : (radialDomain L K).Nonempty) :
    ∃ (e : Y) (R N : NormalChart (Plane e) Y (Fin (m-1))), R.Initial N K L := by
  obtain ⟨e,he,hr⟩ := hd
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have h₁ : finrank ℝ (Plane e) = m-1 := by
    have hh := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn] at hh
    unfold Plane
    omega
  let l := (stdOrthonormalBasis ℝ (Plane e)).reindex (Fin.castOrderIso h₁).toEquiv
  let d := (stdOrthonormalBasis ℝ Y).reindex
    (Fintype.equivOfCardEq (α:=Fin (finrank ℝ Y)) (β:=Option (Fin (m-1))) (by
      simp only [Fintype.card_fin,Fintype.card_option];omega))
  let R := stereographic he l d
  let n := Gauge.normal L e
  have hv : ‖n‖ = 1 := Gauge.unit hl hn
  let E := (ℝ ∙ (e - n))ᗮ.reflection
  have hE : E e = n := reflection_sub (he.trans hv.symm)
  have hi := ((Gauge.in_domain hl hk he).mp ⟨he,hr⟩).2
  have hp : Transverse L K := fun u hu => (ht' u hu).symm
  have hs : 0 < gap L K n := hp.positive hk.toSolid hv
    (Gauge.normal_spec hl hn).2 (interior_subset hi)
  refine ⟨e,R,R.moved E,hk,hl,⟨a,ha⟩,⟨b,hb⟩,ht',hr,?_,rfl,rfl⟩
  change gap K L (E e) < 0
  rw [hE,gap,sub_neg]
  exact sub_pos.mp hs

end NormalChart
end Paper
end
