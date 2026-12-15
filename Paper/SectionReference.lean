module

public import Paper.SectionPolynomial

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open Homogeneous
variable {n : ℕ} [NeZero n] {U : Set (Fin n → ℝ)}

/-! ## Common reference measure on a bounded Borel set of slopes -/

def reference (P : Fin n → Set X) (O : Set Y) := (H.measure (∑ i, P i)).restrict O

variable {H b} {P : Fin n → Set X}

theorem dominated (b : OrthonormalBasis I ℝ Y) (hd : ∀ i, Rounded (P i)) (ht : Rounded (∑ i, P i))
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hs : Rounded (∑ i, a i • P i))
    (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (hz : H.measure (∑ i, P i) O = 0) : H.measure (∑ i, a i • P i) O = 0 := by
  obtain ⟨C,hC,he⟩ := Polynomial.strict H b (H.polynomial b) P hd O ho hO 0 (Nat.zero_le _)
  have he' : value C 1 = 0 := by
    rw [he (show (1:Fin n → ℝ) ∈ strictly _ from fun _ => zero_lt_one)]
    simp only [Pi.one_apply,one_smul]
    ext i j
    rw [H.zero b ht ho,hz,ENNReal.toReal_zero,Matrix.zero_apply]
  have hh := zero_coefficients hC he' a
  rw [he ha] at hh
  dsimp only at hh
  let i : Idx I 0 := ⟨∅,rfl⟩
  have hr : (H.measure (∑ i, a i • P i) O).toReal = 0 := by
    rw [← H.zero b hs ho i i,hh,Matrix.zero_apply]
  let : IsFiniteMeasure (H.measure (∑ i, a i • P i)) := H.finite hs.toSolid
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),hr,ENNReal.ofReal_zero]

theorem coefficients (hd : ∀ i, Rounded (P i)) (ht : Rounded (∑ i, P i))
    (hs : ∀ a : Positive (Fin n), Rounded (∑ i, a.val i • P i))
    (ho : MeasurableSet O) (hO : Bornology.IsBounded O) (hp : p ≤ Fintype.card I) :
    Nonempty (Coefficients (H.reference P O) O (Fintype.card I-p) (strictly (Fin n))
      (fun a => H.sectionMatrix b (∑ i, a i • P i) p)) := by
  let : IsFiniteMeasure (H.measure (∑ i, P i)) := H.finite ht.toSolid
  let : IsFiniteMeasure (H.reference P O) := by unfold reference; infer_instance
  refine Coefficients.extract (U:=strictly (Fin n)) (fun a => a.property)
    (fun T ht hm => Polynomial.strict H b (H.polynomial b) P hd T hm (hO.subset ht) p hp) ?_
  intro a
  apply H.field_of_ac b (hs a) ho hO
  intro T hT hm hz
  rw [reference,Measure.restrict_apply hm,inter_eq_left.mpr hT] at hz
  exact dominated (b:=b) hd ht a.property (hs a) hm (hO.subset hT) hz

end Upper

end Sections
end Paper
end
