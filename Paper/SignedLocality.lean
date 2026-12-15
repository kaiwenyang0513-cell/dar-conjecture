module

public import Paper.SectionPencil
public import Paper.SectionReference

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

/-! ## Formula (loc), including the closed projected face

The projected supporting faces are compared after adding a large
positive multiple of the sum of the basis bodies. Taking the constant
term then recovers the original section at signed coordinates. -/

omit [NeZero n] in
theorem signed_field (hp : p ≤ Fintype.card I)
    {P : Fin n → Set X} (ht : Rounded (∑ i, P i))
    (hs : ∀ a : Positive (Fin n), Rounded (∑ i, a.val i • P i))
    {ν : Measure Y} {V : Set Y}
    (C : Coefficients ν O (Fintype.card I-p) (strictly (Fin n))
      (fun a => H.sectionMatrix b (∑ i, a i • P i) p))
    (hV : V ⊆ O) (hO : Bornology.IsBounded O) (hd : Rounded D)
    {v : Fin n → ℝ} (hv : ∀ᶠ t : ℝ in atTop, ∀ i, 0 < v i+t)
    (he : ∀ᶠ t : ℝ in atTop, ∀ w ∈ V, face (D + t • (∑ i, P i)) (H.direction w) =
        face (∑ i, (v i+t) • P i) (H.direction w)) :
    Field ν V (H.sectionMatrix b D p) (fun z => C.atLabel z v) := by
  apply (C.all v).restrict hV
  intro T hT hm
  have hS := hT.trans hV
  have hb := hO.subset hS
  obtain ⟨A,ha,hA⟩ := H.pencil b hd ht hm hb hp
  rw [← ha]
  apply constant_matrix A _ _ secondVec _ 1
  filter_upwards [eventually_gt_atTop (0:ℝ),hv,he] with t h₁ h₂ h₃
  have hh : v + t • 1 = fun i => v i+t := by ext i; simp
  rw [hA t h₁.le,hh,C.eq T hS hm _ h₂]
  exact H.locality b (hd.add (ht.smul h₁)) (hs ⟨_,h₂⟩) hm
    (fun w hw => congrArg (H.F.proj '' ·) (h₃ w (hT hw))) _

end Upper

end Sections
end Paper
end
