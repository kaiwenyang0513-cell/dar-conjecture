module

public import Paper.ChartPeriods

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

/-! ## Moving an entire family of compact tests -/

namespace Carried
variable {f : X → X}

def push (Q : Periods X p) (hf : ContDiff ℝ ∞ f) : Periods X p where
  tests := (fun z : Current X p × ℝ => (Current.push f hf z.1,z.2)) '' Q.tests
  cycles := by
    rintro _ ⟨z,hz,rfl⟩
    exact (Q.cycles z hz).pushforward hf

theorem supported (hq : Q.supported S) (hs : IsCompact S) (hf : ContDiff ℝ ∞ f) :
    (push Q hf).supported (f '' S) := by
  rintro _ ⟨z,hz,rfl⟩
  exact (hq z hz).pushforward hs hf

omit [FiniteDimensional ℝ X] in
theorem constant {Q : Periods X 0} {α : Smooth X 0}
    (ha : Q.represents U α) (c : ℝ) : Q.represents U (α+c • one X) := by
  constructor
  · intro x hx
    have he : exterior (one X) = 0 := exterior_const _
    rw [map_add,map_smul,he,smul_zero,add_zero,ha.1 x hx]
  intro z hz
  have h : z.1 (one X) = 0 := Q.cycles z hz
  rw [map_add,map_smul,h,smul_zero,add_zero,ha.2 z hz]

end Carried

namespace Journey
namespace Coordinates
variable (C : Coordinates R N K L t)

theorem push_represents (hq : Q.supported S)
    (hi : S ⊆ R.contactDomain (blend K L t) L)
    (ha : Q.represents (R.contactDomain (blend K L t) L) α) :
    (Carried.push Q C.forward).represents (N.domain K L t) (pull C.back C.backward α) := by
  refine ⟨ha.1.pullback C.backward C.backward_maps,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change z.1 (pull C.out C.forward (pull C.back C.backward α)) = z.2
  rw [← pull_comp]
  refine ((hq z hz).congr ?_).trans (ha.2 z hz)
  exact fun x hx => pull_eq_id _ (((R.contact_open C.inside.charts.window L).eventually_mem
    (hi hx)).mono fun _ h => C.inverse h) _

theorem pull_field (β : Smooth X p) :
    EqOn (R.transport N (blend K L t) β) (R.field (pull C.out C.forward β))
      (R.contactDomain (blend K L t) L) := by
  intro x hx
  have he := C.toNormal x (subset_closure hx)
  rw [field,pull_apply,Bochner.coefficients_pull R.e.toBasis N.e.toBasis,
    he.self_of_nhds,he.fderiv_eq]
  rfl

theorem inverse_pull (α : Smooth X p) :
    EqOn (R.transport N (blend K L t) (pull C.back C.backward α)) (R.field α)
      (R.contactDomain (blend K L t) L) := by
  intro x hx
  rw [C.pull_field _ hx,← pull_comp,field,
    pull_eq_id (f:=C.back ∘ C.out) (C.backward.comp C.forward) (((R.contact_open C.inside.charts.window L).eventually_mem hx).mono
      fun _ h => C.inverse h)]
  rfl

theorem energy_normal (α : Smooth X p) [MeasurableSpace X] [BorelSpace X] :
    ENNReal.ofReal (N.energy K L volume t (pull C.back C.backward α)) =
      R.radialEnergy K L (blend K L t) (R.field α) :=
  C.inside.charts.reverse_energy C.inside.axes C.inside.ambient _ _ (C.inverse_pull α)

end Coordinates
end Journey

end NormalChart
end Paper
end
