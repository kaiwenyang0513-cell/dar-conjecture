module

public import Paper.LogEstimate
public import Paper.EnergyDiff

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

open Compound
variable {I : Type*} [LinearOrder I] [Fintype I] {ρ : E → ℝ} {A : E → Matrix I I ℝ}

/-! ## The local hypotheses from the section polynomials (§§5–6)

The dimension m refers to the number of horizontal section coordinates.
The rank of the positive semidefinite Hessian may be smaller. -/

def weighted (ρ : E → ℝ) (A : E → Matrix I I ℝ) (ω : Idx I p → ℝ) (x : E) :=
  ρ x * energy (A x) ω

def logWeight (A : E → Matrix I I ℝ) (ω : Idx I p → ℝ) (x : E) :=
  log (energy (A x) ω)

def logMass (ρ : E → ℝ) (x : E) := log (ρ x)

/-- Local data for the matrix estimate. Only first differentiability is needed here. -/
structure Regular (S : Set E) (ρ : E → ℝ) (A : E → Matrix I I ℝ) : Prop where
  cone : Cone S
  positive : ∀ x ∈ S, 0 < ρ x
  mass_scale : ∀ x ∈ S, ∀ t : ℝ, 0 < t → ρ (t • x) = t^(Fintype.card I) * ρ x
  mass_diff : ∀ x ∈ S, DifferentiableAt ℝ ρ x
  semidefinite : ∀ x ∈ S, (A x).PosSemidef
  inverse_scale : ∀ x ∈ S, ∀ t : ℝ, 0 < t → A (t • x) = t⁻¹ • A x
  matrix_diff : ∀ x ∈ S, ∀ i j, DifferentiableAt ℝ (fun z => A z i j) x
  mixing : Mixing S A
  root : ∀ {j : ℕ}, j < Fintype.card I → ∀ η : Idx I j → ℝ, Simple η →
    ConcaveOn ℝ S (fun x => (weighted ρ A η x)^((Fintype.card I : ℝ)-j)⁻¹)
  top : ∀ η : Idx I (Fintype.card I) → ℝ,
    ∀ x ∈ S, ∀ y ∈ S, weighted ρ A η x = weighted ρ A η y

namespace Regular

variable (h : Regular S ρ A) {ω : Idx I p → ℝ}
include h

theorem mass_degree : LogScale S (Fintype.card I : ℝ) (logMass ρ) := by
  intro x hx a ha
  unfold logMass
  rw [h.mass_scale x hx a ha,log_mul (pow_pos ha _).ne' (h.positive x hx).ne',log_pow,add_comm]

theorem weight_degree (hx : X ∈ S) (hw : 0 < energy (A X) ω) :
    LogScale S (-(p:ℝ)) (logWeight A ω) := by
  rcases h.mixing.energy_dichotomy h.cone.isOpen h.cone.convex h.semidefinite ω with hz|⟨hp,_⟩
  · exact False.elim (hw.ne' (hz _ hx))
  intro x hx' a ha
  unfold logWeight
  rw [h.inverse_scale x hx' a ha,energy_scale,
    log_mul (pow_pos (inv_pos.mpr ha) _).ne' (hp x hx').ne',log_pow,log_inv]
  ring

theorem weight_pos (hx : X ∈ S) (hw : 0 < energy (A X) ω) :
    (∀ x ∈ S, 0 < energy (A x) ω) ∧ ConvexOn ℝ S (logWeight A ω) :=
  (h.mixing.energy_dichotomy h.cone.isOpen h.cone.convex h.semidefinite ω).resolve_left
    fun hz => hw.ne' (hz _ hx)

theorem weighted_log (hx : X ∈ S) (hw : 0 < energy (A X) ω) (hη : Simple ω) :
    ConcaveOn ℝ S (fun x => logMass ρ x + logWeight A ω x) := by
  have hp := (h.weight_pos hx hw).1
  have he (x) (hx : x ∈ S) :
      log (weighted ρ A ω x) = logMass ρ x + logWeight A ω x :=
    log_mul (h.positive x hx).ne' (hp x hx).ne'
  suffices ConcaveOn ℝ S (fun x => log (weighted ρ A ω x)) from
    this.congr fun x hx => he x hx
  rcases lt_trichotomy p (Fintype.card I) with hl|he|hl
  · exact log_of_root (sub_pos.mpr (Nat.cast_lt.mpr hl))
      (fun x hx => mul_pos (h.positive x hx) (hp x hx)) (h.root hl ω hη)
  · subst p
    exact (concaveOn_const (log (weighted ρ A ω X)) h.cone.convex).congr
      fun x hv => congrArg log (h.top ω _ hx _ hv)
  · exact False.elim (hw.ne' (above_rank hl _ _))

theorem dMass (hx : X ∈ S) : DifferentiableAt ℝ (logMass ρ) X :=
  (h.mass_diff X hx).log (h.positive X hx).ne'

theorem dWeight (hx : X ∈ S) (hw : 0 < energy (A X) ω) :
    DifferentiableAt ℝ (logWeight A ω) X := (energy_diff (h.matrix_diff X hx) ω).log hw.ne'

theorem dWeighted (hx : X ∈ S) (hw : 0 < energy (A X) ω) :
    HasFDerivAt (logMass (weighted ρ A ω))
      (fderiv ℝ (logMass ρ) X + fderiv ℝ (logWeight A ω) X) X := by
  apply ((h.dMass hx).hasFDerivAt.fun_add (h.dWeight hx hw).hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [h.cone.isOpen.mem_nhds hx] with x hx'
  exact log_mul (h.positive x hx').ne' ((h.weight_pos hx hw).1 x hx').ne'

end Regular

end SectionData
end Paper
end
