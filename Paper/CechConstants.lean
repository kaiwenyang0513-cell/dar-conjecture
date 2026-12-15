module

public import Paper.NerveCurrents
public import Paper.CechDifferentiation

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

namespace Nerve
variable {I E F G : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {s t : Finset I} {i j : I} {p n : ℕ}

open Metric
variable [Nonempty I] {N : ℕ} [NeZero N] {U : Rotation X N} {x y : X} {r : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

namespace Caps
variable (A : Caps X I)

open DeRham
open scoped ContDiff
variable {W : Set X} {a : Finset I → Smooth X k}
    {T : Finset I → Current X k}

/-! ## Turning the same incidence vector into a cocycle and a dual cycle -/

omit [FiniteDimensional ℝ X]

def constants (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ℝ →ₗ[ℝ] Smooth X 0 := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (DeRham.one X)

def atoms (f : Finset I → ℝ) (s : Finset I) : Current X 0 :=
  f s • Current.point (A.node s)

variable {f : Finset I → ℝ}

omit [Fintype I] [LinearOrder I] [Nonempty I] in
theorem closed_constants (c : ℝ) : exterior (constants X c) = 0 := by
  change exterior (c • DeRham.one X) = 0
  rw [map_smul,DeRham.one,exterior_const,smul_zero]

theorem start (h : A.complex.Witness p f) (W : Set X) :
    A.LocalCycle W (fun s => constants X (f s)) := by
  intro s x _ hx
  rw [← map_up (E:=ℝ) (F:=Smooth X 0) (constants X),h.cocycle s ⟨x,hx⟩,map_zero]
  rfl

theorem supported (h : A.complex.Witness p f) : A.Supported (p+1) (A.atoms f) := by
  have hz (s) (he : f s = 0) : A.atoms f s = 0 := by rw [atoms,he,zero_smul]
  constructor
  · exact fun s hs => hz s (h.degree _ hs)
  · exact fun s hs => hz s (h.carried _ hs)
  · intro s
    by_cases hn : f s = 0
    · rw [hz s hn];exact Current.zero _
    have hs : s ∈ A.complex.faces := Classical.byContradiction fun hs => hn (h.carried _ hs)
    have he : s.card = p+1 := Classical.byContradiction fun he => hn (h.degree _ he)
    exact (Current.point_bound (A.node_cell hs (Finset.card_pos.mp (by omega)))).smul _
  intro s
  have he (t) : pairing X 0 (DeRham.one X) (A.atoms f t) = f t := by
    change (f t • Current.point (A.node t)) (DeRham.one X) = f t
    rw [LinearMap.smul_apply,Current.point_one,smul_eq_mul,mul_one]
  change pairing X 0 (DeRham.one X) (lower (A.atoms f) s) = 0
  rw [map_lower]
  simp_rw [he]
  exact h.cycle s

theorem pair_pos (h : A.complex.Witness p f) :
    0 < ∑ s, A.atoms f s (constants X (f s)) := by
  have he (s) : A.atoms f s (constants X (f s)) = (f s)^2 := by
    change (f s • Current.point (A.node s)) (f s • DeRham.one X) = _
    rw [LinearMap.smul_apply,map_smul,Current.point_one,smul_eq_mul,smul_eq_mul,mul_one,sq]
  simp_rw [he]
  exact h.nonzero_sum

end Caps

end Nerve

end Paper
end
