module

public import Paper.EqualEndpoints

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

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## The rescaled intersection equals the rescaled sum -/

def central (s : ℝ) (K L : Set X) := s⁻¹ • (K+L)

omit [Nontrivial X] in
theorem Pair.central_window (h : Pair s K L) : Window (central s K L) :=
  h.sum.smul (inv_pos.mpr (zero_lt_one.trans h.exponent.1))

omit [Nontrivial X] in
theorem Pair.central_sum (h : Pair s K L) : K+L = s • central s K L :=
  (smul_inv_smul₀ (zero_lt_one.trans h.exponent.1).ne' _).symm

theorem Pair.balance (h : Pair s K L) (b : TheoremB) :
    zroot (K ∩ L) = (s-1)*(zroot (K+L)-zroot (K ∩ L)) := by
  have hd := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  exact ((equality_iff hd (psi_pos volume h.inter) (psi_pos volume h.sum)
    (Tilt.mono h.left.compact inter_subset_left) (Tilt.mono h.right.compact inter_subset_right)
    h.exponent.1 (optimized b hd h.left h.right)).mp h.exact_value).2

theorem Pair.central_inter (h : Pair s K L) (b : TheoremB) :
    K ∩ L = (s-1) • central s K L := by
  let D := central s K L
  let J := (s-1)⁻¹ • (K ∩ L)
  have hr := h.parameter.1
  have hs := zero_lt_one.trans h.exponent.1
  have hj : Window J := h.inter.smul (inv_pos.mpr hr)
  have hi : K ∩ L = (s-1) • J := (smul_inv_smul₀ hr.ne' _).symm
  have he := h.balance b
  rw [hi,h.central_sum,zroot_scale J hr,zroot_scale D hs] at he
  have hz : zroot J = zroot D := by
    apply mul_left_cancel₀ (mul_pos hr hs).ne'
    linarith only [he]
  have hc := h.compare b
  rw [hi,h.central_sum,normal_scaled hj hr,normal_scaled h.central_window hs] at hc
  exact hi.trans (congrArg ((s-1) • ·) (coincide b hj h.central_window hc hz))

omit [Nontrivial X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem central_symm (s : ℝ) (K L : Set X) : central s L K = central s K L := by
  rw [central,central,add_comm]

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] in
theorem by_height (hk : Solid K) (hl : Solid L)
    (he : ∀ u, ht K u ≤ ht L u) : K ⊆ L := by
  intro x hx
  rw [(represents_solid hl).eq_window]
  exact fun u => (hk.le u hx).trans (he u)

theorem Pair.left_subset (h : Pair s K L) (b : TheoremB) : K ⊆ central s K L := by
  apply by_height h.left.toSolid h.central_window.toSolid
  intro u
  have h₁ := ht_mono h.inter.toSolid h.right.toSolid inter_subset_right u
  rw [h.central_inter b,Face.height_scale h.central_window.toSolid h.parameter.1.le] at h₁
  have h₂ := height_sum h.left.toSolid h.right.toSolid u
  rw [h.central_sum,Face.height_scale h.central_window.toSolid (zero_lt_one.trans h.exponent.1).le] at h₂
  linarith only [h₁,h₂]

end Equality

end Paper
end
