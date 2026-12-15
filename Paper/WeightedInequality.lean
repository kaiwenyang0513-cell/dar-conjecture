module

public import Paper.CommonDescent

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

open NormalChart DeRham Bochner.Minimum Coordinate

/-! ## Theorem B

Apply the smooth approximation to the nonzero class from the contact
domain. The same form supplies the spatial upper estimate and the
initial class, so the strict growth contradiction applies. -/

/-- Inequality (1.2) for all dimensions, with four independent minima. -/

theorem dar_B : TheoremB := by
  apply B_of_closed_forms
  intro m n _ _ U s A B H γ ε D hD p hp hc
  have hm : 1 ≤ m := by omega
  let : NeZero (m-1) := ⟨by omega⟩
  have hY : finrank ℝ (Rn m) = m := finrank_euclideanSpace_fin
  obtain ⟨hk,hl⟩ := (hD.bodies H).windows
  obtain ⟨ha,hb⟩ := hD.padded H
  obtain ⟨e,R,N,hg⟩ := charts hY hm hk hl ha hb hD.transverse (hD.signs H).2
  obtain ⟨Q,S,h₀,hs⟩ := hg.prepare hc
  have hp' : p < Fintype.card (Fin (m-1)) := by simpa using hp
  have hw : Window (primeLeft A D s ε) :=
    H.windows.1.add (hD.shape.smul (mul_pos (sub_pos.mpr H.exponent.1) hD.small))
  have hγ := zero_lt_one.trans hD.dilation
  obtain ⟨G⟩ := generators H hD
  filter_upwards [hs.smooth_sequence hp'.le,Sweep.short hk hl hD.transverse] with T ht hsep
  obtain ⟨ht,P,Z,β,hu⟩ := ht
  have h : R.Approx N (γ • primeLeft A D s ε) (secondBody B D ε) Q T h₀ P Z β :=
    ⟨hg,ht,hsep,hu⟩
  obtain ⟨α,hα⟩ := h.descends (EuclideanSpace.basisFun (Fin m) ℝ) G hγ
  exact hs.conclude hw hγ ht.2 (by rw [Fintype.card_fin,hY]) hα

end Paper
end
