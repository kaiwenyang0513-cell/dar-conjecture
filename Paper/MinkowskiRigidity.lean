module

public import Paper.MidpointRigidity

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

/-! ## Uniqueness up to translation in the volume maximization problem -/

open Cuts

theorem maximum_volume (hk : Window K) (hl : Solid L)
    (hw : work (marginal K) L ≤ work (marginal K) K) :
    volume.real L ≤ volume.real K := by
  let c := (d:ℝ) * root d (volume.real K) ^ (d-1)
  have hn : 0 < d := Module.finrank_pos
  have hc : 0 < c := mul_pos (by positivity) (pow_pos (root_pos _ (hk.pos volume)) _)
  have he : work (marginal K) K = c * root d (volume.real K) := by
    unfold c
    rw [work_self hk,mul_assoc,← pow_succ,Nat.sub_add_cancel hn,root_pow hn.ne' measureReal_nonneg]
  have hh := le_of_mul_le_mul_left ((minkowski hk hl).trans (hw.trans_eq he)) hc
  exact le_of_not_gt (fun h => (not_lt.mpr hh) (root_strict hn.ne' measureReal_nonneg h))

theorem midpoint_case (hk : Window K) (hl : Solid L)
    (hw : work (marginal K) L ≤ work (marginal K) K)
    (hv : volume.real K = volume.real L) :
    MidCase K L ((1/2:ℝ) • K + (1/2:ℝ) • L) := by
  let t := (1/2:ℝ)
  have ht : 0 < t := by norm_num [t]
  have hh := ((represents_solid hk.toSolid).scale ht.le).sum ((represents_solid hl).scale ht.le)
  obtain ⟨x,hx⟩ := hl.ne
  have hd : Solid (t • K + t • L) := ⟨hh.compact,hh.convex,⟨_,interior_sum
    (hk.smul ht).zero (smul_mem_smul_set hx)⟩⟩
  refine ⟨hk.toSolid,hl,hd,hv,le_antisymm (maximum_volume hk hd ?_) ?_,fun _ hy _ hz =>
    add_mem_add (smul_mem_smul_set hy) (smul_mem_smul_set hz)⟩
  · change work (marginal K) (t • K + t • L) ≤ _
    rw [work,hh.height,integral_add (((on_sphere hk).int hk.continuous).const_mul _)
      (((on_sphere hk).int hl.continuous).const_mul _),integral_const_mul,integral_const_mul]
    change t * work (marginal K) K + t * work (marginal K) L ≤ _
    unfold t
    linarith only [hw]
  have hn := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  have hB := Brunn.compact_bm volume hn ht ht hk.compact hl.compact hk.ne hl.ne
  rw [image_mix,← hv,← add_mul,show t+t = 1 by norm_num [t],one_mul] at hB
  exact le_of_not_gt fun h => (not_lt.mpr hB) (root_strict hn measureReal_nonneg h)

theorem rigid (hk : Window K) (hl : Solid L)
    (hw : work (marginal K) L ≤ work (marginal K) K)
    (hv : volume.real K ≤ volume.real L) :
    volume.real L = volume.real K ∧ ∃ x : X, K = x +ᵥ L := by
  have he := (maximum_volume hk hl hw).antisymm hv
  exact ⟨he,(midpoint_case hk hl hw he.symm).rigid⟩

end Area

end Paper
end
