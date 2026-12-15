module

public import Paper.Supporting
public import Paper.Marginal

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

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## Log concavity of the marginal and interiority of zero -/

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem lift_cont : Continuous (lift N : X → Slots X N) :=
  (PiLp.continuous_toLp 2 (fun _ : ZMod N => X)).comp
    (continuous_pi fun _ => continuous_const.smul continuous_id)

theorem positive_iff (N : ℕ) [NeZero N] (hd : Window D) (y : X) :
    0 < q N D y ↔ 0 < area N D y := by
  rw [q,lt_div_iff₀ (pow_pos (psi_pos volume hd) _),zero_mul]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

theorem zero_interior (N : ℕ) [NeZero N] (hd : Window D) :
    (0:X) ∈ interior {y | 0 < q N D y} := by
  have h : ∀ᶠ y : X in 𝓝 0, lift N y ∈ interior (power N D) :=
    (lift_cont.tendsto _).eventually (isOpen_interior.mem_nhds
      (by rw [lift_zero];exact (power_window _ hd).zero))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h] with y hy
  apply (positive_iff N hd y).mpr
  have hz : (0:E X N) ∈ interior (slice N D y) := by
    have hc : Continuous (fun z : E X N => z.val+lift N y) :=
      continuous_subtype_val.add continuous_const
    exact mem_interior_iff_mem_nhds.mpr (hc.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (by simpa using hy)))
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume ⟨_,hz⟩).trans_le
    (measure_mono interior_subset)).ne' (compact_slice N hd.compact y).measure_lt_top.ne

theorem log_concave [Nontrivial X] (hN : 5 ≤ N) (hd : Window D) :
    ConcaveOn ℝ {y | 0 < q N D y} (fun y => Real.log (q N D y)) := by
  let n := Module.finrank ℝ (E X N)
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (ne_of_gt ((by decide : 0<3).trans_le (rank_large hN)))
  have hc := area_concave hN hd
  have h₀ := concave_log hc (fun _ h => root_pos _ h)
  let l := (scaleN N) • innerSL ℝ (tilt volume D)
  have ha := ((h₀.smul (Nat.cast_nonneg n)).add
    (l.toLinearMap.concaveOn hc.1)).add_const (-Real.log ((psi volume D)^N))
  simp_rw [positive_iff N hd]
  apply ha.congr
  intro y hy
  have hp : 0 < area N D y := hy
  change (n:ℝ) * Real.log (root n (area N D y)) + scaleN N * ⟪tilt volume D,y⟫ +
    -Real.log (psi volume D ^ N) = Real.log (q N D y)
  rw [q,Real.log_div (mul_pos hp (Real.exp_pos _)).ne' (pow_pos (psi_pos volume hd) _).ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,root,Real.log_rpow hp,
    mul_inv_cancel_left₀ hn,sub_eq_add_neg]

end SectionSpace

end Paper
end
