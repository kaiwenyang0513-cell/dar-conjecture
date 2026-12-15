module

public import Paper.MatchedMaps

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {φ : E → ℝ}
    {u v w : E → ℝ} {δ ε α β A B C D H : ℝ} {n l : ℕ}

namespace Partition
variable (P : Partition μ J φ η m)

namespace Matching
variable {P} (R : Matching P F G f g u s)

/-! ## Disjoint receiving cells for the sum and the positive-time map -/

theorem sum_integral [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hj : IsOpen J) (hv : Patch (F+G) v) :
    IntegrableOn (P.glue (R.sumPull v)) J μ ∧
      ∫ x in J, P.glue (R.sumPull v) x ∂μ ≤ ∫ x in F+G, R.sumLabel v x ∂μ := by
  have hh : Patch (F+G) (R.sumLabel v) := hv.tilt _ _ _
  apply P.receive hh.open_set.measurableSet hj.measurableSet (hh.integrable μ)
    (fun x hx => (hh.pos x hx).le) (R.left+R.right)
  intro i
  let D := (F+G) ∩ cell P.L (R.left+R.right) i
  have hd : IsOpen D := hh.open_set.inter (isOpen_cell _ _ _)
  have hm : MapsTo (mix (R.Y i) (R.Z i) 0 1 1) (P.part i) D := by
    intro x hx
    obtain ⟨hy,h₁⟩ := (R.Y i).into hx
    obtain ⟨hz,h₂⟩ := (R.Z i).into hx
    simp only [mix,zero_smul,one_smul,zero_add]
    exact ⟨Set.add_mem_add hy hz,Cells.add h₁ h₂⟩
  have h := (R.joint i).bound (P.open_part _) hd le_rfl zero_le_one zero_le_one
    (by norm_num) hm (hh.cont.mono inter_subset_left)
    (fun x hx => (hh.pos x hx.1).le) ((hh.integrable μ).mono_set inter_subset_left)
  simpa only [sumPull,mix,jac,one_smul,zero_smul,one_mul,zero_add] using! h

theorem target_integral [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hj : IsOpen J) (hv : Patch (α • J+β • G) v) (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (P.glue (R.targetPull v α β)) J μ ∧
      ∫ x in J, P.glue (R.targetPull v α β) x ∂μ ≤ ∫ x in α • J+β • G, v x ∂μ := by
  apply P.receive hv.open_set.measurableSet hj.measurableSet (hv.integrable μ)
    (fun x hx => (hv.pos x hx).le) (α • P.a + β • R.right)
  intro i
  let D := (α • J+β • G) ∩ cell P.L (α • P.a + β • R.right) i
  have hd : IsOpen D := hv.open_set.inter (isOpen_cell _ _ _)
  have hm : MapsTo (mix (R.Y i) (R.Z i) α 0 β) (P.part i) D := by
    intro x hx
    obtain ⟨hy,h₁⟩ := P.sub i hx
    obtain ⟨hz,h₂⟩ := (R.Z i).into hx
    simp only [mix,zero_smul,add_zero]
    exact ⟨Set.add_mem_add (smul_mem_smul_set hy) (smul_mem_smul_set hz),
      Cells.combine h₁ h₂ hα hβ⟩
  have h := (R.joint i).bound (P.open_part _) hd hα.le le_rfl hβ.le
    (by linarith) hm (hv.cont.mono inter_subset_left)
    (fun x hx => (hv.pos x hx.1).le) ((hv.integrable μ).mono_set inter_subset_left)
  simpa only [targetPull,mix,jac,zero_smul,zero_mul,add_zero] using! h

end Matching

end Partition

end Cells
end Paper
end
