module

public import Paper.BlockLimit

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

open MeasureTheory
open scoped ENNReal
variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ} {v w : I → ℝ}
    {c : ℝ} {C : ℝ≥0∞}

variable {X : Type*} [LinearOrder I] [LinearOrder J] {S : Set X} {M : X → Matrix I I ℝ} {k : X → ℝ}

/-! ## Dependence of the positive-definite inverse energy on the data -/

omit [Fintype I] [Fintype J] in
theorem continuous_lift (p : ℕ) : Continuous (lift p : Matrix I J ℝ → _) :=
  continuous_matrix fun s t =>
    (continuous_id'.matrix_submatrix (pick s) (pick t)).matrix_det

omit [LinearOrder I] in
theorem continuous_pairing : Continuous fun z : Matrix I I ℝ × (I → ℝ) => eval z.1 z.2 :=
  continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)

theorem inverse_cont (h : A.PosDef) :
    ContinuousAt (fun M : Matrix I I ℝ => M⁻¹) A := by
  refine continuousAt_matrix_inv _ ?_
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h.det_pos.ne'

theorem charge_cont (h : A.PosDef) (v : Idx I p → ℝ) :
    ContinuousAt (fun z : Matrix I I ℝ × (Idx I p → ℝ) => energy z.1⁻¹ z.2) (A,v) := by
  have hi : ContinuousAt (fun z : Matrix I I ℝ × (Idx I p → ℝ) => z.1⁻¹) (A,v) :=
    (inverse_cont h).comp (f:=Prod.fst) continuousAt_fst
  have ha := (continuous_lift (I:=I) (J:=I) p).continuousAt.comp
    (f:=fun z : Matrix I I ℝ × (Idx I p → ℝ) => z.1⁻¹) hi
  exact (continuous_pairing (I:=Idx I p)).continuousAt.comp
    (f:=fun z : Matrix I I ℝ × (Idx I p → ℝ) => (lift p z.1⁻¹,z.2))
    (ha.prodMk continuousAt_snd)

theorem charge_limit {Z : Type*} {l : Filter Z} {F : Z → Matrix I I ℝ} {w : Z → Idx I p → ℝ}
    {v : Idx I p → ℝ} (ha : A.PosDef) (h : ∀ᶠ i in l, (F i).PosDef)
    (hm : Tendsto F l (𝓝 A)) (hv : Tendsto w l (𝓝 v)) :
    Tendsto (fun i => cost (lift p (F i)) (w i)) l (𝓝 (cost (lift p A) v)) := by
  rw [cost_lift ha]
  have ht := (charge_cont ha v).tendsto.comp (hm.prodMk_nhds hv)
  refine (ENNReal.tendsto_ofReal ht).congr' ?_
  filter_upwards [h] with i hi
  exact (cost_lift hi (w i)).symm

theorem quadratic_scale (v : Idx I p → ℝ) (A : Matrix I I ℝ) (c : ℝ) :
    energy A (c • v) = c^2 * energy A v := by
  rw [energy,eval,mulVec_smul,smul_dotProduct,dotProduct_smul,energy,eval]
  simp only [smul_eq_mul]; ring

end Compound
end Paper
end
