module

public import Paper.SmoothDeterminant

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

/-! ## The infinitesimal determinant on the highest exterior power -/

open Nerve

theorem rep_volume (A : Matrix I I ℝ) (a : Total I) :
    rep A a Finset.univ = A.det * a Finset.univ := by
  let s : Idx I (Fintype.card I) := ⟨Finset.univ,Finset.card_univ⟩
  have h (i : Idx I (Fintype.card I)) : i = s :=
    Subtype.ext (Finset.eq_univ_of_card i.val i.property)
  have hb : Function.Bijective (pick s) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(pick s).injective,Fintype.card_fin _⟩
  have he : lift (Fintype.card I) A s s = A.det :=
    det_submatrix_equiv_self (Equiv.ofBijective _ hb) A
  change project (Fintype.card I) (rep A a) s = _
  rw [rep_project,Matrix.mulVec,dotProduct,Finset.sum_eq_single s]
  · rw [Matrix.transpose_apply,he]
    rfl
  · exact fun i _ hi => (hi (h i)).elim
  simp

theorem slot_volume (A : Matrix I I ℝ) (a : Total I) :
    slot A a Finset.univ = A.trace * a Finset.univ := by
  have hv (i j : I) : eps j (iot i a) Finset.univ = if j = i then a Finset.univ else 0 := by
    change upAt j (downAt i a) Finset.univ = _
    by_cases hi : j = i
    · subst j
      simp [upAt,downAt,sign_erase le_rfl,sign_sq,← mul_assoc]
    simp [upAt,downAt,hi,Ne.symm hi]
  simp only [slot_eq,_root_.sum_apply,Finset.sum_apply,_root_.smul_apply,mul_apply_eq_comp,
    Pi.smul_apply,smul_eq_mul,hv,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Matrix.trace,Matrix.diag_apply,Finset.sum_mul]

theorem determinant_derivative {M : ℝ → Matrix I I ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => M s i j) ((M t * A) i j) t) :
    HasDerivAt (fun s => (M s).det) ((M t).det * A.trace) t := by
  have ht := velocity_deriv 0 A (M:=M) (by simpa using h)
    (hasDerivAt_const t (fun _ : Finset I => (1:ℝ)))
  have hh := hasDerivAt_pi.mp ht Finset.univ
  simpa only [velocity,rep_volume,slot_volume,map_zero,_root_.zero_apply,
    add_zero,mul_one,mul_comm A.trace] using hh

theorem Rate.det {M : X → Matrix I I ℝ} (h : Rate x v M (M x * A)) :
    Rate x v (fun y => (M y).det) ((M x).det * A.trace) := by
  refine ⟨det_smooth fun i j => (h.entry i j).smooth,?_⟩
  have ht := determinant_derivative (M:=fun t => M (x+t • v)) (A:=A) (t:=0)
    (fun i j => by simpa only [zero_smul,add_zero] using (h.entry i j).along)
  simpa only [zero_smul,add_zero] using ht

end Bochner
end Paper
end
