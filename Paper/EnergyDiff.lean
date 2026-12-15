module

public import Paper.SimpleReduction
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Entrywise differentiation of the exterior energy -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E} {A : E → Matrix I I ℝ}

theorem det_diff {F : E → Matrix I I ℝ}
    (hf : ∀ i j, DifferentiableAt ℝ (fun x => F x i j) X) :
    DifferentiableAt ℝ (fun x => (F x).det) X := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ =>
    (hf (σ i) i).hasFDerivAt)).differentiableAt

theorem energy_diff (h : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) X)
    (ω : Idx I p → ℝ) : DifferentiableAt ℝ (fun x => energy (A x) ω) X := by
  have hd (s t : Idx I p) : DifferentiableAt ℝ (fun x => lift p (A x) s t) X :=
    det_diff (F := fun x => (A x).submatrix (pick s) (pick t)) (fun _ _ => h _ _)
  unfold energy eval
  simp only [mulVec,dotProduct]
  exact DifferentiableAt.fun_sum fun s _ => DifferentiableAt.const_mul
    (DifferentiableAt.fun_sum fun t _ => (hd s t).mul_const _) _

theorem energy_scale (A : Matrix I I ℝ) (ω : Idx I p → ℝ) (a : ℝ) :
    energy (a • A) ω = a^p * energy A ω := by
  rw [energy,energy,scale,eval,eval,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem simple_direction {S : Set E} (ho : IsOpen S) (hx : X ∈ S)
    (h : Mixing S A) (hp : ∀ x ∈ S, (A x).PosSemidef)
    (hd : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) X) (V : E) {c : ℝ}
    (hc : ∀ η : Idx I p → ℝ, Simple η → 0 < energy (A X) η →
      c ≤ fderiv ℝ (fun x => Real.log (energy (A x) η)) X V)
    {ω : Idx I p → ℝ} (hw : 0 < energy (A X) ω) :
    c ≤ fderiv ℝ (fun x => Real.log (energy (A x) ω)) X V := by
  let F := fun t : ℝ => A (X+t • V)
  have he (η : Idx I p → ℝ) (hη : 0 < energy (A X) η) :
      slope F η = fderiv ℝ (fun x => Real.log (energy (A x) η)) X V :=
    ((energy_diff hd η).log hη.ne').lineDeriv_eq_fderiv
  obtain ⟨r,N,M,hm,_,hr⟩ := h.compress ho ⟨X,hx⟩ hp
  have hs : ∀ᶠ t : ℝ in 𝓝 0, X + t • V ∈ S := by
    have h' : Continuous (fun t : ℝ => X + t • V) := by fun_prop
    exact (h'.continuousAt).preimage_mem_nhds (ho.mem_nhds (by simpa using hx))
  let H := Matrix.of fun i j => fderiv ℝ (fun x => A x i j) X V
  have hF : DMat F H := fun i j => (hd i j).hasFDerivAt.hasLineDerivAt V
  have h₀ : F 0 = A X := by simp [F]
  rw [← he ω hw]
  apply reduce_image (F:=F) hm (hs.mono fun _ ht => hr _ ht) hF _ (by rwa [h₀])
  intro η hη hp'
  rw [h₀] at hp'
  rw [he η hp']
  exact hc η hη hp'

end Compound
end Paper
end
