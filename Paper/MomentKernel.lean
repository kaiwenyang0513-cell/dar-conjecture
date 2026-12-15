module

public import Paper.Grid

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

namespace Moments
open ConvexVol.Volumes

/-! ## Homogeneous Lagrange polynomials in the complex parameter and covector

The extra scalar homogenizes each basis polynomial. On the slice where it
is one, the first block of factors is the numerator in Lagrange's formula.
The remaining factors give the integrand of the moment. -/

abbrev Direction (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℂ

abbrev Argument (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℂ × ℂ × Direction X

variable {n : ℕ} (i : Fin (n+1)) (j : ℕ)

def readArg : X →ₗ[ℝ] Argument X →L[ℂ] ℂ where
  toFun x :=
    { toFun z := z.2.2 x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := (continuous_snd.snd).clm_apply continuous_const }
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro z
    exact z.2.2.map_add x y
  map_smul' a x := by
    apply ContinuousLinearMap.ext
    intro z
    exact z.2.2.map_smul a x

def timeFactor (b : ℝ) : Argument X →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (Direction X)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × Direction X)) -
    (b:ℂ) • ContinuousLinearMap.fst ℂ ℂ (ℂ × Direction X)

def row (x : X) : Fin (n+j) → Argument X →L[ℂ] ℂ :=
  Fin.append (fun k => timeFactor (node n (i.succAbove k)))
    (fun _ : Fin j => readArg x)

def kernel (x : X) : Argument X [×(n+j)]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin (n+j)) (1:ℂ)).compContinuousLinearMap
    (row i j x)

omit [MeasurableSpace X] [BorelSpace X] in
theorem kernel_cont : Continuous (kernel (X:=X) i j) := by
  have h : Continuous (row (X:=X) i j) := by
    apply continuous_pi
    intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simp only [row,Fin.append_left]
      exact continuous_const
    · simp only [row,Fin.append_right]
      have : FiniteDimensional ℂ (Argument X) := Module.Finite.of_restrictScalars_finite ℝ _ _
      exact continuous_clm_apply.mpr fun z => z.2.2.continuous
  exact (ContinuousMultilinearMap.mkPiRing ℂ (Fin (n+j)) (1:ℂ)).compContinuousLinearMapLRight (E:=fun _ => Argument X) |>.cont.comp h

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem kernel_apply (x : X) (t : ℝ) (u : Direction X) :
    kernel i j x (fun _ => (1,(t:ℂ),u)) =
      (↑(∏ k ∈ Finset.univ.erase i, (t-node n k)) : ℂ) * (u x)^j := by
  have hf (b : ℝ) : timeFactor b (1,(t:ℂ),u) = (↑(t-b):ℂ) := by
    change (t:ℂ) - b * (1:ℂ) = _
    rw [Complex.ofReal_sub,mul_one]
  simp only [kernel,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply,smul_eq_mul,mul_one,Fin.prod_univ_add,
    row,Fin.append_left,Fin.append_right,hf,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,without_fin,Complex.ofReal_prod]
  rfl

section bounds
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem norm_time {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ‖timeFactor (X:=X) b‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  change ‖z.2.1 - (b:ℂ) * z.1‖ ≤ _
  have h₁ : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have h₂ : ‖(b:ℂ) * z.1‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (norm_fst_le z)
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem norm_read (x : X) : ‖readArg x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  rw [mul_comm]
  exact (z.2.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((norm_snd_le z.2).trans (norm_snd_le z)) (norm_nonneg _))

theorem norm_kernel (hn : 0 < n) (x : X) :
    ‖kernel i j x‖ ≤ 2^n * ‖x‖^j := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ContinuousMultilinearMap.norm_mkPiRing,norm_one,one_mul,Fin.prod_univ_add,
    row,Fin.append_left,Fin.append_right,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (norm_read x) j) (by positivity)
    (by positivity)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun k : Fin n =>
      ‖timeFactor (X:=X) (node n (i.succAbove k))‖) (g:=fun _ => (2:ℝ))
      (fun k _ => norm_nonneg (timeFactor (X:=X) (node n (i.succAbove k))))
      (fun _ _ => norm_time (node_mem hn _))

end bounds

end Moments

end Paper
end
