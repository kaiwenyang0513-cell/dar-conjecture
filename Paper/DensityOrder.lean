module

public import Paper.Cofactors

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

variable {q : ℕ} (h : p + q = Fintype.card I)

/-! ## Exterior order along interpolation in normal coordinates -/

variable {A B : Matrix I I ℝ}

theorem cofactor_mono (ha : A.PosSemidef) (hab : A ≤ B) :
    cofactor h A ≤ cofactor h B :=
  congr_mono (lift_mono q ha hab) (hodge h)

theorem cofactor_scale (A : Matrix I I ℝ) (a : ℝ) :
    cofactor h (a • A) = a ^ q • cofactor h A := by
  rw [cofactor,scale,Matrix.mul_smul,Matrix.smul_mul,cofactor]

def interpolate (A B : Matrix I I ℝ) (t : ℝ) := (1-t) • A + t • B

omit [LinearOrder I] [Fintype I] in
theorem interpolate_pos (ha : A.PosDef) (hb : B.PosSemidef)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (interpolate A B t).PosDef :=
  (ha.smul (sub_pos.mpr ht.2)).add_posSemidef (hb.smul ht.1)

omit [LinearOrder I] [Fintype I] in
theorem interpolate_order (A : Matrix I I ℝ) (hb : B.PosSemidef)
    {t T : ℝ} (ht : t ≤ T) (hT : T < 1) :
    interpolate A B t ≤ ((1-t)/(1-T)) • interpolate A B T := by
  have he : ((1-t)/(1-T)) • interpolate A B T - interpolate A B t =
      ((T-t)/(1-T)) • B := by
    ext i j
    simp only [interpolate,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp [show 0 < 1-T by linarith]
    ring
  rw [Matrix.le_iff,he]
  exact hb.smul (div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hT.le))

include h in
theorem density_order (ha : A.PosDef) (hb : B.PosSemidef)
    {t T : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hT : T < 1) :
    (interpolate A B t).det • lift p (interpolate A B t)⁻¹ ≤
      ((1-t)/(1-T)) ^ q • ((interpolate A B T).det • lift p (interpolate A B T)⁻¹) := by
  have ht' := interpolate_pos ha hb (t:=t) ⟨ht.1, ht.2.trans_lt hT⟩
  have hT' := interpolate_pos ha hb (t:=T) ⟨ht.1.trans ht.2, hT⟩
  rw [← cofactor_eq h ht',← cofactor_eq h hT',← cofactor_scale]
  exact cofactor_mono h ht'.posSemidef (interpolate_order A hb ht.2 hT)

end Compound
end Paper
end
