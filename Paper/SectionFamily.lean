module

public import Paper.RootConcavity
public import Paper.PositiveWeights
public import Paper.SignedParameters

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Sections

open Compound Homogeneous SectionData Real
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {X Y Z : E} {I J : Type*} [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] {p q : ℕ}

/-! ## The polynomial family in coordinates of a common section basis -/

structure Family (E I J : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] [DecidableEq J] where
  linear : J → E →L[ℝ] ℝ
  coeff : (p : ℕ) → Exponent J (Fintype.card I-p) → Matrix (Idx I p) (Idx I p) ℝ

namespace Family
variable (P : Family E I J)

def coord (x : E) : J → ℝ := fun j => P.linear j x
def mat (p : ℕ) (x : E) := value (P.coeff p) (P.coord x)
def scalar (ω : Idx I p → ℝ) (x : E) := Compound.eval (P.mat p x) ω

def nilSlot (I : Type*) : Idx I 0 := ⟨∅,rfl⟩

def mass (x : E) := P.mat 0 x (nilSlot I) (nilSlot I)

def first (x : E) := (P.mat 1 x).submatrix powersetCard.ofSingleton powersetCard.ofSingleton

def hessian (x : E) : Matrix I I ℝ := (P.mass x)⁻¹ • P.first x

omit [LinearOrder I] in
theorem mat_scale (p : ℕ) (x : E) (t : ℝ) :
    P.mat p (t • x) = t^(Fintype.card I-p) • P.mat p x := by
  have he : P.coord (t • x) = t • P.coord x := by ext j; simp [coord]
  rw [mat,he,value_scale,mat]

omit [LinearOrder I] in
theorem scalar_scale (ω : Idx I p → ℝ) (x : E) (t : ℝ) :
    P.scalar ω (t • x) = t^(Fintype.card I-p) * P.scalar ω x := by
  rw [scalar,mat_scale,Compound.eval,Matrix.smul_mulVec,dotProduct_smul]
  rfl

omit [LinearOrder I] in
theorem top (ω : Idx I (Fintype.card I) → ℝ) (x y : E) : P.scalar ω x = P.scalar ω y := by
  have h₁ := P.scalar_scale ω x 0
  have h₂ := P.scalar_scale ω y 0
  simp only [zero_smul,Nat.sub_self,pow_zero,one_mul] at h₁ h₂
  exact h₁.symm.trans h₂

omit [LinearOrder I] in
theorem mat_smooth (p : ℕ) (i j : Idx I p) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => P.mat p x i j) := by
  simp only [mat,value_apply]
  exact smooth (fun k => (P.linear k).contDiff) _

omit [LinearOrder I] in
theorem scalar_smooth (ω : Idx I p → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (P.scalar ω) := by
  unfold scalar mat
  simp_rw [test_value]
  exact smooth (fun k => (P.linear k).contDiff) _

omit [LinearOrder I] in
theorem mass_scale (x : E) (t : ℝ) : P.mass (t • x) = t^(Fintype.card I) * P.mass x := by
  rw [mass,mat_scale,Matrix.smul_apply,Nat.sub_zero]
  rfl

omit [LinearOrder I] in
theorem mass_smooth {n : WithTop ℕ∞} : ContDiff ℝ n P.mass := P.mat_smooth 0 _ _

theorem mass_scalar (x : E) : P.mass x = P.scalar (Pi.single (nilSlot I) 1) x := by
  rw [scalar,Compound.eval,mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply]
  rfl

end Family

end Sections
end Paper
end
