module

public import Paper.OutwardVelocity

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}

/-! ## Change of variables for the weighted energy of a transported form -/

def pullSlots (l : Basis I ℝ X) (f : X → X) (a : X → Total I) (x : X) :=
  rep (LinearMap.toMatrix l l (fderiv ℝ f x).toLinearMap) (a (f x))

omit [FiniteDimensional ℝ X] in
theorem factor_eval (G : Family X I) (l : Basis I ℝ X) (t : ℝ) (x : X)
    (T : X →L[ℝ] X) (α : Total I) :
    α ⬝ᵥ G.factor l (t,x,T) α =
      |((1:X →L[ℝ] X)+T).det| *
      let B := LinearMap.toMatrix l l ((1:X →L[ℝ] X)+T).inverse.toLinearMap
      rep B α ⬝ᵥ G.matrix (t,x) (rep B α) := by
  simp only [factor,_root_.smul_apply,dotProduct_smul,smul_eq_mul,ContinuousLinearMap.comp_apply,
    rep_dot]

def weighted (G : Family X I) (ε t : ℝ) (a : X → Total I) :=
  base (fun x => G.matrix (t,x)) (rescale (G.scalar ε t) a)

omit [FiniteDimensional ℝ X] [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem weighted_eq (G : Family X I) (ε t : ℝ) (a : X → Total I) (x : X) :
    G.weighted ε t a x = Paper.Barrier.density ε (G.depth (t,x)) * (a x ⬝ᵥ G.matrix (t,x) (a x)) := by
  rw [weighted,base,rescale,scalar,Function.comp_apply,map_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Paper.Barrier.density,sq,mul_assoc]

omit [FiniteDimensional ℝ X] [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem outside (he : 0 < ε) (hx : x ∉ G.domain t) (a : X → Total I) :
    G.weighted ε t a x = 0 := by
  rw [weighted_eq,Paper.Barrier.density,vanishes he (not_lt.mp hx),zero_pow (by decide : 2 ≠ 0),
    zero_mul]

def price (G : Family X I) (l : Basis I ℝ X) (ε t σ δ : ℝ) (V : X → X) (s : ℝ) : X → Op I :=
  Paper.Barrier.ratio ε (G.levelPath t σ) (G.pushed t δ V) s •
    (fun x => G.transported l t δ V (s,x))

omit [FiniteDimensional ℝ X] in
theorem price_eq (he : 0 < ε) (hc : Change V s E)
    (hx : x ∈ G.domain (t+σ*s)) (l : Basis I ℝ X) (δ : ℝ) (a : X → Total I) :
    base (G.price l ε t σ δ V s) (rescale (G.scalar ε (t+σ*s)) a) x =
      |(jac V s x).det| * G.weighted ε (t+δ*s) (pullSlots l E.symm a) (E x) := by
  have hn : G.scalar ε (t+σ*s) x ≠ 0 := (positive he hx).ne'
  change (G.scalar ε (t+σ*s) x • a x) ⬝ᵥ
    ((Paper.Barrier.ratio ε (G.levelPath t σ) (G.pushed t δ V) s x) •
      G.transported l t δ V (s,x)) (G.scalar ε (t+σ*s) x • a x) = _
  rw [_root_.smul_apply,map_smul,dotProduct_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,transported,shifted,factor_eval,
    weighted_eq,pullSlots,hc.back,E.symm_apply_apply,hc.forward]
  simp only [Paper.Barrier.ratio,Paper.Barrier.density,levelPath,pushed,jac,scalar,
    Function.comp_apply] at hn ⊢
  generalize Paper.Barrier.root ε (G.depth (t+σ*s,x)) = b at hn ⊢
  field_simp

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

theorem price_integral (he : 0 < ε) (hc : Change V s E)
    (ho : IsOpen (G.domain (t+σ*s)))
    (hi : MapsTo E.symm (G.domain (t+δ*s)) (G.domain (t+σ*s)))
    (μ : Measure X) [μ.IsAddHaarMeasure] (l : Basis I ℝ X) (a : X → Total I) :
    value (μ.restrict (G.domain (t+δ*s))) (fun x => G.matrix (t+δ*s,x))
        (rescale (G.scalar ε (t+δ*s)) (pullSlots l E.symm a)) =
      value (μ.restrict (G.domain (t+σ*s))) (G.price l ε t σ δ V s)
        (rescale (G.scalar ε (t+σ*s)) a) := by
  have hh : G.domain (t+δ*s) ⊆ E '' G.domain (t+σ*s) :=
    fun y hy => ⟨_,hi hy,E.apply_symm_apply _⟩
  let f := G.weighted ε (t+δ*s) (pullSlots l E.symm a)
  have hz : ∀ x ∉ G.domain (t+δ*s), f x = 0 := fun x hx => outside he hx _
  have hu := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ:=μ.restrict (E '' G.domain (t+σ*s))) hz
  rw [Measure.restrict_restrict_of_subset hh,
      integral_image_eq_integral_abs_det_fderiv_smul μ ho.measurableSet
        (fun x _ => (hc.tangent x).hasFDerivWithinAt) E.injective.injOn] at hu
  refine hu.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact (price_eq he hc hx l δ a).symm

end Family

end Minimum

end Bochner
end Paper
end
