module

public import Paper.RotationKernel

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ X)
    {g h : GroupOf X} {f : GroupOf X → ℝ}

/-! ## Polynomial moments of a rotated kernel -/

def kernel (a : I → X) (g : GroupOf X) : ℝ :=
  ((Fintype.card I : ℝ) + 1) + ∑ i, ⟪a i,act g (b i)⟫

theorem shift (g h : GroupOf X) :
    weight b (h⁻¹ * g) = kernel b (fun i => act h (b i)) g := by
  unfold weight kernel
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := Unitary.inner_map_map h.val (b i) (act (h⁻¹*g) (b i))
  change ⟪act h (b i),act h (act (h⁻¹*g) (b i))⟫ = _ at he
  rw [← act_mul,mul_inv_cancel_left] at he
  exact he.symm

theorem kernel_cont (a : I → X) : Continuous (kernel b a) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_const.inner (act_cont.clm_apply continuous_const))

def moment (a : I → X) (n : ℕ) (f : GroupOf X → ℝ) :=
  ∫ g, (kernel b a g)^n * f g ∂law X

theorem moment_inner (a : I → X) (n : ℕ) (hf : Continuous f) (i : I) :
    (∫ g, ⟪a i,act g (b i)⟫ * (kernel b a g ^ n * f g) ∂law X) =
    ∑ j, ⟪a i,b j⟫ * moment b a n (fun g => ⟪b j,act g (b i)⟫ * f g) := by
  simp only [moment,← integral_const_mul]
  have hi (j : I) : Integrable (fun g => ⟪a i,b j⟫ *
      (kernel b a g ^ n * (⟪b j,act g (b i)⟫ * f g))) (law X) :=
    integrable (continuous_const.mul (((kernel_cont b a).pow n).mul
      ((continuous_const.inner (act_cont.clm_apply continuous_const)).mul hf)))
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with g
  rw [← b.sum_inner_mul_inner (a i),Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem moment_succ (a : I → X) (n : ℕ) (hf : Continuous f) :
    moment b a (n+1) f = ((Fintype.card I:ℝ)+1)*moment b a n f +
      ∑ i, ∑ j, ⟪a i,b j⟫ * moment b a n (fun g => ⟪b j,act g (b i)⟫ * f g) := by
  have hc : Continuous (fun g => kernel b a g ^ n * f g) := ((kernel_cont b a).pow n).mul hf
  have hi (i : I) : Integrable (fun g => ⟪a i,act g (b i)⟫ * (kernel b a g ^ n * f g))
      (law X) := integrable
    ((continuous_const (y:=a i) |>.inner (act_cont.clm_apply (continuous_const (y:=b i)))).mul hc)
  have he (g) : kernel b a g ^ (n+1) * f g =
      ((Fintype.card I:ℝ)+1) * (kernel b a g ^ n * f g) +
        ∑ i, ⟪a i,act g (b i)⟫ * (kernel b a g ^ n * f g) := by
    rw [← Finset.sum_mul,← add_mul,pow_succ']
    rw [mul_assoc]
    rfl
  unfold moment
  simp_rw [he]
  rw [integral_add ((integrable hc).const_mul _) (integrable_finsetSum _ fun i _ => hi i),
    integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => moment_inner b a n hf i)

end Rotations

end Sections
end Paper
end
