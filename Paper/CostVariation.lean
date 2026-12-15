module

public import Paper.MovingPatch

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

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable {u w : ℝ × X → ℝ} {P Q : ℝ × X → Op I} {s t C : ℝ}

/-! ## The upper first variation of the weighted minimum -/

def moment (ε : ℝ) (h : X → ℝ) (M : X → Op I) (a : X → Total I) (x : X) :=
  slope ε (h x) * base M a x

def costRate (ε : ℝ) (h : X → ℝ) (M : X → Op I) (a : X → Total I)
    (q : X → ℝ) (R : X → Op I) (x : X) :=
  base R a x + q x * moment ε h M a x

def expenseOp (ε : ℝ) (h : X → ℝ) (w : ℝ × X → ℝ) (Q : ℝ × X → Op I)
    (s : ℝ) : X → Op I :=
  Paper.Barrier.ratio ε (fun z => h z.2) w s • (fun x => Q (s,x))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scalar_rate (he : 0 < ε) (hh : 0 < h x) (hw : w (0,x) = h x)
    {b : ℝ} (hd : HasDerivAt (fun s => w (s,x)) b 0) :
    Paper.Barrier.ratio ε (fun z => h z.2) w 0 x = 1 ∧
    HasDerivAt (fun s => Paper.Barrier.ratio ε (fun z => h z.2) w s x)
      (slope ε (h x)*b) 0 := by
  have hn := (sq_pos_of_pos (positive he hh)).ne'
  change density ε (h x) ≠ 0 at hn
  constructor
  · unfold Paper.Barrier.ratio
    rw [hw,div_self hn]
  have ht := ((density_derivative he (hw.symm ▸ hh)).comp 0 hd).div_const (density ε (h x))
  rw [hw,mul_assoc,mul_div_cancel_left₀ _ hn] at ht
  exact ht

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem expense_rate (he : 0 < ε) (hh : 0 < h x) (hw : w (0,x) = h x)
    (hM : Q (0,x) = M x) {q : X → ℝ} {R : X → Op I}
    (hd : HasDerivAt (fun s => w (s,x)) (q x) 0)
    (hQ : HasDerivAt (fun s => Q (s,x)) (R x) 0) (a : X → Total I) :
    base (expenseOp ε h w Q 0) a x = base M a x ∧
    HasDerivAt (fun s => base (expenseOp ε h w Q s) a x) (costRate ε h M a q R x) 0 := by
  obtain ⟨h₀,hs⟩ := scalar_rate he hh hw hd
  have hu (s : ℝ) : base (expenseOp ε h w Q s) a x =
      Paper.Barrier.ratio ε (fun z => h z.2) w s x * (a x ⬝ᵥ Q (s,x) (a x)) := by
    change a x ⬝ᵥ (Paper.Barrier.ratio ε (fun z => h z.2) w s x • Q (s,x)) (a x) = _
    rw [_root_.smul_apply,dotProduct_smul,smul_eq_mul]
  simp_rw [hu]
  constructor
  · rw [h₀,hM,one_mul,base]
  have hh' := hs.mul (dot_derivative (hasDerivAt_const (0:ℝ) (a x))
    (hQ.clm_apply (hasDerivAt_const _ (a x))))
  simp only [hM,h₀,zero_dotProduct,map_zero,zero_add,add_zero,one_mul] at hh'
  convert hh' using 1
  unfold costRate base moment
  rw [base]
  ring

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem upper_variation (he : 0 < ε)
    (H : Motion K (fun z => h z.2) w (fun z => M z.2) Q)
    (hu : IsOpen U) (hi : U ⊆ K) (hp : ∀ x ∈ U, 0 < h x)
    (hm : Uniform (μ.restrict U) M) (ha : Minimizes (μ.restrict U) M S a)
    {q : X → ℝ} {R : X → Op I} {g : ℝ → ℝ}
    (hw : ∀ x ∈ U, HasDerivAt (fun s => w (s,x)) (q x) 0)
    (hr : ∀ x ∈ U, HasDerivAt (fun s => Q (s,x)) (R x) 0)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ b ∈ S, g s ≤ value (μ.restrict U) (expenseOp ε h w Q s) b)
    (hc : ∀ᶠ s in 𝓝[>] (0:ℝ), C ≤ (g s - least (μ.restrict U) M S)/s) :
    IntegrableOn (costRate ε h M a q R) U μ ∧ C ≤ ∫ x in U, costRate ε h M a q R x ∂μ := by
  obtain ⟨_,_,hh⟩ := H.control he μ
  exact derivative_bound (ρ:=Paper.Barrier.ratio ε (fun z => h z.2) w)
    (N:=fun s x => Q (s,x)) hm ha (hh.mono fun _ ht => ht.2 U hu hi hp) hb hc
      ((ae_restrict_mem hu.measurableSet).mono fun x hx =>
        expense_rate he (hp _ hx) (H.direction.start x).symm (H.start x).symm (hw x hx) (hr x hx) a)

end Minimum

end Bochner
end Paper
end
