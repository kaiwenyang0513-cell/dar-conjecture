module

public import Paper.DerivativeEstimate

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

/-! ## Cartan's identity for a mollified closed form -/

def insertField (v : Y) (β : Y → Idx J p → ℝ) (y : Y) :=
  insertOp (e.toBasis.equivFun v) (embed p (β y))

omit [Nontrivial Y] in
theorem insert_mem (hβ : MemLp β 2 volume) (v : Y) :
    MemLp (insertField e v β) 2 volume := by
  let L := insertOp (e.toBasis.equivFun v)
  exact (embed_mem hβ).of_le_mul
    (L.continuous.comp_aestronglyMeasurable (embed_mem hβ).aestronglyMeasurable)
    (Eventually.of_forall fun y => L.le_opNorm (embed p (β y)))

omit [Nontrivial Y] in
theorem Closed.cartan (hc : Closed e U β) (hb : MemLp β 2 volume)
    (hi : closedBall x (Blur.radius n) ⊆ U) (v : Y) :
    embed p (part v (mix volume n β) x) =
      ∑ i, eps i (part (e i) (mix volume n (insertField e v β)) x) := by
  let a := fun y => embed p (β y)
  have ha : MemLp a 2 volume := embed_mem hb
  let u := fun i => part (e i) (mix volume n a) x
  let L := insertOp (e.toBasis.equivFun v)
  have hc' := (Sweep.closed_iff e (fun _ _ _ => hb.restrict _)).mp hc
  have hd : Jet.alt u = 0 := hc'.mix ha hi
  have he := Jet.contractions (e.toBasis.equivFun v) u
  rw [hd,map_zero,add_zero] at he
  have h₁ : (∑ i, e.toBasis.equivFun v i • u i) = part v (mix volume n a) x := by
    conv_rhs => rw [← e.toBasis.sum_equivFun v]
    simp only [u,part,map_sum,map_smul,OrthonormalBasis.coe_toBasis]
  rw [h₁] at he
  have h₂ : mix volume n a = fun y => embed p (mix volume n β y) :=
    funext fun _ => (through hb n (embed p) _).symm
  have h₃ : mix volume n (insertField e v β) = fun y => L (mix volume n a y) :=
    funext fun _ => (through ha n L _).symm
  rw [h₃]
  have h₄ (i : J) := ((Bochner.rate (x:=x)
    (mix_smooth (ha.locallyIntegrable (by norm_num)) n).contDiffAt (e i)).linear L).eq
  have h₅ := ((Bochner.rate (x:=x) (mix_smooth (hb.locallyIntegrable (by norm_num)) n
    ).contDiffAt v).linear (embed p)).eq
  simp_rw [h₄]
  rw [← h₅,← h₂,← he]
  rfl

end Sweep
end Paper
end
