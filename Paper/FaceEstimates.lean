module

public import Paper.MatchedPull

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle Growth
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ u v w : E → ℝ}
    {δ ε α β : ℝ} {n l p : ℕ} {D : E → E → ℝ}

/-! ## The estimates on one projected face

The source and the two receiving faces have dimension k = finrank E.
The section contributes n further coordinates. D x z is the directional
derivative of log ρ_ω at the first point in the second direction. -/

def Margin (μ : Measure E) (J F G : Set E) (f g v : E → ℝ) (s δ : ℝ) (n : ℕ) :=
  ∀ (m : ℕ) (L : Fin (m+1) → E →L[ℝ] ℝ) (a b : Fin (m+1) → ℝ),
    let A := ∫ x in F, tilted f 1 L a x ∂μ
    let B := ∫ y in G, tilted g (s-1) L b y ∂μ
    let C := ∫ z in F+G, tilted v ((s-1)/s) L (a+b) z ∂μ
    let Q := ∫ x in J, tilted f 1 L a x ∂μ
    exp ((2-s)*δ) ≤ (coeff s)^(n+Module.finrank ℝ E)*A*B / (C^s*Q^(2-s))

structure Estimates (μ : Measure E) (J F G : Set E) (f g v u w φ : E → ℝ) (D : E → E → ℝ)
    (s δ α β : ℝ) (n l p : ℕ) : Prop where
  exponent : s ∈ Ioo (1:ℝ) 2
  left : Patch F f
  right : Patch G g
  total : Patch (F+G) v
  source : Patch J u
  target : Patch (α • J + β • G) w
  sub : J ⊆ F
  dimension : (l:ℝ) = n + (Module.finrank ℝ E:ℝ) - p
  derivative : ContinuousOn (Function.uncurry D) (J ×ˢ G)
  alpha : 0 < α
  beta : 0 < β
  margin : Margin μ J F G f g v s δ n
  matrix : ∀ x ∈ J, ∀ y ∈ F, ∀ z ∈ G,
    balance s n (f y) (g z) (v (y+z)) (f x) ≤
      (2-s)*(D x z - n + p - fderiv ℝ φ x (y-x))
  polynomial : ∀ x ∈ J, ∀ z ∈ G, ∀ d : Fin (Module.finrank ℝ E) → ℝ, (∀ i, 0 < d i) →
    u x * (α^l + β*α^(l-1)*((∑ i, d i)+D x z)) ≤
      w (α • x + β • z) * ∏ i, (α+β*d i)

namespace Partition.Matching

variable {P : Partition μ J φ η m} (R : P.Matching F G f g u s) (i : Fin (m+1))
    (h : Estimates μ J F G f g v u w φ D s δ α β n l p)

def rate (D : E → E → ℝ) (i : Fin (m+1)) (x : E) :=
  ((∑ j, (R.Z i).diag x j)+D x ((R.Z i).toFun x)) * normalized J μ u x

include h

theorem rate_cont : ContinuousOn (R.rate D i) (P.part i) := by
  have hz : ContinuousOn (R.Z i).toFun (P.part i) :=
    fun x hx => ((R.Z i).cont _ hx).continuousWithinAt
  have hu : ContinuousOn (R.Z i).diag (P.part i) :=
    fun x hx => ((R.Z i).dcont _ hx).continuousWithinAt
  have hd : ContinuousOn (fun x => D x ((R.Z i).toFun x)) (P.part i) :=
    h.derivative.comp (continuousOn_id.prodMk hz)
      (fun x hx => ⟨(P.sub i hx).1,((R.Z i).into hx).1⟩)
  have he : ContinuousOn (fun x => ∑ j, (R.Z i).diag x j) (P.part i) := by
    apply continuousOn_finsetSum
    exact fun j _ => (continuous_apply j).comp_continuousOn hu
  exact (he.add hd).mul (P.source (h.source.normalize μ) i).cont

theorem rate_lower (hη : 0 ≤ η) (hx : x ∈ P.part i) :
    ((l:ℝ)+δ-η*Metric.diam F)*normalized J μ u x ≤
      R.rate D i x + s/(2-s)*(R.sumPull v i x/(∫ z in F+G, R.sumLabel v z ∂μ)-normalized J μ u x) +
      (R.first x/(∫ z in J, R.first z ∂μ)-normalized J μ u x) := by
  have h₁ : Patch F R.first := h.left.tilt _ _ _
  have h₂ : Patch G R.second := h.right.tilt _ _ _
  have h₃ : Patch (F+G) (R.sumLabel v) := h.total.tilt _ _ _
  have h₄ := h₁.cut h.source.open_set h.source.convex h.source.nonempty h.sub
  let y := (R.Y i).toFun x
  let z := (R.Z i).toFun x
  have hy := (R.Y i).into hx
  have hz := (R.Z i).into hx
  have hJ := (P.sub i hx).1
  have he := P.error i hx h.left.bounded h.sub hy.1 hη
  exact point_balance (k:=Module.finrank ℝ E) h.exponent
    (h₁.total_pos μ) (h₂.total_pos μ) (h₃.total_pos μ) (h₄.total_pos μ)
    ((h.source.normalize μ).pos _ hJ)
    (h.left.pos y hy.1) (h.right.pos z hz.1) (h.total.pos _ (Set.add_mem_add hy.1 hz.1))
    (h.left.pos x (h.sub hJ))
    (peak_pos 1 P.L R.left y) (peak_pos (s-1) P.L R.right z)
    (peak_pos ((s-1)/s) P.L (R.left+R.right) (y+z)) (peak_pos 1 P.L R.left x)
    ((R.Y i).pos _ hx) ((R.Z i).pos _ hx)
    (h.matrix _ hJ _ hy.1 _ hz.1) (label_bound h.exponent hy.2 hz.2 x) he h.dimension
    (h.margin m P.L R.left R.right)
    (R.first_change i (h₁.total_pos μ) hx) (R.second_change i (h₂.total_pos μ) hx)

theorem time_lower (hx : x ∈ P.part i) :
    ((∫ z in J, u z ∂μ)*α^l)*normalized J μ u x +
      ((∫ z in J, u z ∂μ)*(β*α^(l-1)))*R.rate D i x ≤ R.targetPull w α β i x := by
  have h₁ := h.polynomial x (P.sub i hx).1 _ ((R.Z i).into hx).1 _ ((R.Z i).pos _ hx)
  have hp := h.source.total_pos μ
  apply le_trans _ h₁
  unfold rate normalized
  apply le_of_eq
  field_simp

end Partition.Matching

end Cells
end Paper
end
