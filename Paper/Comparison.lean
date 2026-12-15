module

public import Paper.LimitInequality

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

open ConvexVol.Radial Metric SupportSets CutFamily

/-! ## Proposition 4.2, with the actual positions of the three boundary points -/

open Label Label.Side Area Zonoid
open scoped ContDiff
variable {P Q R : Set X} {s γ ε : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}

def primeLeft (P R : Set X) (s ε : ℝ) := P + ((s-1)*ε) • R
def prescribed (L : Set X) (γ : ℝ) := {x : X | γ • x ∈ interior L}

omit [FiniteDimensional ℝ X] in
theorem marked_meas (L : Set X) (γ : ℝ) : MeasurableSet (prescribed L γ) :=
  isOpen_interior.measurableSet.preimage (measurable_const.smul measurable_id)

variable [Nontrivial X]

/-- The common normal law is the finite sum of the three marginals.
The list length is arbitrary and the exceptional null set is independent of it. -/
theorem proposition_4_2 (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε) :
    let P' := primeLeft P R s ε
    let Q' := secondBody Q R ε
    let S' := P'+Q'
    let σ := common P' Q' S'
    ∀ᵐ u ∂σ, Compare s (p₀ s P Q) (q₀ s P Q) (L₀ s P Q) 0 (prescribed Q' γ)
      (fiber σ P' u) (fiber σ Q' u) (fiber σ S' u) := by
  let Z := ε • R
  have hz := h.shape.smul h.small
  have he : ht Z = fun u => ε * ht R u :=
    ((represents_solid h.shape.toSolid).scale h.small.le).height
  have hf : ∀ u : X, u ≠ 0 → ContDiffAt ℝ ∞ (ht Z) u := by
    rw [he]
    exact fun u hu => contDiffAt_const.mul (h.smooth u hu)
  have ht : Limit (ht Z) := by rw [he];exact h.limit.scale h.small
  obtain ⟨hp,hq⟩ := H.windows
  obtain ⟨A⟩ := approximates hp hq s hz.toSolid ht
  have h₁ : primeLeft P R s ε = P+Label.scale s left • Z := by
    rw [primeLeft,Label.scale,show Z = ε • R from rfl,smul_smul]
  have h₂ : secondBody Q R ε = Q+Label.scale s right • Z := by rw [secondBody,Label.scale,one_smul]
  have h₃ : primeLeft P R s ε + secondBody Q R ε = P+Q+Label.scale s total • Z := by
    rw [h₁,h₂,add_add_add_comm,Label.scale,Label.scale,Label.scale,← hz.convex.add_smul
      (sub_pos.mpr H.exponent.1).le zero_le_one,sub_add_cancel]
  have hm : ∀ y z, z ∈ Z → y+(s-1) • z ∈ prescribed (secondBody Q R ε) γ → y ∈ interior Q := by
    rintro y _ ⟨z,hz',rfl⟩ hy
    apply h.marked y z hz'
    rw [← smul_smul]
    exact interior_subset hy
  let σ := common (primeLeft P R s ε) (secondBody Q R ε) (primeLeft P R s ε + secondBody Q R ε)
  obtain ⟨hP,hQ,hS⟩ := dominate (primeLeft P R s ε) (secondBody Q R ε)
    (primeLeft P R s ε + secondBody Q R ε)
  have hP' : marginal (P+Label.scale s left • Z) ≪ σ := by rw [← h₁];exact hP
  have hQ' : marginal (Q+Label.scale s right • Z) ≪ σ := by rw [← h₂];exact hQ
  have hS' : marginal (P+Q+Label.scale s total • Z) ≪ σ := by rw [← h₃];exact hS
  have hh := A.local_limit H.base hp hq isOpen_interior
    (pos_coefficients H.exponent hp hq).2.2.le H.exponent.1 hz hf
    (marked_meas _ _) hm hP' hQ' hS'
  rw [← h₁,← h₂,← h₃] at hh
  exact hh

omit [Nontrivial X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem Label.Compare.integrals {p q l : ℝ} {O : Set X} {νP νQ νS : Measure X}
    (h : Compare s p q l 0 O νP νQ νS) {m : ℕ} (F : Family X m) :
    Scalar.coeff s ^ (1/s) * (∫ x, value s total F x ∂νS) + l * (∫ x, value s left F x ∂νP.restrict O) ≤
    (1/p) * (∫ x, value s left F x ∂νP) + (1/q) * (∫ x, value s right F x ∂νQ) := by
  simpa only [order,score,base,pow_zero,cost,one_mul,Measure.restrict_univ,integral_const_mul]
    using h m F

end Paper
end
