module

public import Paper.BallPart
public import Paper.Gauge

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

/-! ## From interior tangent balls to a Minkowski summand -/

omit [MeasurableSpace X] [BorelSpace X]

def centers (D : Set X) (r : ℝ) := {c | ∀ v : X, ‖v‖ ≤ r → c+v ∈ D}

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem centers_compact (hd : IsCompact D) (hr : 0 < r) : IsCompact (centers D r) := by
  have he : centers D r = ⋂ v : X, ⋂ _ : ‖v‖ ≤ r, (fun c : X => c+v) ⁻¹' D := by
    ext c
    simp only [centers,mem_ofPred_eq,mem_iInter,mem_preimage]
  have hs : centers D r ⊆ D := fun c hc => by simpa using hc 0 (by simp [hr.le])
  apply hd.of_isClosed_subset _ hs
  rw [he]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    hd.isClosed.preimage (continuous_id.add continuous_const)

omit [FiniteDimensional ℝ X] in
theorem centers_convex (hd : Convex ℝ D) (r : ℝ) : Convex ℝ (centers D r) := by
  intro x hx y hy a b ha hb he v hv
  have h := hd (hx v hv) (hy v hv) ha hb he
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul] at h

omit [FiniteDimensional ℝ X] in
theorem scaled_ball (hr : 0 < r) (x : X) : x ∈ r • ballRef X ↔ ‖x‖ ≤ r := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    change ‖r • v‖ ≤ r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hv)
  · intro hx
    refine ⟨r⁻¹ • x,mem_closedBall_zero_iff.mpr ?_,smul_inv_smul₀ hr.ne' x⟩
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_eq_div]
    exact (div_le_one hr).mpr hx

theorem padded_of_centers [Nontrivial X] (hd : Solid D) (hr : 0 < r)
    (h : ∀ x ∈ frontier D, ∃ c ∈ centers D r, ‖x-c‖ ≤ r) : Padded D r := by
  have he (x : X) (hx : x ∈ frontier D) : x ∈ r • ballRef X + centers D r := by
    obtain ⟨c,hc,hx⟩ := h x hx
    exact mem_add.mpr ⟨x-c,(scaled_ball hr _).mpr hx,c,hc,sub_add_cancel _ _⟩
  obtain ⟨u,hu⟩ := exists_ne (0:X)
  obtain ⟨x,hx,hx'⟩ := hd.attains u
  obtain ⟨c,hc,_⟩ := h x (Gauge.boundary hd ⟨hx,hx'⟩ hu)
  have hc' := centers_compact hd.compact hr
  have hv := centers_convex hd.convex r
  refine ⟨hr,_,hc',hv,⟨c,hc⟩,(represents_solid hd).unique ?_⟩
  refine ⟨((isCompact_closedBall (0:X) 1).smul _).add hc',
    ((convex_closedBall (0:X) 1).smul _).add hv,?_,?_⟩
  · rintro w _ ⟨v,hv,c,hc,rfl⟩
    apply hd.le
    change v + c ∈ D
    rw [add_comm]
    exact hc v ((scaled_ball hr v).mp hv)
  · intro w
    rcases eq_or_ne w 0 with rfl|hw
    · refine ⟨x,he x (Gauge.boundary hd ⟨hx,hx'⟩ hu),?_⟩
      obtain ⟨y,_,hy⟩ := hd.attains 0
      rw [← hy,inner_zero_left,inner_zero_left]
    obtain ⟨y,hy,hy'⟩ := hd.attains w
    exact ⟨y,he y (Gauge.boundary hd ⟨hy,hy'⟩ hw),hy'⟩

end Sections
end Paper
end
