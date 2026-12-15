module

public import Paper.EndpointArea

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

namespace Growth
open Scalar Real
variable {s a b c p q L₁ A B C J δ γ t : ℝ} {n l : ℕ}

/-! ## Codimension d−1 and the strict margin -/

open Label Label.Side CutFamily

theorem unit_labels (s : ℝ) (o : Side) (x : ℝ) :
    value s o (0 : Family ℝ 0) x = 1 := by
  cases o <;> simp [value,logValue,shift]

theorem line_scales {S T O : Set ℝ} (hs : s ∈ Ioo (1:ℝ) 2) (hS : Window S) (hT : Window T)
    (ho : MeasurableSet O) (hp : ProjectionInequality p q L₁ n S T O)
    (hm : face S 1 ⊆ O) :
    Scales s ((s-1)^n / p - L₁*(s-1)^n) (1/q) (s^n) := by
  intro z hz
  have h := projected hp hs.1 (tune s z (0 : Family ℝ 0)) top_cont (fun _ => le_max_left _ _)
  simp only [tune_total _ hs.1 hz,tune_left,tune_right _ hs.1 hz,unit_labels,mul_one,
    one_endpoint (hS.add hT),one_endpoint hS,one_endpoint hT,marked_endpoint hS ho hm] at h
  simp only [Label.base,Label.scale,Label.cost,one_pow,mul_one,one_mul] at h
  rw [div_eq_mul_inv ((s-1)^n) p]
  simp only [one_div] at h ⊢
  linarith only [h]

theorem unit_ratio (hs : 1 < s) (n : ℕ) :
    coeff s^n*(s-1)^n*1 / ((s^n)^s * ((s-1)^n)^(2-s)) = 1 := by
  have hr := sub_pos.mpr hs
  have hp := zero_lt_one.trans hs
  rw [mul_one,← mul_pow,← rpow_natCast_mul hp.le,← rpow_natCast_mul hr.le,
    mul_comm (n:ℝ),mul_comm (n:ℝ),rpow_mul_natCast hp.le,rpow_mul_natCast hr.le,← mul_pow]
  have he : coeff s*(s-1) = s^s*(s-1)^(2-s) := by
    rw [coeff,div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,← rpow_add hr,
      show 2-s+(s-1)=1 by ring,rpow_one]
  rw [he,div_self (by positivity)]

variable {N : ℕ} [NeZero N] {U : Rotation X N}

theorem no_full_mark (H : Extremal U s K L) {u : X} (hu : ‖u‖ = 1) :
    ¬ face K u ⊆ interior L := by
  intro hf
  let : Nontrivial X := Module.nontrivial_of_finrank_pos ((by decide : 0 < 3).trans_le H.dim)
  let F := Plane.axis hu
  have hr : Module.finrank ℝ ℝ + (d-1) = d := by
    rw [Module.finrank_self]
    have := H.dim
    omega
  obtain ⟨hk,hl⟩ := H.windows
  have hm : face (F.proj '' K) 1 ⊆ F.good K (interior L) := by
    rintro _ hy ⟨x,hx,rfl⟩
    have he : F.emb 1 = u := one_smul _ _
    have hx' := F.lift_face hx.1 hy
    rw [he] at hx'
    exact hx.2 (hf hx')
  have hp := H.base.all hk hl (pos_coefficients H.exponent hk hl).2.2.le isOpen_interior _ F hr
  have he := line_scales H.exponent (F.window hk) (F.window hl)
    (F.good_open hk.compact isOpen_interior).measurableSet hp hm
  have hr' := sub_pos.mpr H.exponent.1
  have hs₀ := zero_lt_one.trans H.exponent.1
  have h := strict_margin H zero_lt_one (pow_pos hs₀ _) (pow_pos hr' _) he
  rw [unit_ratio H.exponent.1] at h
  exact (one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr H.exponent.2) H.margin_pos)).not_ge h

theorem positive_face (H : Extremal U s K L) {ε : ℝ}
    (h : Admissible U K L D s γ ε) {u x : X} (hu : ‖u‖ = 1)
    (hx : x ∈ face (primeLeft K D s ε) u)
    (hm : x ∈ prescribed (secondBody L D ε) γ) :
    0 < Module.finrank ℝ (DirectionsLemma.tangent (primeLeft K D s ε) u) := by
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (no_full_mark H hu)
  obtain ⟨z,hz,he⟩ := h.shape.attains u
  have hr := mul_pos (sub_pos.mpr H.exponent.1) h.small
  let y' := y+((s-1)*ε) • z
  have h₀ : y' ∈ face (primeLeft K D s ε) u := by
    rw [primeLeft,Face.sum H.left (h.shape.smul hr).toSolid,Face.scale h.shape.toSolid hr]
    exact add_mem_add hy (smul_mem_smul_set (show z ∈ face D u from ⟨hz,he⟩))
  have hn : x ≠ y' := fun e => hy' (h.marked y z hz (interior_subset
    (show γ • y' ∈ interior (secondBody L D ε) from e ▸ hm)))
  exact Nat.pos_of_ne_zero fun e =>
    sub_ne_zero.mpr hn (by
      have hs := DirectionsLemma.sub_mem hx h₀
      rw [Submodule.finrank_eq_zero.mp e] at hs
      exact hs)

end Growth

end Paper
end
