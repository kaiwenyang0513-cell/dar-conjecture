module

public import Paper.RecordStep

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

namespace Frame
variable {F : Frame X Y} {e : X}

open DirectionsLemma Zonoid Exterior
variable {n : ℕ} {a : ℝ} {v : X}

/-! ## Generic segment generators

At each step the discarded line must miss all old face directions.
This condition descends to the new hyperplane, including for all the
earlier generators. Thus a single deterministic induction applies in
both spaces for every list selected by the almost-everywhere argument.
-/

def Generic (F : Frame X Y) (D : Set X) (a : ℝ) : {n : ℕ} → (Fin n → X) → Prop
  | 0, _ => F.Lifts D
  | n+1, V => F.Generic D a (fun i : Fin n => V i.succ) ∧
      Clear (F.observed D (a • poly (fun i : Fin n => V i.succ))) (F.proj (V 0))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {V : Fin n → X}

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem generic_step {V : Fin (n+1) → X} : F.Generic D a V ↔
    F.Generic D a (fun i => V i.succ) ∧
      Clear (F.observed D (a • poly (fun i => V i.succ))) (F.proj (V 0)) := by
  rw [Generic]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ W] in
theorem next_observed (F : Frame X Y) (G : Frame Y W) (D Z : Set X) :
    (F.next G).observed D Z = G.proj '' (F.observed D Z) :=
  F.next_image G _

theorem observed_shape (F : Frame X Y) (hd : Window D) (a : ℝ) (V : Fin n → X) :
    Window (F.observed D (a • poly V)) := F.window (poly_shape hd a V)

theorem Generic.descend (h : F.Generic D a V) (hd : Window D) (ha : 0 < a)
    {G : Frame Y W} (hg : G.Lifts (F.observed D (a • poly V))) :
    (F.next G).Generic D a V := by
  induction n with
  | zero =>
    rw [Generic] at h ⊢
    rw [poly_zero,smul_zero,observed_zero] at hg
    exact h.next hg
  | succ n ih =>
    let V' := fun i : Fin n => V i.succ
    have hs := F.observed_shape hd a V'
    rw [generic_step] at h ⊢
    rw [observe_step] at hg
    have hc := descend_clear hs.toSolid (G.window hs).toSolid (h.2.smul ha.ne') hg
    rw [map_smul] at hc
    refine ⟨ih h.1 (hg.before hs.toSolid),?_⟩
    rw [next_observed]
    have he := hc.smul (inv_ne_zero ha.ne')
    rw [inv_smul_smul₀ ha.ne'] at he
    exact he

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem normalized_strip (F : Frame X Y) (hv : F.proj v ≠ 0) (ha : 0 < a) :
    F.proj '' (a • rod v) = strip (‖F.proj v‖⁻¹ • F.proj v) (a*‖F.proj v‖) := by
  rw [rod_scale,rod_image,map_smul,strip_eq _ (mul_pos ha (norm_pos_iff.mpr hv)),
    smul_smul,mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hv)]

theorem Generic.identifies [Nontrivial Y] (h : F.Generic D a V) (hd : Window D) (ha : 0 < a) :
    F.Identifies D (a • poly V) := by
  induction n with
  | zero =>
    rw [Generic] at h
    rw [poly_zero,smul_zero]
    exact h.identifies hd
  | succ n ih =>
    rw [generic_step] at h
    rw [poly_step,smul_add_sets]
    have hn := h.2.ne_zero
    exact (ih h.1).extend (F.observed_shape hd a _) (mul_pos ha (norm_pos_iff.mpr hn))
      (F.normalized_strip hn ha) (h.2.smul (inv_ne_zero (norm_ne_zero_iff.mpr hn)))

end Frame

end Paper
end
