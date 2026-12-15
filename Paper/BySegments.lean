module

public import Paper.MeasuredStep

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

open Area Side
variable {E : Frame X Y} {Z O : Set X} {p q l : ℝ} {w : X → ℝ}

/-! ## Induction on the segment generators (Proposition 4.2) -/

open Zonoid

variable {n : ℕ}

/-- The finitely many conditions on the generators for the three bodies. -/
def Generic (E : Frame X Y) (s : ℝ) (K L : Set X) (V : Fin n → X) :=
  E.Generic K (scale s left) V ∧ E.Generic L (scale s right) V ∧
  E.Generic (K+L) (scale s total) V

variable [Nontrivial X] [Nontrivial Y]

theorem by_segments (hp : ProjectionInequality p q l 0 K L O)
    (hk : Window K) (hl : Window L) (ho : IsOpen O) (hn : 0 ≤ l) (hs : 1 < s)
    (hr : mY+j = d) {V : Fin n → X} (hv : Generic E s K L V) :
    Induction E s p q l j K L (poly V) O := by
  induction n generalizing j Y with
  | zero =>
    have h := hv.2.2
    rw [Frame.Generic] at h
    rw [Frame.poly_zero]
    exact initial h hk hl ho hs (hp.all hk hl hn ho j E hr)
  | succ n ih =>
    let T := fun i : Fin n => V i.succ
    obtain ⟨ha,hb,hc⟩ := hv
    have h₁ := (Frame.generic_step.mp ha).1
    have h₂ := (Frame.generic_step.mp hb).1
    have h₃ := (Frame.generic_step.mp hc).1
    have hT : Generic E s K L T := ⟨h₁,h₂,h₃⟩
    have hz := (Frame.generic_step.mp ha).2.ne_zero
    let H := (ℝ ∙ E.proj (V 0))ᗮ
    let G := Frame.onto H
    obtain ⟨hd,he⟩ := Frame.drop _ hz
    intro m F w hw hw'
    have old := ih hr hT m F w hw hw'
    rcases subsingleton_or_nontrivial H with hdim|hdim
    · rw [measured_endpoints hs (hk.add hl) hc he hd hw isOpen_univ,
        measured_endpoints hs hk ha he hd hw ho,measured_endpoints hs hk ha he hd hw isOpen_univ,
        measured_endpoints hs hl hb he hd hw isOpen_univ]
      exact old
    have hT' : Generic (E.next G) s K L T :=
      ⟨h₁.descend hk (scale_pos hs _) (drop_lifts ha he hd),
       h₂.descend hl (scale_pos hs _) (drop_lifts hb he hd),
       h₃.descend (hk.add hl) (scale_pos hs _) (drop_lifts hc he hd)⟩
    have hh : Module.finrank ℝ H + (j+1) = d := by
      rw [Nat.add_comm j,← Nat.add_assoc]
      exact (congrArg (· + j) hd).trans hr
    have lower := ih hh hT' m F w hw hw'
    rw [measured_step hs (hk.add hl) hc he hd hw isOpen_univ,
      measured_step hs hk ha he hd hw ho,measured_step hs hk ha he hd hw isOpen_univ,
      measured_step hs hl hb he hd hw isOpen_univ]
    have hm := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2*‖E.proj (V 0)‖ by positivity)
    dsimp only [G,H,T] at hm old
    linarith only [hm,old]

end Label

end Paper
end
