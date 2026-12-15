module

public import Paper.MidpointVolumes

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

namespace Cuts
variable {r₁ r₂ : ℝ}

/-! ## Comparing quantile increments without differentiating inverse distribution functions -/

variable (h : MidCase K L D)
include h

omit [Nontrivial X] in
theorem MidCase.sizes : size K = size L ∧ size D = size K := by
  simp only [size,h.volumes,h.total,and_self]

theorem MidCase.center (hu : u ≠ 0) (hr : r ∈ Ioo 0 (size K)) :
    ordinate D u ((level K u r + level L u r)/2) = r := by
  have hr' : r ∈ Ioo 0 (size L) := by rwa [← h.sizes.1]
  obtain ⟨hk,hs⟩ := level_inside h.left hu hr
  have hl := (level_inside h.right hu hr').1
  have he : volume.real (below K u (level K u r)) =
      volume.real (below L u (level L u r)) := by
    rw [← ordinate_pow,← ordinate_pow,level_eq h.left hu hr,level_eq h.right hu hr']
  unfold ordinate
  rw [h.matched hu hk hl he hs]
  exact level_eq h.left hu hr

theorem MidCase.cross (hu : u ≠ 0) (hs : s ∈ Ioo 0 (size K)) (ht : t ∈ Ioo 0 (size L))
    (hr : r ∈ Ioo 0 (size K)) (he : (s+t)/2 = r) :
    level K u r + level L u r ≤ level K u s + level L u t := by
  have hi := h.parts (level_inside h.left hu hs).1 (level_inside h.right hu ht).1
  rw [level_eq h.left hu hs,level_eq h.right hu ht,he] at hi
  have hc := h.center hu hr
  by_contra! hn
  have hp : ordinate D u ((level K u s + level L u t)/2) ≤ r :=
    (mono h.mid _ (by linarith only [hn])).trans_eq hc
  have hh := increase h.mid (inhabited (hr.1.trans_le hi))
    (hp.trans_lt (hr.2.trans_eq h.sizes.2.symm))
    (show (level K u s + level L u t)/2 < (level K u r + level L u r)/2 from by linarith)
  exact (not_le.mpr hh) (hc.trans_le hi)

omit h in
theorem telescoping {f g : ℝ → ℝ} {N : ℕ} {δ : ℝ}
    (hs : ∀ k : ℕ, k < N →
      f (a+((k:ℝ)+1)*δ) + g (a+((k:ℝ)+1)*δ) ≤ f (a+k*δ) + g (a+(k+2:ℝ)*δ)) :
    f (a+N*δ) - f a ≤ g (a+(N+1:ℝ)*δ) - g (a+δ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hh := ih fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have ht := hs n (Nat.lt_succ_self n)
    rw [Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
    linarith only [hh,ht]

end Cuts

end Area

end Paper
end
