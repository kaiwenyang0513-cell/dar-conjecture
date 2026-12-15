module

public import Paper.CechContraction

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

namespace Nerve
variable {I E F G : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {s t : Finset I} {i j : I} {p n : ℕ}

open Metric
variable [Nonempty I] {N : ℕ} [NeZero N] {U : Rotation X N} {x y : X} {r : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

namespace Caps
variable (A : Caps X I)

open DeRham
open scoped ContDiff
variable {W : Set X} {a : Finset I → Smooth X k}
    {T : Finset I → Current X k}

/-! ## From a locally constant cocycle to a cocycle of closed forms -/

omit [FiniteDimensional ℝ X] [Nonempty I]

def raise (u : Finset I → Smooth X k) (s : Finset I) := exterior (u s)

theorem locally_closed (u : Finset I → Smooth X k) (hw : IsOpen W) (hx : x ∈ W)
    (hs : x ∈ A.region s) (he : ∀ y ∈ W, y ∈ A.region s → (up u s).val y = (a s).val y)
    (hd : exterior (a s) = 0) :
    (up (raise u) s).val x = 0 := by
  have hh : (up u s).val =ᶠ[𝓝 x] (a s).val := by
    filter_upwards [hw.mem_nhds hx,(A.region_open s).mem_nhds hs] with y hy hy'
    exact he y hy hy'
  have h₁ : exterior (up u s) = up (raise u) s :=
    map_up (E:=Smooth X k) (F:=Smooth X (k+1)) exterior u s
  rw [← h₁,exterior_apply,hh.extDeriv_eq,← exterior_apply,hd]
  rfl

namespace Partition
variable {A} (P : A.Partition W)

theorem next (h : A.LocalCycle W a) (hw : IsOpen W) (hd : ∀ s, exterior (a s) = 0) :
    A.LocalCycle W (raise (P.shrink a)) :=
  fun s _ hx hs => A.locally_closed (P.shrink a) hw hx hs
    (fun _ hy hy' => P.contract h hy hy') (hd s)

theorem closed (h : A.LocalCycle W a) (hw : IsOpen W) (hd : ∀ s, exterior (a s) = 0) :
    ClosedOn (P.shrink a ∅) W := by
  intro x hx
  have h' := P.next h hw hd
  have he : x ∈ A.space := by
    by_contra hn
    have hz (i) : P.ρ i x = 0 := by
      by_contra hi
      exact hn (mem_iUnion.mpr ⟨i,P.sub _ _ hi⟩)
    have := P.total x hx
    simp [hz] at this
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  have ht := h' {i} x hx (by simpa [region] using hi)
  simpa [up,upAt,sign,raise] using ht

end Partition

end Caps

end Nerve

end Paper
end
