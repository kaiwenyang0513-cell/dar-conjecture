module

public import Paper.BallPartition
public import Paper.ConvexFilling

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

/-! ## Contracting the Čech coboundary by a partition of unity -/

omit [FiniteDimensional ℝ X]

omit [Nonempty I] in
theorem up_sum {J : Type*} [Fintype J] (u : J → Finset I → E) (s : Finset I) :
    up (fun t => ∑ j, u j t) s = ∑ j, up (u j) s := by
  unfold up
  rw [Finset.sum_comm (f:=fun j i => upAt i (u j) s)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [upAt,h,Finset.smul_sum]

def LocalCycle (W : Set X) (a : Finset I → Smooth X k) : Prop :=
  ∀ s x, x ∈ W → x ∈ A.region s → (up a s).val x = 0

omit [InnerProductSpace ℝ X] [Nonempty I] [LinearOrder I] [Fintype I] in
theorem region_open (s : Finset I) : IsOpen (A.region s) := by
  have he : A.region s = ⋂ i ∈ s, ball (A.c i) A.r := by
    ext x; simp [region]
  rw [he]
  exact isOpen_biInter_finset fun _ _ => isOpen_ball

namespace Partition
variable {A} (P : A.Partition W)

def shrink (a : Finset I → Smooth X k) (s : Finset I) : Smooth X k :=
  ∑ i, DeRham.mul (P.ρ i) (P.smooth i) (downAt i a s)

omit [Nonempty I] in
theorem expand (a : Finset I → Smooth X k) (s : Finset I) (x : X) :
    (up (P.shrink a) s).val x =
      ∑ i, P.ρ i x • (up (downAt i a) s).val x := by
  have he := up_sum (fun i t => DeRham.mul (P.ρ i) (P.smooth i) (downAt i a t)) s
  change atPoint x (up (P.shrink a) s) = _
  unfold shrink
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := map_up (E:=Smooth X k) (F:=Smooth X k)
    (DeRham.mul (p:=k) (P.ρ i) (P.smooth i)) (downAt i a) s
  rw [← h₁]
  rfl

omit [Nonempty I] in
theorem contract (h : A.LocalCycle W a) (hx : x ∈ W) (hs : x ∈ A.region s) :
    (up (P.shrink a) s).val x = (a s).val x := by
  rw [P.expand]
  calc
    _ = ∑ i, P.ρ i x • (a s).val x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : P.ρ i x = 0
      · rw [hi,zero_smul,zero_smul]
      have hu : x ∈ A.region (insert i s) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact P.sub _ _ hi
        exact hs _ hj
      have hd : (downAt i (up a) s).val x = 0 := by
        by_cases he : i ∈ s
        · rw [downAt,ite_eq_left he];rfl
        rw [downAt,ite_eq_right he]
        change sign i s • (up a (insert i s)).val x = 0
        rw [h _ _ hx hu,smul_zero]
      have he := congrArg (atPoint x) (contract_vertex i a s)
      rw [map_add,at_apply,at_apply,at_apply,hd,add_zero] at he
      rw [he]
    _ = _ := by rw [← Finset.sum_smul,P.total _ hx,one_smul]

end Partition

end Caps

end Nerve

end Paper
end
