module

public import Paper.IncidenceSum
public import Paper.OrbitCount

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

/-! ## Even and odd faces, with the empty face in even degree -/

structure Complex (I : Type*) where
  faces : Set (Finset I)
  empty : ∅ ∈ faces
  vertex : ∃ i, {i} ∈ faces
  closed : ∀ ⦃s t : Finset I⦄, s ⊆ t → t ∈ faces → s ∈ faces

namespace Complex
open scoped Classical

variable (K : Complex I) {k : ℕ}

def side (k : ℕ) := {s ∈ K.faces | s.card % 2 = k}

def embed (k : ℕ) : (K.side k → ℝ) →ₗ[ℝ] (Finset I → ℝ) where
  toFun f s := if h : s ∈ K.side k then f ⟨s,h⟩ else 0
  map_add' f g := by ext s; by_cases h : s ∈ K.side k <;> simp [h]
  map_smul' a f := by ext s; by_cases h : s ∈ K.side k <;> simp [h]

omit [Fintype I] [LinearOrder I] in
theorem embed_eq (f : K.side k → ℝ) (hs : s ∈ K.side k) :
    K.embed k f s = f ⟨s,hs⟩ := by
  simp [embed,hs]

omit [Fintype I] [LinearOrder I] in
theorem embed_zero (f : K.side k → ℝ) (hs : s ∉ K.side k) :
    K.embed k f s = 0 := by
  simp [embed,hs]

def odd_map (k : ℕ) : (K.side k → ℝ) →ₗ[ℝ] (K.side (1-k) → ℝ) where
  toFun f t := up (K.embed k f) t + lower (K.embed k f) t
  map_add' f g := by
    ext s
    simp only [map_add,up,lower,Pi.add_apply]
    have hu (i) : upAt i (K.embed k f + K.embed k g) s =
        upAt i (K.embed k f) s + upAt i (K.embed k g) s := by
      by_cases h : i ∈ s.val <;> simp [upAt,h,mul_add]
    have hd (i) : downAt i (K.embed k f + K.embed k g) s =
        downAt i (K.embed k f) s + downAt i (K.embed k g) s := by
      by_cases h : i ∈ s.val <;> simp [downAt,h,mul_add]
    simp_rw [hu,hd,Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    ext s
    simp only [map_smul,up,lower,Pi.smul_apply,RingHom.id_apply,smul_add,Finset.smul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      by_cases h : i ∈ s.val <;> simp [upAt,downAt,h,mul_left_comm]

end Complex

end Nerve

end Paper
end
