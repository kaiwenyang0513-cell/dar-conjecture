module

public import Paper.Fixed
public import Paper.Covariance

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

/-! ## Section 2. Free cyclic actions, centroids and the maximizing shift -/

structure Rotation (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (N : ℕ) [NeZero N] where
  prime : Nat.Prime N
  large : 5 ≤ N
  move : ZMod N → X ≃ₗᵢ[ℝ] X
  zero : ∀ x, move 0 x = x
  add : ∀ i j x, move (i+j) x = move i (move j x)
  free : ∀ i, i ≠ 0 → ∀ x, move i x = x → x = 0

namespace Rotation

variable {N : ℕ} [NeZero N] {U : Rotation X N}

def Invariant (U : Rotation X N) (D : Set X) := ∀ i, U.move i '' D = D

section algebra
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem fixed (U : Rotation X N) (x : X) (h : ∀ i, U.move i x = x) : x = 0 := by
  let : Fact N.Prime := ⟨U.prime⟩
  exact U.free 1 one_ne_zero x (h 1)

theorem orbit_sum (U : Rotation X N) (x : X) :
    ∑ i : ZMod N, U.move i x = 0 := by
  apply U.fixed
  intro j
  rw [map_sum]
  simp_rw [← U.add]
  exact Equiv.sum_comp (Equiv.addLeft j) (fun i => U.move i x)

theorem orbit_convex (U : Rotation X N) {x : X} (h : Convex ℝ D)
    (ho : ∀ i, U.move i x ∈ D) : (0:X) ∈ D := by
  have hm := h.centerMass_mem (t:=Finset.univ) (w:=fun _ : ZMod N => (1:ℝ))
    (z:=fun i => U.move i x) (fun _ _ => zero_le_one)
    (by simp [ZMod.card,NeZero.pos]) (fun i _ => ho i)
  simpa only [Finset.centerMass,one_smul,U.orbit_sum,smul_zero] using hm

theorem Invariant.mem (h : U.Invariant K) (i : ZMod N) {x : X} (hx : x ∈ K) :
    U.move i x ∈ K := by
  exact h i ▸ (mem_image_of_mem (U.move i) hx)

theorem Invariant.sum (h : U.Invariant K) (g : U.Invariant L) : U.Invariant (K+L) := by
  intro i
  rw [image_add,h i,g i]

theorem Invariant.smul (h : U.Invariant K) (a : ℝ) : U.Invariant (a • K) := by
  intro i
  rw [← image_smul, image_image]
  simp_rw [map_smul]
  rw [← image_image,h i,image_smul]

theorem Invariant.translate (h : U.Invariant K) (i : ZMod N) (v : X) :
    U.move i '' (v +ᵥ K) = U.move i v +ᵥ K := by
  rw [← image_vadd, image_image]
  simp_rw [vadd_eq_add,map_add]
  change (fun x => U.move i v +ᵥ U.move i x) '' K = _
  rw [← image_image,h i,image_vadd]

end algebra

theorem Invariant.centered (hk : Solid K) (h : U.Invariant K) :
    Centered volume K := by
  have hm : (∫ x in K, x ∂volume) = 0 := by
    apply U.fixed
    intro i
    let e := U.move i
    have he := e.measurePreserving.setIntegral_image_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x => x) K
    rw [show e '' K = K from h i] at he
    exact (e.toContinuousLinearEquiv.integral_comp_comm (μ:=volume.restrict K)
      (fun x => x)).symm.trans he.symm
  have hz := centroid volume hk
  rw [setAverage_eq,hm,smul_zero] at hz
  exact ⟨⟨hk,hz⟩,hm⟩

theorem Invariant.window (hk : Solid K) (h : U.Invariant K) : Window K :=
  (h.centered hk).toWindow

theorem Invariant.overlap_image (h : U.Invariant K) (g : U.Invariant L)
    (i : ZMod N) (v : X) :
    volume.real (K ∩ (U.move i v +ᵥ L)) = volume.real (K ∩ (v +ᵥ L)) := by
  have he := (U.move i).measurePreserving.setIntegral_image_emb
    (U.move i).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _ => (1:ℝ)) (K ∩ (v +ᵥ L))
  rw [image_inter (U.move i).injective,h i,g.translate] at he
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using he

end Rotation

end Paper
end
