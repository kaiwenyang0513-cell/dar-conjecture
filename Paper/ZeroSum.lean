module

public import Paper.Symmetry
public import Mathlib.Algebra.Field.ZMod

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

/-! ## Section 2. The zero-sum subspace of N copies

Coordinates are indexed by Z/NZ. The ambient product carries its
Euclidean norm. -/

open WithLp

abbrev Slots (X : Type*) (N : ℕ) := PiLp 2 (fun _ : ZMod N => X)
namespace SectionSpace
variable {N : ℕ} [NeZero N]

section linear
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

def total (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (N : ℕ)
    [NeZero N] : Slots X N →ₗ[ℝ] X where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

def diagonal (N : ℕ) [NeZero N] (x : X) : Slots X N := toLp 2 (fun _ => x)

abbrev E (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (N : ℕ)
    [NeZero N] := LinearMap.ker (total X N)

theorem total_apply (x : Slots X N) : total X N x = ∑ i, x i := rfl

theorem mem {x : Slots X N} : x ∈ E X N ↔ ∑ i, x i = 0 := Iff.rfl

theorem total_diag (x : X) : total X N (diagonal N x) = (N:ℝ) • x := by
  rw [total_apply]
  simp [diagonal,ZMod.card,Nat.cast_smul_eq_nsmul]

theorem total_surj : Function.Surjective (total X N) := by
  intro x
  refine ⟨diagonal N ((N:ℝ)⁻¹ • x),?_⟩
  rw [total_diag,smul_inv_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

def rotate (a : ZMod N) (x : E X N) : E X N :=
  ⟨toLp 2 (fun i => x.val (a+i)),mem.mpr ((Equiv.sum_comp (Equiv.addLeft a)
    (fun i => x.val i)).trans (mem.mp x.property))⟩

theorem rotate_apply (a : ZMod N) (x : E X N) (i : ZMod N) :
    (rotate a x).val i = x.val (a+i) := rfl

theorem rotate_add (a b : ZMod N) (x : E X N) :
    rotate (a+b) x = rotate a (rotate b x) := by
  apply Subtype.ext
  ext i
  rw [rotate_apply,rotate_apply,rotate_apply,add_comm a b,add_assoc]

theorem rotate_zero (x : E X N) : rotate 0 x = x := by
  apply Subtype.ext
  ext i
  rw [rotate_apply,zero_add]

theorem rotate_norm (a : ZMod N) (x : E X N) : ‖rotate a x‖ = ‖x‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ X (Equiv.addLeft a).symm
  exact e.norm_map x.val

def move (a : ZMod N) : E X N ≃ₗᵢ[ℝ] E X N where
  toFun := rotate a
  invFun := rotate (-a)
  left_inv x := by rw [← rotate_add,neg_add_cancel,rotate_zero]
  right_inv x := by rw [← rotate_add,add_neg_cancel,rotate_zero]
  map_add' x y := rfl
  map_smul' u x := rfl
  norm_map' := rotate_norm a

theorem rotate_free (hp : N.Prime) {a : ZMod N} (ha : a ≠ 0)
    (x : E X N) (he : rotate a x = x) : x = 0 := by
  let : Fact N.Prime := ⟨hp⟩
  have hmul (n : ℕ) : rotate ((n:ZMod N)*a) x = x := by
    induction n with
    | zero => simp [rotate_zero]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,rotate_add,he,ih]
  have h (i : ZMod N) : rotate i x = x := by
    simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha] using hmul (i/a).val
  have hc (i : ZMod N) : x.val i = x.val 0 := by
    simpa only [rotate_apply,add_zero] using congrArg (fun y : E X N => y.val 0) (h i)
  have hz := mem.mp x.property
  simp_rw [hc] at hz
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℝ] at hz
  have hz' := (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))
  apply Subtype.ext
  ext i
  exact (hc _).trans hz'

def shifts (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (hp : N.Prime) (hn : 5 ≤ N) : Rotation (E X N) N where
  prime := hp
  large := hn
  move := move
  zero := rotate_zero
  add := rotate_add
  free := fun _ hi _ he => rotate_free hp hi _ he

end linear

omit [MeasurableSpace X] [BorelSpace X]

theorem rank_product : Module.finrank ℝ (Slots X N) = N*d := by
  rw [(WithLp.linearEquiv 2 ℝ (ZMod N → X)).finrank_eq,Module.finrank_pi_fintype]
  simp [ZMod.card]

theorem rank : Module.finrank ℝ (E X N) = d*(N-1) := by
  have h := (total X N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr total_surj,finrank_top,rank_product,mul_comm N d] at h
  have hu : 1 ≤ N := NeZero.pos N
  have hsum : d*N = d + d*(N-1) := by
    calc
      _ = d*(1+(N-1)) := congrArg (d*·) (by omega)
      _ = _ := by ring
  rw [hsum] at h
  exact Nat.add_left_cancel h

theorem rank_large [Nontrivial X] (hn : 5 ≤ N) :
    3 ≤ Module.finrank ℝ (E X N) := by
  rw [rank]
  exact (show 3 ≤ N-1 by omega).trans
    (Nat.le_mul_of_pos_left _ Module.finrank_pos)

end SectionSpace

end Paper
end
