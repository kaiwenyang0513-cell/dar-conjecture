module

public import Paper.Signs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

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

namespace Rotation
variable {N : ℕ} [NeZero N] {U : Rotation X N}

/-! ## The signed cyclic sum on a patch (Lemma 4.1)

Work over the rationals to apply irreducibility. A Bézout identity for the
two polynomials gives an inverse on the representation directly.
-/

open Polynomial
omit [MeasurableSpace X] [BorelSpace X]

local instance : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
local instance : IsScalarTower ℚ ℝ X := IsScalarTower.of_compHom ℚ ℝ X

def generator (U : Rotation X N) : Module.End ℚ X :=
  (U.move 1).toLinearMap.restrictScalars ℚ

def signPoly (σ : ZMod N → ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range N, C (σ i) * Polynomial.X ^ i

section
omit [FiniteDimensional ℝ X]

theorem powers (U : Rotation X N) (n : ℕ) (x : X) :
    (U.generator ^ n) x = U.move n x := by
  induction n with
  | zero => simp [U.zero]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,Nat.cast_succ,add_comm,U.add]
    rfl

theorem cycle_sum {M : Type*} [AddCommMonoid M] (f : ZMod N → M) :
    ∑ n ∈ Finset.range N, f n = ∑ i, f i := by
  refine Finset.sum_bij (fun i _ => (i : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val h
  · exact fun b _ => ⟨b.val,Finset.mem_range.mpr b.val_lt,ZMod.natCast_zmod_val _⟩

theorem kill_cyclotomic (U : Rotation X N) :
    aeval U.generator (cyclotomic N ℚ) = 0 := by
  let : Fact N.Prime := ⟨U.prime⟩
  ext x
  simp only [cyclotomic_prime,map_sum,map_pow,aeval_X,LinearMap.sum_apply,powers,
    LinearMap.zero_apply]
  exact (cycle_sum (fun i => U.move i x)).trans (U.orbit_sum x)

theorem eval_signed (U : Rotation X N) (σ : ZMod N → ℚ) (x : X) :
    (aeval U.generator (signPoly σ)) x = U.signed σ x := by
  simp only [signPoly,map_sum,map_mul,map_pow,aeval_X,aeval_C,LinearMap.sum_apply,
    Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
    Module.End.one_apply,powers,signed_apply,Rat.cast_smul_eq_qsmul ℝ]
  exact cycle_sum (fun i => σ i • U.move i x)

theorem coprime_sign (hp : N.Prime) {σ : ZMod N → ℚ}
    (h : ∃ i j, σ i ≠ σ j) : IsCoprime (cyclotomic N ℚ) (signPoly σ) := by
  let : Fact N.Prime := ⟨hp⟩
  rw [Irreducible.coprime_iff_not_dvd (cyclotomic.irreducible_rat hp.pos)]
  rintro ⟨c,hc⟩
  have hdeg : (signPoly σ).degree ≤ ↑(N-1) := by
    refine (degree_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
    grw [degree_C_mul_X_pow_le]
    simp
    grind
  rw [hc,degree_mul,degree_cyclotomic,Nat.totient_prime hp] at hdeg
  have h₀ : c.degree ≤ 0 := (WithBot.add_le_add_iff_left (x := ↑(N-1)) (by simp)).mp
    (by simpa using hdeg)
  obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_iff_degree_le_zero.mpr h₀)
  have hh (i : ZMod N) : σ i = a := by
    have he := congrArg (fun p : Polynomial ℚ => p.coeff i.val) hc
    simpa [signPoly,cyclotomic_prime,i.val_lt] using he
  obtain ⟨i,j,hn⟩ := h
  exact hn ((hh i).trans (hh j).symm)

theorem signed_injective (U : Rotation X N) {σ : ZMod N → ℚ}
    (h : ∃ i j, σ i ≠ σ j) : Function.Injective (U.signed σ) := by
  obtain ⟨a,b,he⟩ := coprime_sign U.prime h
  have hh := congrArg (aeval (R:=ℚ) U.generator) he
  rw [map_add,map_mul,map_mul,kill_cyclotomic,mul_zero,zero_add,map_one] at hh
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hd := DFunLike.congr_fun hh x
  rw [Module.End.mul_apply,eval_signed,hx,map_zero,Module.End.one_apply] at hd
  exact hd.symm

end

def signedEquiv (U : Rotation X N) {σ : ZMod N → ℚ} (h : ∃ i j, σ i ≠ σ j) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofInjectiveEndo _ (U.signed_injective h)

end Rotation

end Paper
end
