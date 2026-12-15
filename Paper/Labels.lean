module

public import Paper.Lifts
public import Paper.ContactFamily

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

/-! ## The three exponential labels of Proposition 4.2 -/

inductive Side
  | left | right | total
  deriving DecidableEq

open Side

abbrev Atom (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :=
  (X →L[ℝ] ℝ) × ℝ × ℝ
abbrev Family (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (m : ℕ) :=
  Fin (m+1) → Atom X

def scale (s : ℝ) : Side → ℝ
  | left => s-1
  | right => 1
  | total => s

def cost (s : ℝ) : Side → ℝ
  | total => (coeff s)^(1/s)
  | _ => 1

def power (s : ℝ) : Side → ℝ
  | left => 1
  | right => s-1
  | total => (s-1)/s

def base (s : ℝ) (j : ℕ) (o : Side) := scale s o ^ j * cost s o

def shift (a b : ℝ) : Side → ℝ
  | left => a
  | right => b
  | total => a+b

def logValue (s : ℝ) (o : Side) (A : Atom X) (x : X) :=
  power s o * (A.1 x + shift A.2.1 A.2.2 o)

def logRoot (s : ℝ) (j : ℕ) (o : Side) (A : Atom X) (x : X) :=
  (log (base s j o) + logValue s o A x) / ((j:ℝ)+1)

def value (s : ℝ) (o : Side) (F : Family X m) (x : X) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => exp (logValue s o (F i) x))

def rooted (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (x : X) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => exp (logRoot s j o (F i) x))

theorem scale_pos (hs : 1 < s) (o : Side) : 0 < scale s o := by
  cases o with
  | left => exact sub_pos.mpr hs
  | right => exact zero_lt_one
  | total => exact zero_lt_one.trans hs

theorem cost_pos (hs : 1 < s) (o : Side) : 0 < cost s o := by
  cases o with
  | total => exact rpow_pos_of_pos (coeff_pos hs) _
  | _ => exact zero_lt_one

theorem base_pos (hs : 1 < s) (j : ℕ) (o : Side) : 0 < base s j o :=
  mul_pos (pow_pos (scale_pos hs o) _) (cost_pos hs o)

theorem log_coeff (hs : 1 < s) :
    log (coeff s) = s*log s - (s-1)*log (s-1) := by
  have h₁ := zero_lt_one.trans hs
  have h₂ := sub_pos.mpr hs
  rw [coeff,log_div (by positivity) (by positivity),log_rpow h₁,log_rpow h₂]

theorem base_identity (hs : 1 < s) (j : ℕ) :
    s * log (base s j total) = ((j:ℝ)+1)*log (coeff s) +
      (s-1)*log (base s j left) + log (base s j right) := by
  have h₁ := zero_lt_one.trans hs
  have h₂ := coeff_pos hs
  simp only [base,scale,cost,mul_one,one_pow,log_one,log_mul (pow_pos h₁ j).ne'
    (rpow_pos_of_pos h₂ (1/s)).ne',log_rpow h₂,log_pow,log_coeff hs]
  field_simp
  ring

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem root_identity (hs : 1 < s) (j : ℕ) (A : Atom X) (x y : X) :
    s * logRoot s j total A (x+y) =
    log (coeff s) + (s-1)*logRoot s j left A x + logRoot s j right A y := by
  have hl : s * logValue s total A (x+y) =
      (s-1)*logValue s left A x + logValue s right A y := by
    have hp := zero_lt_one.trans hs
    simp only [logValue,power,map_add,shift]
    field_simp
    ring
  simp only [logRoot]
  field_simp
  linarith only [base_identity hs j,hl]

theorem atom_le (hs : 1 < s) (j : ℕ) (A : Atom X) (x y : X) :
    exp (logRoot s j total A (x+y)) ≤
    exp (logRoot s j left A x) + exp (logRoot s j right A y) := by
  have hp := zero_lt_one.trans hs
  have h := (Scalar.first hs (exp_pos (logRoot s j left A x))
    (exp_pos (logRoot s j right A y))).1
  apply (Real.rpow_le_rpow_iff (exp_pos _).le (by positivity) hp).mp
  apply le_trans _ h
  rw [← Real.exp_mul,← Real.exp_mul,mul_comm _ s,root_identity hs,
    Real.exp_add,Real.exp_add,Real.exp_log (coeff_pos hs),mul_comm (s-1)]

theorem root_le (hs : 1 < s) (j : ℕ) (F : Family X m) (x y : X) :
    rooted s j total F (x+y) ≤ rooted s j left F x + rooted s j right F y := by
  apply Finset.sup'_le
  intro i hi
  exact (atom_le hs j (F i) x y).trans (add_le_add
    (Finset.le_sup' (fun k => exp (logRoot s j left (F k) x)) hi)
    (Finset.le_sup' (fun k => exp (logRoot s j right (F k) y)) hi))

theorem value_pos (s : ℝ) (o : Side) (F : Family X m) (x : X) : 0 < value s o F x :=
  (exp_pos _).trans_le (Finset.le_sup' (fun k => exp (logValue s o (F k) x)) (Finset.mem_univ 0))

theorem rooted_pos (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (x : X) : 0 < rooted s j o F x :=
  (exp_pos _).trans_le (Finset.le_sup' (fun k => exp (logRoot s j o (F k) x)) (Finset.mem_univ 0))

theorem atom_pow (hs : 1 < s) (j : ℕ) (o : Side) (A : Atom X) (x : X) :
    exp (logRoot s j o A x) ^ (j+1) = base s j o * exp (logValue s o A x) := by
  rw [← exp_nat_mul,logRoot,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity),
    exp_add,exp_log (base_pos hs j o)]

theorem root_power (hs : 1 < s) (j : ℕ) (o : Side) (F : Family X m) (x : X) :
    rooted s j o F x ^ (j+1) = base s j o * value s o F x := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => exp (logRoot s j o (F i) x))
    rw [rooted,he,atom_pow hs]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => exp (logValue s o (F k) x)) hi) (base_pos hs j o).le
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => exp (logValue s o (F i) x))
  rw [value,he,← atom_pow hs]
  exact pow_le_pow_left₀ (exp_pos _).le (Finset.le_sup' (fun k => exp (logRoot s j o (F k) x)) hi) _

end Label

end Paper
end
