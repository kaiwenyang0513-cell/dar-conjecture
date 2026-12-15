module

public import Paper.Scalar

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

/-! ## Equivalence and sharpness for the manuscript's parameter s -/
namespace Scalar

variable {n : ℕ} {A B I V s : ℝ}

theorem denominator (hm : 0 < I) (ha : I ≤ A) (hb : I ≤ B)
    (h : rhs n A B I ≤ root n V) : 2*root n I ≤ root n V := by
  rw [two_mul]
  have hp := hm.trans_le ha
  exact (add_le_add le_rfl (root_mono n hm.le ((le_div_iff₀ hm).mpr
    (mul_le_mul ha hb hm.le hp.le)))).trans h

theorem rhs_le (hm : 0 < I) (ha : 0 < A) (hb : 0 < B) :
    rhs n A B I ≤ root n V ↔ root n (A*B) ≤ root n I * (root n V-root n I) := by
  have hi := root_pos n hm
  rw [rhs]
  have he : root n (A*B/I) = root n (A*B) / root n I := Real.div_rpow (by positivity) hm.le _
  rw [he,← le_sub_iff_add_le',div_le_iff₀ hi,mul_comm (root n V - root n I)]

theorem cost_pow (hn : n ≠ 0) (hm : 0 < I) (hv : 0 < V) (s : ℝ) :
    cost (root n V) (root n I) s ^ n = V^s * I^(2-s) / coeff s^n := by
  have hp : ∀ z : ℝ, 0 < z → ∀ r : ℝ, (root n z ^ r)^n = z^r := by
    intro z hz r
    rw [← Real.rpow_mul_natCast (root_pos n hz).le,mul_comm r,Real.rpow_natCast_mul
      (root_pos n hz).le,root_pow hn hz.le]
  rw [cost,div_pow,mul_pow,hp _ hv,hp _ hm]

theorem cost_pos (hm : 0 < I) (hv : 0 < V) (hs : 1 < s) (n : ℕ) :
    0 < cost (root n V) (root n I) s :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (root_pos _ hv) _)
    (Real.rpow_pos_of_pos (root_pos _ hm) _)) (coeff_pos hs)

theorem fixed_iff (hn : n ≠ 0) (hm : 0 < I) (hv : 0 < V) (ha : 0 < A)
    (hb : 0 < B) (hs : 1 < s) :
    coeff s^n * A * B ≤ V^s * I^(2-s) ↔ root n (A*B) ≤ cost (root n V) (root n I) s := by
  rw [← pow_le_pow_iff_left₀ (root_pos n (mul_pos ha hb)).le (cost_pos hm hv hs n).le hn,
    root_pow hn (mul_pos ha hb).le,cost_pow hn hm hv,le_div_iff₀ (pow_pos (coeff_pos hs) _),
    mul_comm (A*B),mul_assoc]

theorem family_iff (hn : n ≠ 0) (hm : 0 < I) (hv : 0 < V) (ha : 0 < A)
    (hb : 0 < B) (h₂ : 2*root n I ≤ root n V) :
    rhs n A B I ≤ root n V ↔
      ∀ s ∈ Ioo (1:ℝ) 2, coeff s^n * A * B ≤ V^s * I^(2-s) := by
  rw [rhs_le hm ha hb,isGLB_iff_le_iff.mp (glb (root_pos n hm) h₂)]
  constructor
  · exact fun h s hs => (fixed_iff hn hm hv ha hb hs.1).mpr (h (mem_image_of_mem _ hs))
  intro h y hy
  obtain ⟨s,hs,rfl⟩ := hy
  exact (fixed_iff hn hm hv ha hb hs.1).mp (h _ hs)

theorem equality_iff (hn : n ≠ 0) (hm : 0 < I) (hv : 0 < V) (ha : I ≤ A)
    (hb : I ≤ B) (hs : 1 < s) (h : rhs n A B I ≤ root n V) :
    V^s * I^(2-s) = coeff s^n * A * B ↔
      root n V = rhs n A B I ∧ root n I = (s-1)*(root n V-root n I) := by
  have hi := root_pos n hm
  have hx := hm.trans_le ha
  have hy := hm.trans_le hb
  have hlt : root n I < root n V := by linarith only [denominator hm ha hb h,hi]
  have h₁ := (rhs_le hm hx hy).mp h
  obtain ⟨h₂,h₃⟩ := cost_bound hs hi hlt
  have he : root n V = rhs n A B I ↔ root n I * (root n V-root n I) = root n (A*B) := by
    have hu : root n (A*B/I) = root n (A*B) / root n I := Real.div_rpow (by positivity) hm.le _
    rw [rhs,hu,← sub_eq_iff_eq_add',eq_div_iff hi.ne',mul_comm]
  have hq : cost (root n V) (root n I) s = root n (A*B) ↔
      V^s * I^(2-s) = coeff s^n * A * B := by
    rw [← pow_left_inj₀ (cost_pos hm hv hs n).le (root_pos n (mul_pos hx hy)).le hn,
      cost_pow hn hm hv,root_pow hn (mul_pos hx hy).le,div_eq_iff (pow_pos (coeff_pos hs) n).ne',
      mul_comm (A*B),mul_assoc (coeff s^n)]
  rw [← hq,he,← h₃]
  exact ⟨fun hh => ⟨le_antisymm (h₂.trans_eq hh) h₁,
    le_antisymm (hh.trans_le h₁) h₂⟩,fun hh => hh.2.trans hh.1⟩

end Scalar

end Paper
end
