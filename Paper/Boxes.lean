module

public import Paper.Stability
public import Paper.Radial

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

/-! ## Explicit witnesses for all even dimensions -/

theorem symmetric_center (μ : Measure X) [μ.IsAddHaarMeasure]
    (h : MeasurableSet K) (he : ∀ x, -x ∈ K ↔ x ∈ K) : center μ K = 0 := by
  let f := K.indicator (fun x : X => x)
  have ho : ∀ x : X, f (-x) = -f x := by
    intro x
    by_cases hx : x ∈ K
    · simp [f,indicator_of_mem hx,indicator_of_mem ((he x).mpr hx)]
    · simp [f,indicator_of_notMem hx,indicator_of_notMem (mt (he x).mp hx)]
  have hh := integral_neg_eq_self f μ
  simp_rw [ho] at hh
  rw [integral_neg] at hh
  have hz : (2:ℝ) • (∫ x, f x ∂μ) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hh
  have hc := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  unfold f at hc
  rw [integral_indicator h] at hc
  rw [center,setAverage_eq,hc,smul_zero]

namespace Boxes
variable {n k : ℕ}

def box (w : Fin n → ℝ) : Set (Rn n) :=
  WithLp.ofLp ⁻¹' Icc (fun i => -(w i / 2)) (fun i => w i / 2)

theorem mem {w : Fin n → ℝ} {x : Rn n} :
    x ∈ box w ↔ ∀ i, |x i| ≤ w i / 2 := by
  constructor
  · intro h i; exact abs_le.mpr ⟨h.1 i,h.2 i⟩
  · intro h; exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem compact (w : Fin n → ℝ) : IsCompact (box w) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

theorem convex (w : Fin n → ℝ) : Convex ℝ (box w) :=
  (convex_Icc _ _).linear_preimage (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap

theorem vol {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    volume.real (box w) = ∏ i, w i := by
  rw [box,(PiLp.volume_preserving_ofLp (Fin n)).measureReal_preimage
      measurableSet_Icc.nullMeasurableSet, measureReal_def, Real.volume_Icc_pi_toReal]
  · apply Finset.prod_congr rfl
    intro i _
    ring
  · intro i
    dsimp
    linarith [hw i]

theorem solid {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) : Solid (box w) := by
  apply solid_of_pos (μ:=volume) (compact w) (convex w)
  rw [vol (fun i => (hw i).le)]
  exact Finset.prod_pos fun i _ => hw i

theorem aligned (w : Fin n → ℝ) : align volume (box w) = box w := by
  have hc : center volume (box w) = 0 := by
    apply symmetric_center volume (compact w).measurableSet
    intro x
    simp only [mem,PiLp.neg_apply,abs_neg]
  rw [align,hc,neg_zero,zero_vadd]

theorem inter (w v : Fin n → ℝ) :
    box w ∩ box v = box (fun i => min (w i) (v i)) := by
  ext x
  simp only [mem_inter_iff,mem,← forall_and]
  apply forall_congr'
  intro i
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (by norm_num : (0:ℝ)<2),
    le_div_iff₀ (by norm_num : (0:ℝ)<2),le_min_iff]

theorem sum (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) :
    box w + box v = box (fun i => w i + v i) := by
  ext x
  constructor
  · rintro ⟨u,hu,z,hz,rfl⟩
    apply mem.mpr
    intro i
    rw [PiLp.add_apply,add_div]
    exact (abs_add_le _ _).trans (add_le_add (mem.mp hu i) (mem.mp hz i))
  intro hx
  let u : Rn n := WithLp.toLp 2 (fun i => w i / (w i + v i) * x i)
  let z : Rn n := WithLp.toLp 2 (fun i => v i / (w i + v i) * x i)
  have bound : ∀ i (a : ℝ), 0 < a → |a / (w i + v i) * x i| ≤ a/2 := by
    intro i a ha
    have hs := add_pos (hw i) (hv i)
    rw [abs_mul,abs_of_pos (div_pos ha hs)]
    exact (mul_le_mul_of_nonneg_left (mem.mp hx i) (div_pos ha hs).le).trans_eq
      (by field_simp)
  refine mem_add.mpr ⟨u,mem.mpr (fun i => bound i _ (hw i)),z,
    mem.mpr (fun i => bound i _ (hv i)),?_⟩
  apply PiLp.ext
  intro i
  change w i / (w i + v i) * x i + v i / (w i + v i) * x i = x i
  rw [← add_mul,← add_div,div_self (add_pos (hw i) (hv i)).ne',one_mul]

def widths (k : ℕ) (a b : ℝ) (i : Fin (k+k)) :=
  Sum.elim (fun _ : Fin k => a) (fun _ : Fin k => b) (finSumFinEquiv.symm i)

theorem cases_widths {P : ℝ → ℝ → Prop} {a b : ℝ} (h₁ : P a b) (h₂ : P b a)
    (i : Fin (k+k)) : P (widths k a b i) (widths k b a i) := by
  unfold widths
  cases (finSumFinEquiv.symm i : Fin k ⊕ Fin k) with
  | inl _ => exact h₁
  | inr _ => exact h₂

theorem widths_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i, 0 < widths k a b i :=
  cases_widths (P:=fun x _ => 0 < x) (a:=a) (b:=b) ha hb

theorem prod_widths (k : ℕ) (a b : ℝ) :
    ∏ i, widths k a b i = a^k * b^k := by
  rw [← (finSumFinEquiv (m:=k) (n:=k)).prod_comp, Fintype.prod_sum_type]
  simp only [widths,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  simp

theorem const_volume (n : ℕ) {x : ℝ} (hx : 0 < x) :
    volume.real (box (fun _ : Fin n => x)) = x^n := by
  rw [vol (fun _ => hx.le)]
  simp

theorem example_x {x : ℝ} (hn : 0 < k+k) (hx : 0 < x) (hx' : x ≤ 1) :
    Example (k+k) (2*(1-x^(k+k))) ((1-x)^2/(2*x)) := by
  have hi := inv_pos.mpr hx
  have hxi : x ≤ x⁻¹ := hx'.trans (one_le_inv₀ hx |>.mpr hx')
  let w := widths k x⁻¹ x
  let v := widths k x x⁻¹
  have hw : ∀ i, 0 < w i := widths_pos hi hx
  have hv : ∀ i, 0 < v i := widths_pos hx hi
  have hw' : volume.real (box w) = 1 := by
    rw [vol (fun i => (hw i).le),prod_widths,← mul_pow,inv_mul_cancel₀ hx.ne',one_pow]
  have hv' : volume.real (box v) = 1 := by
    rw [vol (fun i => (hv i).le),prod_widths,← mul_pow,mul_inv_cancel₀ hx.ne',one_pow]
  refine ⟨_,_,bodyOfSolid (solid hw),bodyOfSolid (solid hv),hw',hv',?_,?_⟩
  · have he : (fun i => min (w i) (v i)) = fun _ => x :=
      funext (cases_widths (P:=fun a b => min a b = x) (min_eq_right hxi) (min_eq_left hxi))
    rw [dist_eq volume (solid hw) (solid hv) hw' hv',alignedOverlap,aligned,aligned,inter,he,
      const_volume _ hx]
  · have he : (fun i => w i + v i) = fun _ => x⁻¹+x :=
      funext (cases_widths (P:=fun a b => a+b = x⁻¹+x) (a:=x⁻¹) (b:=x) rfl (add_comm _ _))
    have hs := deficit_eq (X:=Rn (k+k)) volume
      (by rw [finrank_euclideanSpace_fin];exact hn.ne') (box w) (box v)
    rw [finrank_euclideanSpace_fin] at hs
    rw [hs,sum w v hw hv,he,const_volume _ (add_pos hi hx),pow_root hn.ne' (add_pos hi hx).le]
    field_simp
    ring

end Boxes

/-- A sequence is unnecessary. Continuity of the finite geometric sum at
one gives a counterexample to each proposed larger coefficient. -/
theorem larger_fails {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 1/(8*(n:ℝ)^2) < c) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (1-x)^2/(2*x) < c * (2*(1-x^n))^2 := by
  have hl : 1 < 8*c*(n:ℝ)^2 := by
    have hs := (div_lt_iff₀ (by positivity)).mp hc
    linarith
  have hf : Continuous (fun x : ℝ => 8*c*x*(Radial.geometric n x)^2) :=
    ((continuous_const.mul continuous_id).mul ((Radial.continuous_geometric n).pow 2))
  have he : ∀ᶠ x : ℝ in 𝓝[<] 1, 1 < 8*c*x*(Radial.geometric n x)^2 :=
    (hf.continuousWithinAt (x:=1) (s:=Iio 1)).eventually
      (lt_mem_nhds (by simpa only [mul_one,Radial.geometric_one] using hl))
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num) : ∀ᶠ x : ℝ in 𝓝 1, 0 < x).filter_mono
      nhdsWithin_le_nhds
  have hlt : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',h⟩ := (hpos.and (hlt.and he)).exists
  refine ⟨x,hx,hx',?_⟩
  have hg : Radial.geometric n x * (1-x) = 1-x^n := geom_sum_mul_neg _ _
  rw [div_lt_iff₀ (by positivity : 0 < 2*x),← hg]
  have hs := mul_lt_mul_of_pos_right h (sq_pos_of_pos (sub_pos.mpr hx'))
  nlinarith only [hs]

theorem dar_even_sharp : EvenSharpness := by
  intro n hn h
  obtain ⟨k,rfl⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro D h₀ h₂
    have hv : 0 < 1-D/2 := by linarith
    have hx := root_pos (k+k) hv
    have hx' : root (k+k) (1-D/2) ≤ 1 := Real.rpow_le_one hv.le (by linarith) (by positivity)
    have ex := Boxes.example_x hn hx hx'
    rwa [root_pow hn.ne' hv.le,show (2:ℝ)*(1-(1-D/2))=D by ring] at ex
  · intro ε hε
    obtain ⟨hx,hx',he⟩ := smallRoot hε
    have ex := Boxes.example_x hn hx hx'
    rw [he] at ex
    exact ex
  · intro c hc
    obtain ⟨x,hx,hx',hs⟩ := larger_fails hn hc
    exact ⟨_,_,mul_pos (by norm_num) (sub_pos.mpr
      (pow_lt_one₀ hx.le hx' hn.ne')),Boxes.example_x hn hx hx'.le,hs⟩

end Paper
end
