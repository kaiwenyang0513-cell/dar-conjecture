module

public import Paper.RadialBump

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

namespace Zonoid
open Metric SupportSets
open scoped ContDiff Convolution

/-! ## Riemann sums of absolute linear forms -/

def zonal {n : ℕ} (v : Fin n → X) (w : X) := ∑ i, |⟪w,v i⟫|

def Approx (f : X → ℝ) (ε : ℝ) : Prop :=
  ∃ n : ℕ, ∃ v : Fin n → X, ∀ w : X, ‖w‖ = 1 → |f w - zonal v w| ≤ ε

def Limit (f : X → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → Approx f ε

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

variable {f g : X → ℝ} {ε δ : ℝ}

theorem Approx.zero : Approx (X:=X) (fun _ => 0) 0 :=
  ⟨0,Fin.elim0,by simp [zonal]⟩

theorem Approx.add (h : Approx f ε) (k : Approx g δ) :
    Approx (fun w => f w + g w) (ε + δ) := by
  obtain ⟨m,v,hv⟩ := h
  obtain ⟨n,u,hu⟩ := k
  refine ⟨m+n,Fin.append v u,fun w hw => ?_⟩
  have he : zonal (Fin.append v u) w = zonal v w + zonal u w := by
    simp only [zonal,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  rw [he,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hv w hw) (hu w hw))

theorem Limit.zero : Limit (X:=X) (fun _ => 0) :=
  fun _ h => ⟨0,Fin.elim0,fun _ _ => by simpa [zonal] using h.le⟩

theorem Limit.add (h : Limit f) (k : Limit g) : Limit (fun w => f w + g w) := by
  intro e he
  have hh := (h _ (half_pos he)).add (k _ (half_pos he))
  rwa [add_halves] at hh

theorem Limit.scale {c : ℝ} (h : Limit f) (hc : 0 < c) : Limit (fun w => c * f w) := by
  intro e he
  obtain ⟨n,v,hv⟩ := h (e/c) (div_pos he hc)
  refine ⟨n,fun i => c • v i,fun w hw => ?_⟩
  have heq : zonal (fun i => c • v i) w = c * zonal v w := by
    simp only [zonal,real_inner_smul_right,abs_mul,abs_of_pos hc,Finset.mul_sum]
  rw [heq,← mul_sub,abs_mul,abs_of_pos hc,mul_comm]
  exact (le_div_iff₀ hc).mp (hv w hw)

theorem Limit.sum {ι : Type*} {f : ι → X → ℝ} (T : Finset ι) (h : ∀ i ∈ T, Limit (f i)) :
    Limit (fun w => ∑ i ∈ T, f i w) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Limit.zero (X:=X))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

end

namespace Density

variable (χ : Density X) {ε : ℝ}

def part (a : X) (S : Set X) (w : X) := ∫ h in S, χ.ρ h * |⟪w,a+h⟫|

theorem part_one (a v : X) {S : Set X} (hs : MeasurableSet S)
    (hb : S ⊆ ball v ε) : Approx (χ.part a S) ((∫ h in S, χ.ρ h) * ε) := by
  let c := ∫ h in S, χ.ρ h
  have hc : 0 ≤ c := integral_nonneg (fun h => χ.nonneg h)
  refine ⟨1,fun _ => c • (a+v),fun w hw => ?_⟩
  simp only [zonal,Finset.univ_unique,Finset.sum_singleton,real_inner_smul_right,abs_mul,
    abs_of_nonneg hc,part]
  have he : c * |⟪w,a+v⟫| = ∫ x in S, χ.ρ x * |⟪w,a+v⟫| := (integral_mul_const _ _).symm
  rw [he,← integral_sub (χ.bar_integrable a w).integrableOn
    (χ.integrable.mul_const _).integrableOn,← integral_mul_const]
  apply (abs_integral_le_integral_abs).trans
  refine integral_mono_ae (((χ.bar_integrable a w).integrableOn.sub
    (χ.integrable.mul_const _).integrableOn).abs) (χ.integrable.mul_const _).integrableOn ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  simp only [← mul_sub,abs_mul,abs_of_nonneg (χ.nonneg x)]
  apply mul_le_mul_of_nonneg_left _ (χ.nonneg x)
  apply (abs_abs_sub_abs_le _ _).trans
  rw [← inner_sub_right,add_sub_add_left_eq_sub]
  have hh := mem_ball.mp (hb hx)
  rw [dist_eq_norm] at hh
  exact (abs_real_inner_le_norm _ _).trans (by rw [hw,one_mul];exact hh.le)

theorem part_cover (a : X) (T : Finset X) {S : Set X} (hs : MeasurableSet S)
    (hb : S ⊆ ⋃ v ∈ T, ball v ε) :
    Approx (χ.part a S) ((∫ h in S, χ.ρ h) * ε) := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have he : S = ∅ := by simpa using hb
    have eq : χ.part a ∅ = fun _ => 0 := by funext w;simp [part]
    simpa [he,eq] using (Approx.zero (X:=X))
  | @insert i T hi ih =>
    let A := S ∩ ball i ε
    have hm : MeasurableSet A := hs.inter isOpen_ball.measurableSet
    have ha : A ⊆ S := inter_subset_left
    have hu : S \ A ⊆ ⋃ v ∈ T, ball v ε := by
      rintro x ⟨hx,hxa⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp (hb hx)
      obtain ⟨hv,hxv⟩ := mem_iUnion.mp hv
      rcases Finset.mem_insert.mp hv with rfl|ht
      · exact False.elim (hxa ⟨hx,hxv⟩)
      exact mem_iUnion₂.mpr ⟨v,ht,hxv⟩
    have hh := (ih (hs.diff hm) hu).add (χ.part_one a i hm inter_subset_right)
    have he (w : X) : χ.part a (S \ A) w + χ.part a A w = χ.part a S w := by
      unfold part
      rw [setIntegral_sdiff hm (χ.bar_integrable a w).integrableOn ha,sub_add_cancel]
    simp_rw [he] at hh
    rwa [← add_mul,setIntegral_sdiff hm χ.integrable.integrableOn ha,sub_add_cancel] at hh

theorem limit (a : X) : Limit (χ.bar a) := by
  intro ε hε
  let S := closedBall (0:X) χ.R
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0:X) χ.R).elim_finite_subcover
    (fun v => ball v ε) (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self hε⟩)
  have hh := χ.part_cover a T measurableSet_closedBall hT
  have hz (x : X) (hx : x ∉ S) : χ.ρ x = 0 :=
    χ.vanishes x (le_of_not_ge (by simpa [S] using hx))
  have he : χ.part a S = χ.bar a := by
    funext w
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hz x hx,zero_mul])
  rwa [he,setIntegral_eq_integral_of_forall_compl_eq_zero hz,χ.mass,one_mul] at hh

end Density

end Zonoid

end Paper
end
