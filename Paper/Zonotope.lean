module

public import Paper.Design
public import Paper.Faces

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

/-! ## From uniform support approximation to convergence of sets -/

open ConvexVol.Radial
omit [MeasurableSpace X] [BorelSpace X]

def rod (v : X) := (fun a : ℝ => a • v) '' Icc (-1:ℝ) 1
def poly {n : ℕ} (v : Fin n → X) := ∑ i, rod (v i)

section
omit [FiniteDimensional ℝ X]

theorem rod_rep (v : X) : Represents (rod v) (fun w => |⟪w,v⟫|) := by
  refine ⟨isCompact_Icc.image (continuous_id.smul continuous_const),
    (convex_Icc _ _).linear_image (LinearMap.toSpanSingleton ℝ X v),?_,?_⟩
  · rintro u _ ⟨t,ht,rfl⟩
    rw [real_inner_smul_right]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)
  intro w
  rcases le_total 0 ⟪w,v⟫ with hw|hw
  · exact ⟨v,⟨1,by simp,one_smul ..⟩,(abs_of_nonneg hw).symm⟩
  exact ⟨-v,⟨-1,by simp,neg_one_smul ..⟩,by rw [inner_neg_right,abs_of_nonpos hw]⟩

theorem sum_rep {ι : Type*} (T : Finset ι) (v : ι → X) :
    Represents (∑ i ∈ T, rod (v i)) (fun w => ∑ i ∈ T, |⟪w,v i⟫|) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Represents ({0}:Set X) (fun _ => 0)
    exact ⟨isCompact_singleton,convex_singleton _,fun x y hy => by simp [mem_singleton_iff.mp hy],
      fun x => ⟨0,rfl,inner_zero_right _⟩⟩
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (rod_rep _).sum ih

theorem poly_rep {n : ℕ} (v : Fin n → X) : Represents (poly v) (zonal v) :=
  sum_rep _ _

theorem poly_hom {n : ℕ} (v : Fin n → X) : Hom (zonal v) := by
  intro t ht w
  simp only [zonal,real_inner_smul_left,abs_mul,abs_of_nonneg ht,Finset.mul_sum]

theorem grow {f g : X → ℝ} (hf : Hom f) (hg : Hom g) {ε : ℝ}
    (h : ∀ w : X, ‖w‖ = 1 → |f w-g w| ≤ ε) (w : X) : |f w-g w| ≤ ε * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl|hn
  · simp [hf.zero,hg.zero]
  have hw := norm_pos_iff.mpr hn
  have he : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hw.ne']
  have hh := h _ he
  rw [hf _ (inv_nonneg.mpr hw.le),hg _ (inv_nonneg.mpr hw.le),← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hw),inv_mul_eq_div] at hh
  exact (div_le_iff₀ hw).mp hh

end

theorem near {f g : X → ℝ} (hf : Represents K f) (hg : Represents L g) {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ w : X, f w ≤ g w + ε * ‖w‖) :
    ∀ x ∈ K, ∃ y ∈ L, dist x y ≤ ε := by
  intro x hx
  have hi : x ∈ L + ε • ballRef X := by
    rw [(hg.sum ((represents_solid ball_window.toSolid).scale he)).eq_window]
    intro w
    simp only [ball_height]
    exact (hf.upper w x hx).trans (h w)
  obtain ⟨y,hy,_,⟨v,hv,rfl⟩,rfl⟩ := hi
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_of_le_one_right he (mem_closedBall_zero_iff.mp hv)

theorem distance_bound {n : ℕ} (v : Fin n → X) (hk : Solid K) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ w : X, ‖w‖ = 1 → |ht K w - zonal v w| ≤ ε) :
    hausdorffDist (poly v) K ≤ ε := by
  have hh := grow (fun _ ht w => hk.hom ht w) (poly_hom v) h
  refine hausdorffDist_le_of_mem_dist he (near (poly_rep v) (represents_solid hk) he
    (fun w => ?_)) (near (represents_solid hk) (poly_rep v) he (fun w => ?_))
  · linarith [(abs_le.mp (hh w)).1]
  linarith [(abs_le.mp (hh w)).2]

theorem Limit.hausdorff (h : Limit (ht D)) (hd : Solid D) :
    ∃ (n : ℕ → ℕ) (v : ∀ i, Fin (n i) → X),
    Tendsto (fun i => hausdorffDist (poly (v i)) D) atTop (𝓝 0) := by
  choose n v hv using fun i : ℕ => h (1/(i+1:ℝ)) (by positivity)
  exact ⟨n,v,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => hausdorffDist_nonneg)
    (fun i => distance_bound _ hd (by positivity) (hv i))⟩

end Zonoid

end Paper
end
