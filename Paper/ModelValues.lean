module

public import Paper.ProductOverlap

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

open Oblique
variable {E F : Submodule ℝ X} {U W : Set X} {b : Bool} {r : ℝ}

/-! ## The converse computation for either volume or the exponential minimum -/

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem nested (hk : Window K) (hl : Window L) (hr : 0 < r) (he : L = r • K) :
    K ⊆ L ∨ L ⊆ K := by
  rcases le_total r 1 with ht|ht
  · right
    rw [he]
    rintro _ ⟨x,hx,rfl⟩
    exact hk.convex.smul_mem_of_zero_mem (interior_subset hk.zero) hx ⟨hr.le,ht⟩
  left
  have he' : K = r⁻¹ • L := by rw [he,inv_smul_smul₀ hr.ne']
  rw [he']
  rintro _ ⟨x,hx,rfl⟩
  exact hl.convex.smul_mem_of_zero_mem (interior_subset hl.zero) hx
    ⟨(inv_pos.mpr hr).le,inv_le_one_of_one_le₀ ht⟩

theorem Model.maximal (h : Model b K L) (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : Window K) (hl : Window L) : overlap μ K L = μ.real (K ∩ L) := by
  rcases h with ⟨r,hr,he⟩|⟨E,F,U,W,r,hc,_,_,hr,hr',hu,hw,rfl,rfl⟩
  · obtain ⟨_,h₁,h₂⟩ := overlap_limits μ hk.compact hl.compact hk.full hl.full
    refine le_antisymm ?_ (inter_le_overlap μ hk.compact L)
    rcases nested hk hl hr he with h|h
    · rwa [inter_eq_self_of_subset_left h]
    rwa [inter_eq_self_of_subset_right h]
  exact product_maximal μ hc hu hw ⟨hr,hr'.le⟩

theorem Model.value (h : Model b K L) (hd : d ≠ 0) (hk : Window K) (hl : Window L)
    (Z : Set X → ℝ) (hp : ∀ D, Window D → 0 < Z D)
    (hs : ∀ D : Set X, ∀ r : ℝ, 0 < r → Z (r • D) = r^d*Z D)
    (hj : ∀ {E F : Submodule ℝ X} {U W : Set X} {r : ℝ}, IsCompl E F →
      Factor b E U → Factor b F W → 0 < r → Z (U+r • W) = r^Module.finrank ℝ F * Z (U+W)) :
    root d (Z (K+L)) = rhs d (Z K) (Z L) (Z (K ∩ L)) := by
  rcases h with ⟨a,ha,he⟩|⟨E,F,U,W,r,hc,_,_,hr,hr',hu,hw,rfl,rfl⟩
  · have hm : rhs d (Z K) (Z L) (Z (K ∩ L)) = root d (Z K) + root d (Z L) := by
      unfold rhs
      rcases nested hk hl ha he with h|h
      · rw [inter_eq_self_of_subset_left h,mul_div_cancel_left₀ _ (hp K hk).ne']
      rw [inter_eq_self_of_subset_right h,mul_div_cancel_right₀ _ (hp L hl).ne',add_comm]
    rw [hm,he,add_dilate hk.convex ha.le,hs K _ (by positivity),hs K a ha,
      root_mul _ (by positivity) (hp K hk).le,root_mul _ (by positivity) (hp K hk).le,
      pow_root hd (by positivity),pow_root hd ha.le,add_mul,one_mul]
  have h₀ := hp _ (window_join hc hu hw)
  have he : Z (U+r • W) * Z (r • U+W) = r^d*Z (U+W)^2 := by
    rw [hj hc hu hw hr,add_comm (r • U),hj hc.symm hw hu hr,add_comm W U,
      ← Submodule.finrank_add_eq_of_isCompl hc,pow_add]
    ring
  rw [product_sum hu hw hr.le,product_inter hc hu hw ⟨hr,hr'.le⟩,hs _ _ (by positivity),
    hs _ _ hr,rhs,he,show r^d*Z (U+W)^2/(r^d*Z (U+W)) = Z (U+W) by field_simp,
    root_mul _ (by positivity) h₀.le,root_mul _ (by positivity) h₀.le,
    pow_root hd (by positivity),pow_root hd hr.le]
  ring

theorem Model.weighted (h : Model b K L) (μ : Measure X) [μ.IsAddHaarMeasure]
    (hd : d ≠ 0) (hk : Window K) (hl : Window L) :
    root d (psi μ (K+L)) = rhs d (psi μ K) (psi μ L) (psi μ (K ∩ L)) :=
  h.value hd hk hl (psi μ) (fun _ => psi_pos μ) (fun D _ => Tilt.scale μ D)
    (fun hc hu hw => psi_scaled_join μ hc hu hw)

theorem Model.ordinary (h : Model b K L) (μ : Measure X) [μ.IsAddHaarMeasure]
    (hd : d ≠ 0) (hk : Window K) (hl : Window L) :
    root d (μ.real (K+L)) = rhs d (μ.real K) (μ.real L) (μ.real (K ∩ L)) :=
  h.value hd hk hl μ.real (fun _ h => h.pos μ) (fun D _ hr => scaled_volume μ D hr.le)
    (fun hc hu hw => volume_scaled_join μ hc hu hw)

end Paper
end
