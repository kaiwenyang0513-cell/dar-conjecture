module

public import Paper.JohnBound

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

open Metric
namespace John
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The John ellipsoid respects all orthogonal symmetries -/

variable {N : ℕ} [NeZero N] {U : Rotation X N} {A : Endo X} {c : X}

theorem isometry_det (f : X ≃ₗᵢ[ℝ] X) : |LinearMap.det f.toLinearMap| = 1 := by
  have he : (LinearMap.adjoint f.toLinearMap).comp f.toLinearMap = LinearMap.id := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left]
    exact f.inner_map_map x y
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp,det_adjoint,LinearMap.det_id,← sq,← sq_abs] at h
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [h,one_pow])

theorem Optimal.invariant (h : Optimal D c A) (hd : Convex ℝ D) (hu : U.Invariant D) :
    c = 0 ∧ U.Invariant (A '' ballRef X) := by
  have h' (i : ZMod N) : U.move i c = c ∧ U.move i '' (A '' ballRef X) = A '' ballRef X := by
    let f := U.move i
    have hf : Fits D (f c) (f.toLinearMap.comp A) := by
      intro x hx
      rw [LinearMap.comp_apply]
      change f c + f (A x) ∈ D
      rw [← map_add]
      exact hu.mem _ (h.fits x hx)
    have he : |LinearMap.det (f.toLinearMap.comp A)| = |LinearMap.det A| := by
      rw [LinearMap.det_comp,abs_mul,isometry_det,one_mul]
    rw [image_image]
    exact h.unique hd hf he
  exact ⟨U.fixed _ (fun i => (h' i).1),fun i => (h' i).2⟩

theorem height (hs : A.IsSymmetric) (x : X) :
    ht (A '' ballRef X) x = ‖A x‖ := by
  rw [← ball_height (A x),ht,ht,image_image]
  simp_rw [hs x]

omit [FiniteDimensional ℝ X] in
theorem rotated_height {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X ≃ₗᵢ[ℝ] Y) (D : Set X) (x : X) :
    ht (f '' D) (f x) = ht D x := by
  rw [ht,ht,image_image]
  simp_rw [f.inner_map_map]

theorem commute_square (hs : A.IsSymmetric) (f : X ≃ₗᵢ[ℝ] X)
    (h : f '' (A '' ballRef X) = A '' ballRef X) (x : X) :
    A (A (f x)) = f (A (A x)) := by
  have hn (y : X) : ‖A (f y)‖ = ‖A y‖ := by
    have he := rotated_height f (A '' ballRef X) y
    rwa [h,height hs,height hs] at he
  apply ext_inner_right ℝ
  intro z
  obtain ⟨y,rfl⟩ := f.surjective z
  rw [f.inner_map_map,hs,hs (A x)]
  have he := congrArg (fun z : ℝ => z^2) (hn (x+y))
  simp only [map_add,norm_add_sq_real,hn] at he
  linarith

omit [FiniteDimensional ℝ X] in
theorem axes_plus_injective {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {r : ℝ} (hr : 0 < r) {v : X}
    (hv : axes b a v + r • v = 0) : v = 0 := by
  apply b.repr.injective
  ext i
  have h := congrArg (fun x : X => ⟪b i,x⟫) hv
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,
    ← axes_symmetric b a (b i) v,axes_apply,real_inner_smul_left,← add_mul] at h
  rw [b.repr_apply_apply,b.repr_apply_apply,inner_zero_right]
  exact (mul_eq_zero.mp h).resolve_left (add_pos (ha i) hr).ne'

theorem axes_commute {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (f : X ≃ₗᵢ[ℝ] X)
    (h : f '' (axes b a '' ballRef X) = axes b a '' ballRef X) (x : X) :
    axes b a (f x) = f (axes b a x) := by
  have he : (axes b a).comp f.toLinearMap = f.toLinearMap.comp (axes b a) := by
    apply b.toBasis.ext
    intro i
    change axes b a (f (b i)) = f (axes b a (b i))
    have hu := commute_square (axes_symmetric b a) f h (b i)
    rw [axes_apply,map_smul,axes_apply,map_smul,map_smul] at hu
    rw [axes_apply,map_smul]
    apply sub_eq_zero.mp
    apply axes_plus_injective b ha (ha i)
    rw [map_sub,map_smul,hu,smul_sub]
    abel
  exact DFunLike.congr_fun he x

/-- The positive definite representative is recorded by an orthonormal
eigenbasis with strictly positive eigenvalues. -/
theorem equivariant (hd : Window D) (hu : U.Invariant D) (hn : 0 < d) :
    ∃ e : X ≃L[ℝ] X, 0 < LinearMap.det (e : Endo X) ∧
      (∃ (b : OrthonormalBasis (Fin d) ℝ X) (a : Fin d → ℝ),
        (∀ i, 0 < a i) ∧ (e : Endo X) = axes b a) ∧
      Optimal D 0 (e : Endo X) ∧ (∀ i x, e (U.move i x) = U.move i (e x)) ∧
      e '' ballRef X ⊆ D ∧ D ⊆ (d:ℝ) • (e '' ballRef X) := by
  obtain ⟨c,b,a,ha,h⟩ := positive_optimal hd
  obtain ⟨hc,hi⟩ := h.invariant hd.convex hu
  subst c
  let e := (invertible h.det).toContinuousLinearEquiv
  have he : (e : Endo X) = axes b a := invertible_map h.det
  refine ⟨e,?_,⟨b,a,ha,he⟩,by rw [he];exact h,?_,?_,?_⟩
  · rw [he,det_axes]
    exact Finset.prod_pos fun i _ => ha i
  · intro i x
    change (e : Endo X) (U.move i x) = U.move i ((e : Endo X) x)
    rw [he]
    exact axes_commute b ha _ (hi i) x
  · rintro _ ⟨x,hx,rfl⟩
    have hh := h.fits x (mem_closedBall_zero_iff.mp hx)
    rwa [zero_add,← he] at hh
  intro y hy
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hn
  have hmem : e.symm y ∈ pull D 0 (axes b a) := by
    change 0 + axes b a (e.symm y) ∈ D
    rw [zero_add,← he]
    exact (e.apply_symm_apply y).symm ▸ hy
  have hb := (h.position hd.convex).bound hn hmem
  refine ⟨_,⟨(d:ℝ)⁻¹ • e.symm y,mem_closedBall_zero_iff.mpr ?_,rfl⟩,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact hb
  rw [map_smul,e.apply_symm_apply]
  exact smul_inv_smul₀ hp.ne' _

end John

end Paper
end
