module

public import Paper.Foundation

@[expose] public section

section PartLex

/-!
Lexicographic dissection of Minkowski sums. A finite list of coordinate
functionals replaces the choice of a generic cost vector. The comparison
of two vectors is invariant under positive dilations.
-/
open Set Topology
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def wins : List (X →L[ℝ] ℝ) → X → Prop
  | [], _ => False
  | f :: l, x => 0 < f x ∨ (f x = 0 ∧ wins l x)

theorem wins_pos (l : List (X →L[ℝ] ℝ)) {x : X} (h : wins l x)
    {r : ℝ} (hr : 0 < r) : wins l (r • x) := by
  induction l with
  | nil => exact h.elim
  | cons f l ih =>
    rw [wins,map_smul,smul_eq_mul]
    rcases h with h | ⟨h0,h⟩
    · exact Or.inl (mul_pos hr h)
    · exact Or.inr ⟨by rw [h0,mul_zero],ih h⟩

theorem all_zero (l : List (X →L[ℝ] ℝ)) (x : X)
    (h1 : ¬wins l x) (h2 : ¬wins l (-x)) : ∀ f ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [wins] at h1
    rw [wins,map_neg] at h2
    have hle := not_lt.mp (fun hp => h1 (Or.inl hp))
    have hge := not_lt.mp (fun hp => h2 (Or.inl hp))
    have he : f x = 0 := by linarith
    intro g hg
    rcases List.mem_cons.mp hg with h|h
    · rw [h,he]
    · exact ih (fun hh => h1 (Or.inr ⟨he,hh⟩))
        (fun hh => h2 (Or.inr ⟨by linarith,hh⟩)) g h

theorem maximizer (l : List (X →L[ℝ] ℝ)) {S : Set X} (hk : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ wins l (y-x) := by
  induction l generalizing S with
  | nil => exact ⟨hne.choose,hne.choose_spec,fun _ _ => not_false⟩
  | cons f l ih =>
    obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hne f.continuous.continuousOn
    let F := {y | f y = f x}
    have hF : IsClosed F := isClosed_eq f.continuous continuous_const
    obtain ⟨z,hz,hh⟩ := ih (hk.inter_right hF) ⟨x,hx,rfl⟩
    refine ⟨z,hz.1,?_⟩
    intro y hy h
    have he : f z = f x := hz.2
    rw [wins,map_sub,he] at h
    rcases h with hp|⟨hp,h⟩
    · exact (not_lt_of_ge (hm hy)) (sub_pos.mp hp)
    · exact hh y ⟨hy,sub_eq_zero.mp hp⟩ h

variable [FiniteDimensional ℝ X]

def coords (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  List.ofFn (fun i => LinearMap.toContinuousLinearMap ((Module.finBasis ℝ X).coord i))

def positive (x : X) := wins (coords X) x

theorem positive.smul {x : X} (h : positive x) {r : ℝ} (hr : 0 < r) :
    positive (r • x) := wins_pos _ h hr

theorem tie {x : X} (h1 : ¬positive x) (h2 : ¬positive (-x)) : x = 0 := by
  apply (Module.finBasis ℝ X).ext_elem
  intro i
  rw [map_zero,Finsupp.zero_apply,← Module.Basis.coord_apply]
  exact all_zero _ _ h1 h2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

end Volumes
end ConvexVol
end

end PartLex

section PartCarriers

/-!
A point of a convex hull lies in a smaller hull all of whose points
allow only displacement directions available at the original point.
This does not require any theory of faces or of polytope triangulations.
-/
open Set
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
    {D S : Set X} {x y u v : X} {a b : ℝ}

def carries (D : Set X) (x u : X) : Prop :=
  ∀ z ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • (z-u) ∈ D

theorem shrink (hD : Convex ℝ D) (hx : x ∈ D) (hv : x + a • v ∈ D)
    (ha : 0 < a) (hb : 0 ≤ b) (hle : b ≤ a) : x + b • v ∈ D := by
  have hh := hD.add_smul_sub_mem hx hv (t := b/a)
    ⟨div_nonneg hb ha.le,(div_le_one ha).mpr hle⟩
  rwa [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ha.ne'] at hh

theorem carries_self (D : Set X) (x : X) : carries D x x := by
  intro z hz
  exact ⟨1,zero_lt_one,by simpa using hz⟩

theorem carriers (hD : Convex ℝ D) (hx : x ∈ D) : Convex ℝ {u | carries D x u} := by
  intro u hu v hv a b ha hb ht z hz
  obtain ⟨s,hs,h1⟩ := hu z hz
  obtain ⟨t,ht',h2⟩ := hv z hz
  have hp := lt_min hs ht'
  refine ⟨_,hp,?_⟩
  have hm := hD (shrink hD hx h1 hs hp.le (min_le_left s t))
    (shrink hD hx h2 ht' hp.le (min_le_right s t)) ha hb ht
  convert hm using 1
  have h3 := Convex.combo_self ht x
  have h4 := Convex.combo_self ht z
  nth_rw 1 [← h3,← h4]
  module

theorem blend_carries (hD : Convex ℝ D) (hy : y ∈ D) (hu : carries D x u)
    (ha : 0 < a) (hb : 0 < b) (ht : a+b=1) : carries D (a • x + b • y) u := by
  intro z hz
  obtain ⟨s,hs,h1⟩ := hu z hz
  refine ⟨_,mul_pos ha hs,?_⟩
  convert hD h1 hy ha.le hb.le ht using 1
  module

/-- A suitable subhull, specified by a subset of the original generators. -/
theorem subhull (hx : x ∈ convexHull ℝ S) : ∃ T ⊆ S, x ∈ convexHull ℝ T ∧
    ∀ u ∈ convexHull ℝ T, carries (convexHull ℝ S) x u := by
  let D := convexHull ℝ S
  let T := fun x => {p ∈ S | carries D x p}
  have hD : Convex ℝ D := convex_convexHull _ _
  have hsub : S ⊆ {x | x ∈ D ∧ x ∈ convexHull ℝ (T x)} := by
    intro y hy
    exact ⟨subset_convexHull ℝ S hy,subset_convexHull ℝ (T y) ⟨hy,carries_self _ _⟩⟩
  have hc : Convex ℝ {x | x ∈ D ∧ x ∈ convexHull ℝ (T x)} := by
    apply convex_iff_forall_pos.mpr
    intro u hu v hv a b ha hb ht
    let w := a • u + b • v
    have h1 : T u ⊆ T w := fun _ hp =>
      ⟨hp.1,blend_carries hD hv.1 hp.2 ha hb ht⟩
    have h2 : T v ⊆ T w := by
      intro p hp
      refine ⟨hp.1,?_⟩
      unfold w
      rw [add_comm]
      exact blend_carries hD hu.1 hp.2 hb ha ((add_comm b a).trans ht)
    exact ⟨hD hu.1 hv.1 ha.le hb.le ht,(convex_convexHull ℝ (T w))
      (convexHull_mono h1 hu.2) (convexHull_mono h2 hv.2) ha.le hb.le ht⟩
  refine ⟨T x,fun _ hp => hp.1,(convexHull_min hsub hc hx).2,fun u hu => ?_⟩
  exact convexHull_min (show T x ⊆ {p | carries D x p} from fun _ hp => hp.2)
    (carriers hD hx) hu

end Volumes
end ConvexVol
end

end PartCarriers

open Set
open scoped Pointwise
noncomputable section
namespace ConvexVol.Volumes
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

section
variable (α β : ℝ)
def mix (U V : Set X) : Set X := image2 (fun x y => α • x + β • y) U V

theorem compact_mix {U V : Set X} (hU : IsCompact U) (hV : IsCompact V) :
    IsCompact (mix α β U V) := by
  unfold mix
  rw [← image_prod]
  exact (hU.prod hV).image ((continuous_const.smul continuous_fst).add
    (continuous_const.smul continuous_snd))
end

theorem mix_as_sum (P Q : Set X) (a b : ℝ) : mix a b P Q = a • P + b • Q := by
  ext z
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact add_mem_add (mem_smul_set.mpr ⟨u,hu,rfl⟩) (mem_smul_set.mpr ⟨v,hv,rfl⟩)
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact mem_image2.mpr ⟨u,hu,v,hv,rfl⟩

end ConvexVol.Volumes
end
