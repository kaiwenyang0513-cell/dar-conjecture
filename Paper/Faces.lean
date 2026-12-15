module

public import Paper.Summand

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

/-! ## Exposed faces and local changes of a support function -/

def face (D : Set X) (u : X) := {x ∈ D | ⟪u,x⟫ = ht D u}

namespace Face

omit [MeasurableSpace X] [BorelSpace X]

variable {x y u v : X} {a : ℝ}

section
omit [FiniteDimensional ℝ X]

theorem mem_iff : x ∈ face K u ↔ x ∈ K ∧ ⟪u,x⟫ = ht K u := Iff.rfl

theorem compact (hk : IsCompact K) (u : X) : IsCompact (face K u) :=
  hk.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem closed_graph (hk : Solid K) : IsClosed {p : X × X | p.2 ∈ face K p.1} :=
  (hk.compact.isClosed.preimage continuous_snd).inter
    (isClosed_eq (continuous_fst.inner continuous_snd) (hk.continuous.comp continuous_fst))

theorem convex (hk : Convex ℝ K) (u : X) : Convex ℝ (face K u) := by
  rintro x ⟨hx,he⟩ y ⟨hy,hh⟩ a b ha hb hab
  refine ⟨hk hx hy ha hb hab,?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,he,hh,← add_mul,hab,one_mul]

theorem height_scale (hk : Solid K) (ha : 0 ≤ a) (u : X) :
    ht (a • K) u = a * ht K u :=
  congrFun ((represents_solid hk).scale ha).height u

theorem add_mem (hk : Solid K) (hl : Solid L) (hx : x ∈ face K u) (hy : y ∈ face L u) :
    x+y ∈ face (K+L) u := by
  exact ⟨add_mem_add hx.1 hy.1,by rw [inner_add_right,hx.2,hy.2,height_sum hk hl]⟩

theorem decompose (hk : Solid K) (hl : Solid L) (hx : x ∈ K) (hy : y ∈ L)
    (h : x+y ∈ face (K+L) u) : x ∈ face K u ∧ y ∈ face L u := by
  have he := h.2
  rw [height_sum hk hl,inner_add_right] at he
  have h₁ := hk.le u hx
  have h₂ := hl.le u hy
  exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩

theorem sum (hk : Solid K) (hl : Solid L) (u : X) : face (K+L) u = face K u + face L u := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz.1
    obtain ⟨h₁,h₂⟩ := decompose hk hl hx hy hz
    exact add_mem_add h₁ h₂
  rintro ⟨x,hx,y,hy,rfl⟩
  exact add_mem hk hl hx hy

theorem scale (hk : Solid K) (ha : 0 < a) (u : X) : face (a • K) u = a • face K u := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    rw [real_inner_smul_right,height_scale hk ha.le] at he
    exact mem_smul_set.mpr ⟨x,⟨hx,mul_left_cancel₀ ha.ne' he⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨mem_smul_set.mpr ⟨x,hx.1,rfl⟩,by
    rw [real_inner_smul_right,hx.2,height_scale hk ha.le]⟩

theorem direction (hk : Solid K) (ha : 0 < a) (u : X) : face K (a • u) = face K u := by
  ext x
  simp only [mem_iff,real_inner_smul_left,hk.hom ha.le,mul_right_inj' ha.ne']

end

/-- A supporting linear minorant on a neighborhood is a global minorant. -/
theorem of_local (hk : Solid K) (he : ⟪u,x⟫ = ht K u)
    (h : ∀ᶠ w in 𝓝 u, ⟪w,x⟫ ≤ ht K w) : x ∈ face K u := by
  refine ⟨?_,he⟩
  rw [(represents_solid hk).eq_window]
  intro w
  have ht : Tendsto (fun t : ℝ => u + t • w) (𝓝[>] 0) (𝓝 u) := by
    have hf : Continuous (fun t : ℝ => u + t • w) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,h₁,h₂⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hp : 0 < t := h₂
  have hi := h₁.trans (hk.subadd u (t • w))
  rw [inner_add_left,he,real_inner_smul_left,hk.hom hp.le] at hi
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hi) hp

theorem move_back (hk : Solid K) (hl : Solid L)
    (he : ∀ᶠ w in 𝓝 u, ht L w = ht K w + ⟪w,v⟫) (hx : x ∈ face L u) :
    x-v ∈ face K u := by
  apply of_local hk
  · rw [inner_sub_right,hx.2,he.self_of_nhds,add_sub_cancel_right]
  filter_upwards [he] with w hw
  rw [inner_sub_right,sub_le_iff_le_add,← hw]
  exact hl.le w hx.1

theorem shift (hk : Solid K) (hl : Solid L)
    (he : ∀ᶠ w in 𝓝 u, ht L w = ht K w + ⟪w,v⟫) :
    face L u = v +ᵥ face K u := by
  ext x
  constructor
  · intro hx
    exact ⟨x-v,move_back hk hl he hx,by simp only [vadd_eq_add];abel⟩
  rintro ⟨y,hy,rfl⟩
  have h : ∀ᶠ w in 𝓝 u, ht K w = ht L w + ⟪w,-v⟫ := by
    filter_upwards [he] with w hw
    rw [hw,inner_neg_right,add_neg_cancel_right]
  simpa [sub_neg_eq_add,add_comm] using move_back hl hk h hy

end Face

end Paper
end
