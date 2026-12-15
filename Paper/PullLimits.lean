module

public import Paper.GradientLocality
public import Paper.MovingRays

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T O : Set Y}

/-! ## Compactness of the inverse image of bounded closed slope sets

A limiting support direction with last component one is still an
upper direction. The tangent ball places its point over the interior. -/

theorem in_pull (hd : Rounded D) (hy : b₀ ∈ H.pull D O) :
    ∃ x ∈ D, ∃ w ∈ O, x ∈ face D (H.direction w) ∧ H.F.proj x = b₀ :=
  ⟨_,(H.tangent hd.toSolid hy.1).1,_,hy.2,H.tangent hd.toSolid hy.1,H.first _ _⟩

theorem from_face (hd : Rounded D) (hw : b₀ ∈ O) (hx : x ∈ face D (H.direction b₀)) :
    H.F.proj x ∈ H.pull D O := by
  have hg : H.F.proj x ∈ {b ∈ H.base D | H.grad D b = b₀} := by
    rw [H.gradient_fiber hd]
    exact mem_image_of_mem _ hx
  exact ⟨hg.1,show H.grad D (H.F.proj x) ∈ O by rwa [hg.2]⟩

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X] in
theorem direction_continuous : Continuous H.direction := by
  unfold direction Frame.join
  exact H.F.emb.continuous.add continuous_const

theorem pull_compact (hd : Rounded D) (ho : IsCompact O) : IsCompact (H.pull D O) := by
  let Q : Set (X × Y) := (D ×ˢ O) ∩
    {p | ⟪H.direction p.2,p.1⟫ = ht D (H.direction p.2)}
  have hc := H.direction_continuous.comp (continuous_snd (X:=X))
  have hq : IsCompact Q := (hd.compact.prod ho).inter_right
    (isClosed_eq (hc.inner continuous_fst) (hd.toSolid.continuous.comp hc))
  have he : H.pull D O = (H.F.proj ∘ Prod.fst) '' Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,w,hw,hf,hp⟩ := H.in_pull hd hy
      exact ⟨(x,w),⟨⟨hx,hw⟩,hf.2⟩,hp⟩
    · rintro ⟨⟨x,w⟩,⟨⟨hx,hw⟩,he⟩,rfl⟩
      exact H.from_face hd hw ⟨hx,he⟩
  rw [he]
  exact hq.image (H.F.proj.continuous_of_finiteDimensional.comp continuous_fst)

theorem pull_eventually (ha : Tendsto A atTop (𝓝 U₀)) (hd : Rounded (U₀ : Set X))
    (hA : ∀ k, Rounded (A k : Set X)) (ho : IsCompact O)
    (ht : IsOpen T) (hi : H.pull U₀ O ⊆ T) :
    ∀ᶠ k in atTop, H.pull (A k) O ⊆ T := by
  by_contra hh
  obtain ⟨k,hk,hn⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hh)
  simp only [not_subset] at hn
  choose z hz hzt using hn
  choose x hx w hw hf hp using fun n => H.in_pull (hA _) (hz n)
  obtain ⟨B,hb,hB⟩ := Selection.bounded ha
  obtain ⟨⟨p,v⟩,⟨_,hv⟩,φ,hφ,hu⟩ := (hb.prod ho).tendsto_subseq
    (x:=fun n => (x n,w n)) (fun n => ⟨hB _ (hx n),hw n⟩)
  have he := Selection.limit_face ((ha.comp hk).comp hφ.tendsto_atTop) hu.fst_nhds
    ((H.direction_continuous.tendsto _).comp hu.snd_nhds) (fun n => hf (φ n))
  have hh' := (H.F.proj.continuous_of_finiteDimensional.tendsto p).comp hu.fst_nhds
  obtain ⟨n,hn⟩ := (hh'.eventually (ht.mem_nhds (hi (H.from_face hd hv he)))).exists
  exact hzt _ ((hp (φ n)) ▸ (show H.F.proj (x (φ n)) ∈ T from hn))

end Upper

end Sections
end Paper
end
