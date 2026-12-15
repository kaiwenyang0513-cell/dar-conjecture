module

public import Paper.SymmetricGraph
public import Paper.DensityLocality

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

/-! ## Equality on a common set of supporting slopes -/

theorem measurable_preimage_on {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [OpensMeasurableSpace A] [BorelSpace B] {s : Set A} {t : Set B} {f : A → B}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have he : s ∩ f ⁻¹' t = ((↑) : s → A) '' (s.domRestrict f ⁻¹' t) := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨x,h,rfl⟩; exact ⟨x.property,h⟩⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

namespace Upper
variable (H : Upper X Y) {O : Set Y}
omit [MeasurableSpace X] [BorelSpace X]

def pull (D : Set X) (O : Set Y) := H.base D ∩ H.grad D ⁻¹' O

theorem pull_measurable (hd : Rounded D) (ho : MeasurableSet O) : MeasurableSet (H.pull D O) :=
  measurable_preimage_on isOpen_interior.measurableSet (H.grad_continuous hd) ho

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem pull_same (hk : Rounded K) (hl : Rounded L)
    (he : ∀ w ∈ O, H.F.proj '' face K (H.direction w) = H.F.proj '' face L (H.direction w)) :
    H.pull K O = H.pull L O ∧ EqOn (H.grad K) (H.grad L) (H.pull K O) := by
  have hh (w) (hw : w ∈ O) : {b ∈ H.base K | H.grad K b = w} =
      {b ∈ H.base L | H.grad L b = w} := by
    rw [H.gradient_fiber hk,H.gradient_fiber hl,he w hw]
  have ht (x) (hx : x ∈ H.pull K O) : x ∈ H.base L ∧ H.grad L x = H.grad K x :=
    Set.ext_iff.mp (hh _ hx.2) x |>.mp ⟨hx.1,rfl⟩
  refine ⟨?_,fun x hx => (ht x hx).2.symm⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hb,hg⟩ := ht _ hx
    exact ⟨hb,show H.grad L x ∈ O by rw [hg]; exact hx.2⟩
  · intro hx
    obtain ⟨hb,hg⟩ := (Set.ext_iff.mp (hh _ hx.2) x).mpr ⟨hx.1,rfl⟩
    exact ⟨hb,show H.grad K x ∈ O by rw [hg]; exact hx.2⟩

theorem hessian_same (hk : Rounded K) (hl : Rounded L) (ho : MeasurableSet O)
    (he : ∀ w ∈ O, H.F.proj '' face K (H.direction w) = H.F.proj '' face L (H.direction w)) :
    H.hess K =ᵐ[volume.restrict (H.pull K O)] H.hess L := by
  obtain ⟨ha,hb⟩ := H.pull_same hk hl he
  apply derivative_ae_eq (H.pull_measurable hk ho) hb
  · filter_upwards [ae_restrict_mem (H.pull_measurable hk ho),
      ae_restrict_of_ae (H.ae_twice hk)] with b hm hd using hd hm.1
  · rw [ha]
    filter_upwards [ae_restrict_mem (H.pull_measurable hl ho),
      ae_restrict_of_ae (H.ae_twice hl)] with b hm hd using hd hm.1

end Upper

end Sections
end Paper
end
