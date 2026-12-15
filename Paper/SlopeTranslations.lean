module

public import Paper.SectionMeasures
public import Paper.AreaWork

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

open Area

/-! ## Slope measures are unchanged by translations -/

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Rounded.translate (hd : Rounded D) (x : X) : Rounded (x +ᵥ D) := by
  refine ⟨translate_solid hd.toSolid x,?_⟩
  obtain ⟨r,hr,C,hc,hv,hn,rfl⟩ := hd.padded
  refine ⟨r,hr,x +ᵥ C,hc.vadd _,hv.vadd _,hn.vadd_set,?_⟩
  simpa only [zero_vadd,zero_add] using (translate_sum (r • ballRef X) C 0 x).symm

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Rounded.move (hd : Rounded D) : ∃ x : X, Window (x +ᵥ D) := by
  obtain ⟨x,hx⟩ := hd.full
  refine ⟨-x,(hd.translate _).toSolid,?_⟩
  rw [interior_vadd]
  exact mem_vadd_set.mpr ⟨x,hx,neg_add_cancel _⟩

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem shift_face (hd : Solid D) (x u : X) :
    H.F.proj '' face (x +ᵥ D) u = H.F.proj x +ᵥ (H.F.proj '' face D u) := by
  ext b
  constructor
  · rintro ⟨z,⟨hz,he⟩,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_vadd_set.mp hz
    rw [vadd_eq_add,inner_add_right,translate_height hd] at he
    exact mem_vadd_set.mpr ⟨_,mem_image_of_mem _ (show y ∈ face D u from
      ⟨hy,add_left_cancel he⟩),(map_add _ _ _).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x + y,⟨vadd_mem_vadd_set hy.1,by rw [inner_add_right,hy.2,translate_height hd]⟩,
      map_add _ _ _⟩

theorem translate (hd : Rounded D) (x : X) : H.measure (x +ᵥ D) = H.measure D := by
  ext O ho
  rw [H.apply (hd.translate x) ho,H.apply hd ho,← measure_vadd volume (H.F.proj x) (H.pull D O)]
  congr 1
  have he (w : Y) : {b ∈ H.base (x +ᵥ D) | H.grad (x +ᵥ D) b = w} =
      H.F.proj x +ᵥ {b ∈ H.base D | H.grad D b = w} := by
    rw [H.gradient_fiber (hd.translate x),H.gradient_fiber hd,H.shift_face hd.toSolid]
  ext b
  constructor
  · intro hb
    obtain ⟨z,hz,hze⟩ := mem_vadd_set.mp ((Set.ext_iff.mp (he _) b).mp ⟨hb.1,rfl⟩)
    exact mem_vadd_set.mpr ⟨z,⟨hz.1,by rw [mem_preimage,hz.2];exact hb.2⟩,hze⟩
  · rintro ⟨z,hz,rfl⟩
    have hh := (Set.ext_iff.mp (he (H.grad D z)) _).mpr
      (vadd_mem_vadd_set (a:=H.F.proj x) (show z ∈ {b ∈ H.base D | H.grad D b = H.grad D z}
        from ⟨hz.1,rfl⟩))
    exact ⟨hh.1,by rw [mem_preimage,hh.2];exact hz.2⟩

end Upper

end Sections
end Paper
end
