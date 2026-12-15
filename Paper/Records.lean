module

public import Paper.Weighted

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

namespace Frame
variable {F : Frame X Y} {e : X}

/-! ## A retained position above a projected sum -/

variable {Z : Set X} {x : X} {y : Y}

def observed (F : Frame X Y) (D Z : Set X) := F.proj '' (D+Z)
def presents (F : Frame X Y) (D Z : Set X) (y : Y) (x : X) :=
  x ∈ D ∧ ∃ z ∈ Z, F.proj (x+z) = y

def Identifies (F : Frame X Y) (D Z : Set X) :=
  ∀ y ∈ frontier (F.observed D Z), ∀ x x', F.presents D Z y x → F.presents D Z y x' → x = x'

open scoped Classical in
def record (F : Frame X Y) (D Z : Set X) : Y → X :=
  (frontier (F.observed D Z)).piecewise
    (fun y => if h : ∃ x, F.presents D Z y x then h.choose else 0) (fun _ => 0)

section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

section
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem observed_zero (F : Frame X Y) (D : Set X) :
    F.observed D 0 = F.proj '' D := by rw [observed,add_zero]

theorem present_iff : y ∈ F.observed D Z ↔ ∃ x, F.presents D Z y x := by
  constructor
  · rintro ⟨_,⟨x,hx,z,hz,rfl⟩,rfl⟩
    exact ⟨x,hx,z,hz,rfl⟩
  rintro ⟨x,hx,z,hz,rfl⟩
  exact mem_image_of_mem _ (add_mem_add hx hz)

theorem record_spec (hd : IsCompact (F.observed D Z)) (hy : y ∈ frontier (F.observed D Z)) :
    F.presents D Z y (F.record D Z y) := by
  classical
  have hh := present_iff.mp ((frontier_subset_closure.trans_eq hd.isClosed.closure_eq) hy)
  simp only [record,piecewise_eq_of_mem _ _ _ hy,dite_eq_left hh]
  exact hh.choose_spec

theorem Identifies.eq (h : F.Identifies D Z) (hd : IsCompact (F.observed D Z))
    (hy : y ∈ frontier (F.observed D Z)) (hx : F.presents D Z y x) : F.record D Z y = x :=
  h y hy _ _ (record_spec hd hy) hx

theorem presents_zero : F.presents D 0 y x ↔ x ∈ D ∧ F.proj x = y := by
  change (x ∈ D ∧ ∃ z ∈ ({0}:Set X), F.proj (x+z) = y) ↔ _
  simp

theorem record_zero_spec (F : Frame X Y) (hd : IsCompact (F.proj '' D))
    (hy : y ∈ frontier (F.proj '' D)) : F.record D 0 y ∈ D ∧ F.proj (F.record D 0 y) = y := by
  exact presents_zero.mp (record_spec (by rwa [observed_zero]) (by rwa [observed_zero]))

end

omit [FiniteDimensional ℝ Y] in
theorem observed_compact (F : Frame X Y) (hd : IsCompact D) (hz : IsCompact Z) :
    IsCompact (F.observed D Z) := (hd.add hz).image F.proj.continuous_of_finiteDimensional

omit [FiniteDimensional ℝ Y] in
theorem Identifies.continuous (h : F.Identifies D Z) (hd : IsCompact D) (hz : IsCompact Z) :
    ContinuousOn (F.record D Z) (frontier (F.observed D Z)) := by
  rw [continuousOn_iff_isClosed]
  intro S hs
  have hc := F.observed_compact hd hz
  refine ⟨F.observed (D ∩ S) Z,(F.observed_compact (hd.inter_right hs) hz).isClosed,?_⟩
  ext v
  constructor
  · rintro ⟨hv,hv'⟩
    obtain ⟨hx,ht⟩ := record_spec hc hv'
    exact ⟨present_iff.mpr ⟨_,⟨hx,hv⟩,ht⟩,hv'⟩
  rintro ⟨hv,hv'⟩
  obtain ⟨a,⟨ha,ha'⟩,ht⟩ := present_iff.mp hv
  exact ⟨show F.record D Z v ∈ S from (h.eq hc hv' (x:=a) ⟨ha,ht⟩).symm ▸ ha',hv'⟩

theorem Lifts.identifies [Nontrivial Y] (h : F.Lifts D) (hd : Window D) :
    F.Identifies D 0 := by
  intro v hv x y hx hy
  rw [observed_zero] at hv
  exact (h.unique hd hv).unique (presents_zero.mp hx) (presents_zero.mp hy)

end

omit [FiniteDimensional ℝ Y] in
theorem Identifies.measurable (h : F.Identifies D Z) (hd : IsCompact D) (hz : IsCompact Z) :
    Measurable (F.record D Z) := by
  classical
  have he : F.record D Z = (frontier (F.observed D Z)).piecewise (F.record D Z) (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ frontier (F.observed D Z) <;> simp [record,hy]
  rw [he]
  exact (h.continuous hd hz).measurable_piecewise continuousOn_const isClosed_frontier.measurableSet

end Frame

end Paper
end
