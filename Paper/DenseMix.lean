module

public import Paper.HessianExtension

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Sections

open Compound Homogeneous SectionData Real
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {X Y Z : E} {I J : Type*} [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] {p q : ℕ}

/-! ## Passing the Hessian comparison to all real parameters -/

omit [LinearOrder I] in
theorem eval_tendsto {A : ℕ → Matrix I I ℝ} {v : ℕ → I → ℝ}
    {B : Matrix I I ℝ} {u : I → ℝ}
    (hA : Tendsto A atTop (𝓝 B)) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => Compound.eval (A n) (v n)) atTop (𝓝 (Compound.eval B u)) := by
  have hc : Continuous (fun z : Matrix I I ℝ × (I → ℝ) => Compound.eval z.1 z.2) :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  exact (hc.tendsto (B,u)).comp (hA.prodMk_nhds hv)

omit [LinearOrder I] in
theorem mixing_dense {A : E → Matrix I I ℝ} {U : Set E} {T : Set ℝ}
    (hc : Convex ℝ S) (ha : ∀ x ∈ S, ContinuousAt A x)
    (hu : S ⊆ closure U) (ht : Ioo (0:ℝ) 1 ⊆ closure T)
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ T, Mix (A x) (A y) (A ((1-t) • x + t • y)) (1-t) t) :
    Mixing S A := by
  intro x hx y hy a b ha' hb he e f
  obtain ⟨u,hu',lu⟩ := mem_closure_iff_seq_limit.mp (hu hx)
  obtain ⟨v,hv',lv⟩ := mem_closure_iff_seq_limit.mp (hu hy)
  obtain ⟨t,ht',lt⟩ := mem_closure_iff_seq_limit.mp (ht (show b ∈ Ioo (0:ℝ) 1 from
    ⟨hb,by linarith⟩))
  have la : Tendsto (fun n => 1-t n) atTop (𝓝 a) := by
    simpa only [show 1-b=a by linarith] using lt.const_sub 1
  have hz := hc hx hy ha'.le hb.le he
  have lz := (ha _ hz).tendsto.comp ((la.smul lu).add (lt.smul lv))
  exact le_of_tendsto_of_tendsto (eval_tendsto lz ((la.smul (tendsto_const_nhds (x:=e))).add
      (lt.smul (tendsto_const_nhds (x:=f)))))
    ((la.mul (eval_tendsto ((ha _ hx).tendsto.comp lu) tendsto_const_nhds)).add
      (lt.mul (eval_tendsto ((ha _ hy).tendsto.comp lv) tendsto_const_nhds)))
    (Eventually.of_forall fun n => h _ (hu' n) _ (hv' n) _ (ht' n) e f)

end Sections
end Paper
end
