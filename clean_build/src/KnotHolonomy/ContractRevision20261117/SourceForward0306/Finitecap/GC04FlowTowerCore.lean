import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04AutonomousTaylor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04MixSpaceTime
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
universe u
/-- Finite order family on an ordinary open cylinder. Its time and radius may
depend on the order: the definition makes no claim about intersections. -/
structure FlowPatch {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (f : E → E) (z : E) where
  r : ℝ
  hr : 0 < r
  T : ℝ
  hT : 0 < T
  F : E × ℝ → E
  start : ∀ w ∈ Metric.ball z r, F (w,0) = w
  ode : ∀ w ∈ Metric.ball z r, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => F (w,s)) (f (F (w,t))) t
  smooth : ContDiffOn ℝ n F (Metric.ball z r ×ˢ Ioo (-T) T)

def tangentField {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (w : E × (E →L[ℝ] E)) : E × (E →L[ℝ] E) := (f w.1,(fderiv ℝ f w.1).comp w.2)
theorem tangentField_smooth {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (w : E × (E →L[ℝ] E)) (h : ContDiffAt ℝ ∞ f w.1) :
    ContDiffAt ℝ ∞ (tangentField f) w :=
  (h.comp w contDiffAt_fst).prodMk (((h.fderiv_right (m := ∞) (by simp)).comp w contDiffAt_fst).clm_comp contDiffAt_snd)

theorem patch_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (z : E) (h : ContDiffAt ℝ ∞ f z) : Nonempty (FlowPatch 0 f z) := by
  obtain ⟨e,he,A,k,L,K,hk,H⟩ := IsPicardLindelof.of_contDiffAt_one (h.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
  obtain ⟨F,hF,hC⟩ := (H 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub,zero_add] at hF hC
  refine ⟨⟨(k:ℝ),by exact_mod_cast hk,e,he,F,fun w hw => (hF w (Metric.ball_subset_closedBall hw)).1,?_,?_⟩⟩
  · intro w hw t ht
    exact ((hF w (Metric.ball_subset_closedBall hw)).2 t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · exact contDiffOn_zero.mpr (hC.mono fun _ h => ⟨Metric.ball_subset_closedBall h.1,h.2.1.le,h.2.2.le⟩)

/-- Bootstrap one derivative from a jointly Cⁿ spatial variational operator
and jointly Cⁿ time field on an open set. The next application uses the true
tangent-field Picard solution, not a postulated parameter derivative. -/
theorem raise_patch_order {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set (E×ℝ)) (hV : IsOpen V) (F B : E×ℝ → E) (J : E×ℝ → E →L[ℝ] E) (n : ℕ)
    (hb : ContDiffOn ℝ n B V) (hj : ContDiffOn ℝ n J V)
    (hdx : ∀ q ∈ V, HasFDerivAt (fun x => F (x,q.2)) (J q) q.1)
    (hdt : ∀ q ∈ V, HasDerivAt (fun s => F (q.1,s)) (B q) q.2) :
    ContDiffOn ℝ (n+1 : ℕ) F V := by
  let A := fun q => (J q).coprod (ContinuousLinearMap.toSpanSingleton ℝ (B q))
  have der (q) (hq : q ∈ V) : HasFDerivAt F (A q) q :=
    mix_space_time F B q _ (hdx q hq) (hb.continuousOn.continuousAt (hV.mem_nhds hq))
      (Filter.mem_of_superset (hV.mem_nhds hq) fun s hi => hdt s hi)
  have sm : ContDiffOn ℝ n A V := by
    let P := ContinuousLinearMap.fst ℝ E ℝ
    let Q := ContinuousLinearMap.snd ℝ E ℝ
    let L := ContinuousLinearMap.smulRightL ℝ (E×ℝ) E Q
    have c : ContDiffOn ℝ n (fun q => (J q).comp P + L (B q)) V :=
      (hj.clm_comp contDiffOn_const).add (L.contDiff.comp_contDiffOn hb)
    exact c.congr fun _ _ => by apply ContinuousLinearMap.ext; intro v; rfl
  rw [Nat.cast_add,Nat.cast_one]
  apply (contDiffOn_succ_iff_fderiv_of_isOpen hV).mpr
  exact ⟨fun q hq => (der q hq).differentiableAt.differentiableWithinAt,by simp,
    sm.congr fun q hq => (der q hq).fderiv⟩
#print axioms patch_zero
#print axioms raise_patch_order
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
