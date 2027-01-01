import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.ZMod.Basic

/-! Algebraic descent of an actual finite signed tensor cover.  The base
fibre equality, derivative equation, and coefficient equation are inputs
to this reusable lemma; application modules prove them for the original
physical end. No output-core membership is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 180000
open Set Function
namespace P043SignedCoverPushforward
universe uM uN uE uF uV uW
variable {M : Type uM} {N : Type uN}
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n r : ℕ}
  (P : M→N) (base : ZMod n→M→M)
  (D : M→E≃L[ℝ]F) (J : M→V≃L[ℝ]W)
  (A : ZMod n→M→E→L[ℝ]E) (rho : ZMod n→V→L[ℝ]V)
  (hD : ∀k p v,D (base k p) (A k p v)=D p v)
  (hJ : ∀k p v,J (base k p) (rho k v)=J p v)
  (fibres : ∀p q,P p=P q→∃k,base k p=q)
  (T : M→ContinuousMultilinearMap ℝ (fun _ : Fin r=>E) V)
  (hT : ∀k p v,T (base k p) (fun a=>A k p (v a))=rho k (T p v))

def pushed (p : M) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>F) W :=
  (J p).toContinuousLinearMap.compContinuousMultilinearMap
    ((T p).compContinuousLinearMap (fun _=>(D p).symm.toContinuousLinearMap))

theorem pushed_apply (p : M) (v : Fin r→F) :
    pushed D J T p v=J p (T p (fun a=>(D p).symm (v a))) := rfl

include hD hJ hT in
theorem pushed_action (k : ZMod n) (p : M) : pushed D J T (base k p)=pushed D J T p := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : (fun a=>(D (base k p)).symm (v a))=
      (fun a=>A k p ((D p).symm (v a))) := by
    funext a
    apply (D (base k p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,hD,ContinuousLinearEquiv.apply_symm_apply]
  rw [pushed_apply,pushed_apply,hv,hT,hJ]

include hD hJ fibres hT in
theorem pushed_eq (p q : M) (hpq : P p=P q) : pushed D J T p=pushed D J T q := by
  obtain ⟨k,rfl⟩ := fibres p q hpq
  exact (pushed_action base D J A rho hD hJ T hT k p).symm

def descend (q : N) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>F) W := by
  classical
  exact if h : ∃p,P p=q then pushed D J T (Classical.choose h) else 0

include hD hJ fibres hT in
theorem descend_read (p : M) : descend P D J T (P p)=pushed D J T p := by
  classical
  let h : ∃a,P a=P p := ⟨p,rfl⟩
  rw [descend,dif_pos h]
  exact pushed_eq P base D J A rho hD hJ fibres T hT _ p (Classical.choose_spec h)

theorem descend_outside (q : N) (hq : q∉range P) : descend P D J T q=0 := by
  classical
  exact dif_neg hq

theorem descend_zero_outside (K : Set N)
    (hzero : ∀p,P p∉K→T p=0) (q : N) (hq : q∉K) : descend P D J T q=0 := by
  classical
  by_cases h : ∃p,P p=q
  · rw [descend,dif_pos h]
    have hp := Classical.choose_spec h
    have hz := hzero (Classical.choose h) (by rwa [hp])
    apply ContinuousMultilinearMap.ext
    intro v
    rw [pushed_apply,hz]
    exact map_zero _
  · exact dif_neg h

def invariant : Submodule ℝ (M→ContinuousMultilinearMap ℝ (fun _ : Fin r=>E) V) where
  carrier := {T | ∀k p v,T (base k p) (fun a=>A k p (v a))=rho k (T p v)}
  zero_mem' := by intro k p v;exact (map_zero _).symm
  add_mem' := by
    intro T U hT hU k p v
    change T (base k p) (fun a=>A k p (v a))+U (base k p) (fun a=>A k p (v a))=_
    rw [hT,hU]
    exact (map_add _ _ _).symm
  smul_mem' := by
    intro c T hT k p v
    change c•T (base k p) (fun a=>A k p (v a))=_
    rw [hT]
    exact (map_smul _ c _).symm

def linear : invariant (r:=r) base A rho→ₗ[ℝ](N→ContinuousMultilinearMap ℝ (fun _ : Fin r=>F) W) where
  toFun T := descend P D J T.val
  map_add' T U := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    classical
    change descend P D J (T+U).val q v=descend P D J T.val q v+descend P D J U.val q v
    by_cases h : ∃p,P p=q
    · simp only [descend,dif_pos h,pushed_apply]
      exact map_add _ _ _
    · simp only [descend,dif_neg h,ContinuousMultilinearMap.zero_apply,Pi.add_apply,
        ContinuousMultilinearMap.add_apply,add_zero]
  map_smul' c T := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    classical
    change descend P D J (c•T).val q v=c•descend P D J T.val q v
    by_cases h : ∃p,P p=q
    · simp only [descend,dif_pos h,pushed_apply]
      exact map_smul _ c _
    · simp only [descend,dif_neg h,ContinuousMultilinearMap.zero_apply,Pi.smul_apply,
        ContinuousMultilinearMap.smul_apply,smul_zero,RingHom.id_apply]

#print axioms descend_read
#print axioms linear
end P043SignedCoverPushforward
