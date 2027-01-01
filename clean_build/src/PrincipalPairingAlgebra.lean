import GeometryTargetPairing
import GeometrySourcePairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry
open P038Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem alternatization_two_apply (T : E [×2]→L[ℝ] V) (u v : E) :
    ContinuousMultilinearMap.alternatization T ![u,v] = T ![u,v] - T ![v,u] := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1,Equiv.swap (0 : Fin 2) 1} := by decide
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  classical
  rw [ContinuousMultilinearMap.alternatization_apply_apply, h,
    Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  have hs : (![u,v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    funext j
    fin_cases j <;> rfl
  simp [hs, Equiv.Perm.sign_swap, sub_eq_add_neg]

theorem projection_six_pairing (c b : Fin 6 → V)
    (hb : actualTwoFormCoefficientHodge b = b) :
    (∑ k : Fin 6, inner ℝ ((1/2:ℝ) • (c k + actualTwoFormCoefficientHodge c k)) (b k)) =
      ∑ k : Fin 6, inner ℝ (c k) (b k) := by
  have h := plusCoefficients_firstThree b hb
  rw [← h]
  simp [Fin.sum_univ_succ, actualTwoFormCoefficientHodge, complementaryPair,
    plusCoefficients, firstThree, real_inner_smul_left, inner_add_left]
  ring

theorem wedge_six_pairing (e : Fin 4 → E) (ξ : E →L[ℝ] ℝ)
    (a : E [×1]→L[ℝ] V) (F : E [⋀^Fin 2]→L[ℝ] V) :
    (∑ k : Fin 6,
      inner ℝ (ξ (e (pairFirst k)) • a (fun _ => e (pairSecond k)) -
        ξ (e (pairSecond k)) • a (fun _ => e (pairFirst k)))
        (actualTwoFormFrameCoefficient F e k)) =
      ∑ j : Fin 4, ∑ k : Fin 4,
        ξ (e j) * inner ℝ (a (fun _ => e k)) (F ![e j,e k]) := by
  have h10 := actualTwoForm_swap F (e 0) (e 1)
  have h20 := actualTwoForm_swap F (e 0) (e 2)
  have h30 := actualTwoForm_swap F (e 0) (e 3)
  have h32 := actualTwoForm_swap F (e 2) (e 3)
  have h13 := actualTwoForm_swap F (e 3) (e 1)
  have h21 := actualTwoForm_swap F (e 1) (e 2)
  simp [actualTwoFormFrameCoefficient, pairFirst, pairSecond, Fin.sum_univ_succ,
    actualTwoForm_same, h10,h20,h30,h32,h13,h21,
    inner_sub_left,real_inner_smul_left]
  <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
