import PrincipalPairingAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open P038Commutator
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The genuine half-ordered target pairs full alternation with an actual
alternating tensor by one full ordered contraction, with no extra two. -/
theorem alternatization_six_full_pairing (e : Fin 4 → E)
    (T : E [×2]→L[ℝ] V) (F : E [⋀^Fin 2]→L[ℝ] V) :
    (∑ k : Fin 6, inner ℝ
      (actualTwoFormFrameCoefficient (ContinuousMultilinearMap.alternatization T) e k)
      (actualTwoFormFrameCoefficient F e k)) =
      ∑ j : Fin 4, ∑ k : Fin 4, inner ℝ (T ![e j,e k]) (F ![e j,e k]) := by
  have h10 := actualTwoForm_swap F (e 0) (e 1)
  have h20 := actualTwoForm_swap F (e 0) (e 2)
  have h30 := actualTwoForm_swap F (e 0) (e 3)
  have h32 := actualTwoForm_swap F (e 2) (e 3)
  have h13 := actualTwoForm_swap F (e 3) (e 1)
  have h21 := actualTwoForm_swap F (e 1) (e 2)
  simp [actualTwoFormFrameCoefficient, pairFirst, pairSecond, Fin.sum_univ_succ,
    alternatization_two_apply, actualTwoForm_same, h10,h20,h30,h32,h13,h21,
    inner_sub_left]
  <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
