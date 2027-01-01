import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter MeasureTheory Topology
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
section Algebra
variable {V W X Y : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Six ORIGINAL ordered-pair coefficients determine the alternating form. -/
theorem actualTwoFormFrameCoefficient_injective (e : Module.Basis (Fin 4) ℝ V)
    (A B : V [⋀^Fin 2]→L[ℝ] W)
    (h : actualTwoFormFrameCoefficient A e = actualTwoFormFrameCoefficient B e) : A=B := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  change A ![e 0,e 1]=B ![e 0,e 1] at h0
  change A ![e 0,e 2]=B ![e 0,e 2] at h1
  change A ![e 0,e 3]=B ![e 0,e 3] at h2
  change A ![e 2,e 3]=B ![e 2,e 3] at h3
  change A ![e 3,e 1]=B ![e 3,e 1] at h4
  change A ![e 1,e 2]=B ![e 1,e 2] at h5
  have hA10 := actualTwoForm_swap A (e 0) (e 1)
  have hA20 := actualTwoForm_swap A (e 0) (e 2)
  have hA30 := actualTwoForm_swap A (e 0) (e 3)
  have hA32 := actualTwoForm_swap A (e 2) (e 3)
  have hA13 := actualTwoForm_swap A (e 3) (e 1)
  have hA21 := actualTwoForm_swap A (e 1) (e 2)
  have hB10 := actualTwoForm_swap B (e 0) (e 1)
  have hB20 := actualTwoForm_swap B (e 0) (e 2)
  have hB30 := actualTwoForm_swap B (e 0) (e 3)
  have hB32 := actualTwoForm_swap B (e 2) (e 3)
  have hB13 := actualTwoForm_swap B (e 3) (e 1)
  have hB21 := actualTwoForm_swap B (e 1) (e 2)
  have hij (i j : Fin 4) : A ![e i,e j]=B ![e i,e j] := by
    fin_cases i <;> fin_cases j
    · exact (actualTwoForm_same A _).trans (actualTwoForm_same B _).symm
    · exact h0
    · exact h1
    · exact h2
    · exact hA10.trans ((congrArg Neg.neg h0).trans hB10.symm)
    · exact (actualTwoForm_same A _).trans (actualTwoForm_same B _).symm
    · exact h5
    · exact hA13.trans ((congrArg Neg.neg h4).trans hB13.symm)
    · exact hA20.trans ((congrArg Neg.neg h1).trans hB20.symm)
    · exact hA21.trans ((congrArg Neg.neg h5).trans hB21.symm)
    · exact (actualTwoForm_same A _).trans (actualTwoForm_same B _).symm
    · exact h3
    · exact hA30.trans ((congrArg Neg.neg h2).trans hB30.symm)
    · exact h4
    · exact hA32.trans ((congrArg Neg.neg h3).trans hB32.symm)
    · exact (actualTwoForm_same A _).trans (actualTwoForm_same B _).symm
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply e.ext_alternating
  intro v _
  change A (fun i => e (v i))=B (fun i => e (v i))
  have hv : (fun i => e (v i)) = ![e (v 0),e (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact hij _ _

theorem actualTwoFormFrameCoefficient_pullback
    (A : W [⋀^Fin 2]→L[ℝ] X) (L : V →L[ℝ] W) (J : X →L[ℝ] Y)
    (e : Fin 4 → V) (e' : Fin 4 → W) (h : ∀ i, L (e i)=e' i) :
    actualTwoFormFrameCoefficient (J.compContinuousAlternatingMap (A.compContinuousLinearMap L)) e =
      fun k => J (actualTwoFormFrameCoefficient A e' k) := by
  funext k
  change J (A (fun i => L (![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] i)))=_
  have hv : (fun i => L (![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] i)) =
      ![e' (ASDGeometry.pairFirst k),e' (ASDGeometry.pairSecond k)] := by
    funext i
    fin_cases i <;> exact h _
  rw [hv]
  rfl
end Algebra
end KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
