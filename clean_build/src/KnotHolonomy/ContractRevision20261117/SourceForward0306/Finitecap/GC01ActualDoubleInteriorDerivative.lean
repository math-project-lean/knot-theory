import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorOrientationReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace



theorem actualDoubleInterior_same_hasFDerivAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p q : CapFilledCarrier x d n) :
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      HasFDerivAt (fun w => D (C.symm w))
        (tangentNormalSplit4.toContinuousLinearMap.comp
          ((fderiv ℝ (actualOriginalEuclideanTransition x d n hn p q) (tangentNormalSplit4.symm u)).comp
            tangentNormalSplit4.symm.toContinuousLinearMap)) u := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let C := actualDoubleInteriorChart x d n hn side p
  let D := actualDoubleInteriorChart x d n hn side q
  dsimp only
  intro u hu
  let v := tangentNormalSplit4.symm u
  let z := I.symm v
  have hr := actualDoubleInterior_same_original_readback x d n hn side p q u hu
  have hvrange : v ∈ range I := ⟨⟨v,(show 0 < v.ofLp 0 from hu.1.2.2).le⟩,rfl⟩
  have hcoord : z.val = v := I.right_inv hvrange
  have ho := actualOriginalInteriorTransition_hasFDerivAt x d n hn p q z hr.1 hr.2.1
  have ho' : DifferentiableAt ℝ (actualOriginalEuclideanTransition x d n hn p q) v :=
    hcoord ▸ ho.differentiableAt
  have hd := tangentNormalSplit4.toContinuousLinearMap.hasFDerivAt.comp u
    (ho'.hasFDerivAt.comp u tangentNormalSplit4.symm.toContinuousLinearMap.hasFDerivAt)
  have heq : (fun w => D (C.symm w)) =ᶠ[𝓝 u]
      (fun w => tangentNormalSplit4 (actualOriginalEuclideanTransition x d n hn p q (tangentNormalSplit4.symm w))) := by
    filter_upwards [(C.symm.trans D).open_source.mem_nhds hu] with w hw
    exact (actualDoubleInterior_same_original_readback x d n hn side p q w hw).2.2
  exact hd.congr_of_eventuallyEq heq

theorem actualDoubleInterior_same_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p q : CapFilledCarrier x d n) :
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      (fderiv ℝ (fun w => D (C.symm w)) u).toLinearMap.det =
        (fderiv ℝ (actualOriginalEuclideanTransition x d n hn p q) (tangentNormalSplit4.symm u)).toLinearMap.det := by
  dsimp only
  intro u hu
  have hd := actualDoubleInterior_same_hasFDerivAt x d n hn side p q u hu
  have heq := congrArg (fun L : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) => L.toLinearMap.det) hd.fderiv
  exact heq.trans (LinearMap.det_conj _ tangentNormalSplit4.toLinearEquiv)

#print axioms actualDoubleInterior_same_hasFDerivAt
#print axioms actualDoubleInterior_same_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
