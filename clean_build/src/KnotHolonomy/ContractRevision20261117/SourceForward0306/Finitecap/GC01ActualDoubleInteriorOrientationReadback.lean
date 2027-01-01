import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarFactorization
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


theorem actualDoubleInterior_same_original_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      let z := I.symm (tangentNormalSplit4.symm u)
      z ∈ ((capFilledChartAt x d n hn p).symm.trans (capFilledChartAt x d n hn q)).source ∧
      0 < z.val.ofLp 0 ∧
      D (C.symm u) = tangentNormalSplit4
        (actualOriginalEuclideanTransition x d n hn p q (tangentNormalSplit4.symm u)) := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let B := actualBoundary x d n hn
  let C := actualDoubleInteriorChart x d n hn side p
  let D := actualDoubleInteriorChart x d n hn side q
  let cp := capFilledChartAt x d n hn p
  let cq := capFilledChartAt x d n hn q
  dsimp only
  intro u hu
  let f := (extChartAt I p).symm (tangentNormalSplit4.symm u)
  have hInv := actualDoubleInteriorChart_inverse x d n hn side p u hu.1
  have hD : inclusion B side f ∈ D.source := by rw [←hInv]; exact hu.2
  rw [actualDoubleInteriorChart_source] at hD
  obtain ⟨b,hb,hbf⟩ := hD
  have heq : b = f := (inclusion_eq_iff B side side b f).mp hbf |>.1
  have hq : f ∈ cq.source ∩ Bᶜ := heq ▸ hb
  have hptarget : tangentNormalSplit4.symm u ∈ (extChartAt I p).target := hu.1.2.1
  have hp : f ∈ cp.source := by
    change f ∈ (chartAt (EuclideanHalfSpace 4) p).source
    simpa only [f,cp,extChartAt,OpenPartialHomeomorph.extend_source] using (extChartAt I p).map_target hptarget
  have hcoord : extChartAt I p f = tangentNormalSplit4.symm u := (extChartAt I p).right_inv hptarget
  have hzEq : I.symm (tangentNormalSplit4.symm u) = cp f := by
    rw [←hcoord]
    exact I.left_inv (cp f)
  have hz : I.symm (tangentNormalSplit4.symm u) ∈ (cp.symm.trans cq).source := by
    rw [hzEq]
    exact ⟨cp.map_source hp,(congrArg (fun y => y ∈ cq.source) (cp.left_inv hp)).mpr hq.1⟩
  have hi : I (I.symm (tangentNormalSplit4.symm u)) = tangentNormalSplit4.symm u := (congrArg I hzEq).trans hcoord
  have hpos : 0 < (I.symm (tangentNormalSplit4.symm u)).val.ofLp 0 := by
    have he := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z.ofLp 0) hi
    exact lt_of_lt_of_eq hu.1.2.2 he.symm
  have ho := actualOriginalEuclideanTransition_readback x d n hn p q f hp
  rw [hcoord] at ho
  refine ⟨hz,hpos,?_⟩
  rw [hInv,actualDoubleInteriorChart_forward x d n hn side q f hq]
  exact congrArg tangentNormalSplit4 ho.symm

#print axioms actualDoubleInterior_same_original_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
