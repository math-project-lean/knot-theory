import KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
import KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout

/-! Actual time-time first-jet readout. Parallelness follows from the
original product metric; the reference time term vanishes by the original
EndReferenceCondition. Neither fact is supplied as a new input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndTimeJetReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndCartan NativeProductEndAdjointFrame NativeEndTranslation
open NativeProductEndHilbertConnection NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021
open ActualProductEndTimeField ActualProductEndParallelTime ActualProductEndTemporalJet
open ActualProductEndMixedReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA hD in
theorem actualProductEndFirstJet_time_time_readout (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let T := ASDGeometry.endVector G side (x.val,t) hp (0,1)
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q ![T,T]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a))
        (x.val,t) (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side) q ⟨(x.val,t),rfl⟩
  have hZq : Z q = ASDGeometry.endVector G side (x.val,t) hp (0,1) :=
    heZ.self_of_nhds.trans (actualOutwardTimeField_atPoint G side anchor (x,t))
  have hLC : leviCivitaFormula D.metric Z Z q = 0 :=
    (nativeLeviCivita_germ_congr D.metric Z (actualOutwardTimeField G side anchor)
      Z Z q heZ Filter.EventuallyEq.rfl).trans
      (actualOutwardTime_parallel G nu z₀ side anchor D hD (x,t) ht Z)
  let TZ : Section E := fun r => oneFormLinear a r (Z r)
  have hTZ : SmoothSection E J TZ := originalOneForm_contraction_smooth E J a ha Z hZ
  have hgZ : ∀ᶠ r in 𝓝 q, TZ r = actualTimeContraction E side anchor a r := by
    filter_upwards [heZ] with r hr
    exact congrArg (oneFormLinear a r) hr
  have hg := actualHilbertSection_germ E side (x.val,t) hp TZ
    (actualTimeContraction E side anchor a) hgZ
  have hDT := nativeProductEndHilbertConnection_time E J Aref Dref B hA side TZ hTZ
    (x.val,t) hp ht
  have hd : mvfderiv Completion.ambientEndModel
      (nativeProductEndHilbertSection E side TZ) (x.val,t) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a))
        (x.val,t) := hg.mfderiv_eq
  rw [hd] at hDT
  have hj := congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp)
    (actualFirstJetTensor_on_fields AdjointModel D.metric Dref.val
      ASDDomains.coefficientBasis a ha Z Z q
      ((hZ q).mdifferentiableAt (by simp)) ((hZ q).mdifferentiableAt (by simp)))
  have hj' : nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q ![Z q,Z q]) =
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TZ q (Z q) - oneFormLinear a q (leviCivitaFormula D.metric Z Z q)) := by
    simpa only [TZ,oneFormLinear_apply] using hj
  rw [hLC,map_zero,sub_zero,hZq] at hj'
  exact hj'.trans hDT

#print axioms actualProductEndFirstJet_time_time_readout
end KnotHolonomy.ContractRevision20261029.ActualProductEndTimeJetReadout
end
