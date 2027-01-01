import CT04ActualOriginalAmbientSmoothMarks
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalAmbientSmoothMarkCoherence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open Metric Filter
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT04ExactActualXChartPropagation CT04ActualGP02MarkPatchGlue
open CT04ActualRetainedSmoothMarkWindows CT04ActualGP02CenteredMarkCompatibility
open CT01IntegralPhysicalChartCompatibility CT01ActualSmoothChartOverlap
local notation "I4" => 𝓘(ℝ,E4)
set_option linter.unusedSectionVars false

open CT04ActualOriginalAmbientSmoothMarks

section Mark
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y] [IsManifold I4 ∞ Y] [T2Space Y]
variable (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1)
variable (O : SmoothOrientation (n:=4) Y)

/-- At the defining point of its true ambient chart, the smooth volume
coefficient is exactly the volume on the ordered model basis. This
matches the registered collar's frame convention. -/
theorem actualSmoothFourCoefficient_at_own_chart (p : Y) :
    actualSmoothFourCoefficient O p p =
      O.topForm p (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let e := extChartAt I4 p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have ht : e p ∈ e.target := e.map_source hp
  have ep : e.symm (e p) = p := e.left_inv hp
  have rI : Set.range (I4 : E4 → E4) = Set.univ := by simp
  have inv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm («I» := I4) (x := p) ht
  have self : mfderiv I4 I4 e p = ContinuousLinearMap.id ℝ E4 :=
    mfderiv_extChartAt_self («I» := I4) (x := p)
  change (mfderiv I4 I4 e (e.symm (e p))).comp
    (mfderivWithin I4 I4 e.symm (Set.range I4) (e p)) =
       ContinuousLinearMap.id ℝ E4 at inv
  rw [ep,self] at inv
  have read (v : E4) : mfderiv I4 I4 e.symm (e p) v = v := by
    have h := congrArg (fun L : E4 →L[ℝ] E4 => L v) inv
    change mfderivWithin I4 I4 e.symm (Set.range (I4 : E4 → E4)) (e p) v = v at h
    exact (congrArg (fun L : E4 →L[ℝ] E4 => L v)
      (show mfderiv I4 I4 e.symm (e p) = mfderivWithin I4 I4 e.symm
        (Set.range (I4 : E4 → E4)) (e p) from by rw [rI,mfderivWithin_univ])).trans h
  unfold actualSmoothFourCoefficient
  change O.topForm (e.symm (e p))
    (fun i => mfderiv I4 I4 e.symm (e p) (EuclideanSpace.basisFun (Fin 4) ℝ i)) = _
  rw [ep]
  exact congrArg (O.topForm p) (funext (fun i => read (EuclideanSpace.basisFun (Fin 4) ℝ i)))

#check actualSmoothFourCoefficient_at_own_chart

end Mark

section AbstractChartOverlap
variable {U : Type} [TopologicalSpace U] [T2Space U]
open CT01IntegralPositiveNativeChartGerm

/-- Pure same-point local integral coordinate equality. This intentionally
does not mention any smooth form or ambient corrected-chart definitions. -/
theorem nativeFourChartMarks_eq_of_positive_overlap
    (e f : OpenPartialHomeomorph U E4) (p : U)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (CT01IntegralPositiveNativeChartGerm.actualRelativeChartOverlap e f) (e p))
    (hpos : 0 < LinearMap.det (fderiv ℝ (CT01IntegralPositiveNativeChartGerm.actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (z : integralLocalHomology 4 (0:E4)) :
    (actualNativeChartAtPointEquiv f p hf).symm z =
      (actualNativeChartAtPointEquiv e p he).symm z := by
  let E := actualNativeChartAtPointEquiv e p he
  let F := actualNativeChartAtPointEquiv f p hf
  let v := F.symm z
  have hm : physicalChartToZero 4 e p he = physicalChartToZero 4 f p hf :=
    physicalChartToZero_positive_overlap e f p he hf hd hpos 3 (by simp)
  have hn : E v = F v :=
    (actualNativeChartAtPointEquiv_centered_readback e p he v).trans
      ((LinearMap.congr_fun hm v).trans
        (actualNativeChartAtPointEquiv_centered_readback f p hf v).symm)
  exact E.injective (hn.trans ((F.apply_symm_apply z).trans (E.apply_symm_apply z).symm))

#print axioms nativeFourChartMarks_eq_of_positive_overlap
end AbstractChartOverlap

section Mark
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y] [IsManifold I4 ∞ Y] [T2Space Y]
variable (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1)
variable (O : SmoothOrientation (n:=4) Y)



include Rdet in
theorem actualSmoothNativeFourMark_in_positive_fixed_chart
    (j p : Y) (A : E4 ≃L[ℝ] E4)
    (hp : p ∈ (chartAt E4 j).source)
    (Ap : p ∈ (correctedActualFourChart j A).source)
    (pos : 0 < A.toContinuousLinearMap.det * actualSmoothFourCoefficient O j p) :
    actualSmoothNativeFourMark R O p =
      (actualNativeChartAtPointEquiv (correctedActualFourChart j A) p Ap).symm
        actualOriginalCubeFourLocalClass := by
  let e := correctedActualFourChart j A
  let f := actualPositiveSmoothPointChart R O p
  have fp : p ∈ f.source := actualPositiveSmoothPointChart_source R O p
  have hdet := correctedActualFourChart_overlap O j p p A
    (actualSmoothFourCorrection R O p) hp (mem_chart_source _ _) pos
    (actualSmoothFourCorrection_pos R Rdet O p)
  change (actualNativeChartAtPointEquiv f p fp).symm actualOriginalCubeFourLocalClass =
    (actualNativeChartAtPointEquiv e p Ap).symm actualOriginalCubeFourLocalClass
  exact nativeFourChartMarks_eq_of_positive_overlap e f p Ap fp hdet.1 hdet.2
    actualOriginalCubeFourLocalClass

#check actualSmoothNativeFourMark_in_positive_fixed_chart

include Rdet in
theorem actualSmoothNativeFourMark_coherent (p : Y) :
    Nonempty (ActualIntegralMarkedChartNeighborhood (actualSmoothNativeFourMark R O) p) := by
  let A := actualSmoothFourCorrection R O p
  let e := correctedActualFourChart p A
  obtain ⟨U,hU,pU,Uraw,localSign⟩ := actualSmoothFourCorrection_window R Rdet O p
  have Ue : U ⊆ e.source := by
    change U ⊆ (correctedActualFourChart p A).source
    rw [correctedActualFourChart_source]
    exact Uraw
  have pe := Ue pU
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source pe)
  have half : 0 < r/2 := by linarith
  let S := U ∩ (e.source ∩ e ⁻¹' ball (e p) (r/2))
  have op : IsOpen S := hU.inter (e.isOpen_inter_preimage isOpen_ball)
  have pS : p ∈ S := ⟨pU,pe,mem_ball_self half⟩
  have B : closedBall (e p) (r/2) ⊆ e.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hin
  have sb : S ⊆ e.symm '' closedBall (e p) (r/2) := by
    intro q hq
    exact ⟨e q,ball_subset_closedBall hq.2.2,e.left_inv hq.2.1⟩
  have es : S ⊆ e.source := fun _ h => h.2.1
  refine ⟨⟨e,e p,r/2,B,S,op,pS,sb,es,?_⟩⟩
  intro q qS
  have ep := actualSmoothNativeFourMark_in_positive_fixed_chart R Rdet O p p A
    (Uraw pU) (es pS) (localSign p pU)
  have eq := actualSmoothNativeFourMark_in_positive_fixed_chart R Rdet O p q A
    (Uraw qS.1) (es qS) (localSign q qS.1)
  rw [ep,eq]
  change (actualNativeChartAtPointEquiv e p (es pS))
      ((actualNativeChartAtPointEquiv e p (es pS)).symm actualOriginalCubeFourLocalClass) =
    (actualNativeChartAtPointEquiv e q (es qS))
      ((actualNativeChartAtPointEquiv e q (es qS)).symm actualOriginalCubeFourLocalClass)
  simp only [LinearEquiv.apply_symm_apply]
end Mark

section Original
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
variable (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1)

include Rdet in
theorem actualOriginalAmbientIndependentSmoothMark_coherent
    (p : Completion.Ambient d.disk) :
    let := G.ambientT2
    Nonempty (ActualIntegralMarkedChartNeighborhood
      (actualOriginalAmbientIndependentSmoothMark x d G R) p) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  exact actualSmoothNativeFourMark_coherent R Rdet G.ambientOrientation p
end Original

#print axioms actualSmoothFourCoefficient_at_own_chart
#print axioms actualSmoothNativeFourMark_in_positive_fixed_chart
#print axioms actualSmoothNativeFourMark_coherent
#print axioms actualOriginalAmbientIndependentSmoothMark_coherent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalAmbientSmoothMarkCoherence
