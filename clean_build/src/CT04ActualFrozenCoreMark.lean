import CT04ActualFrozenCoreAnalyticReadback
import CT04ActualFrozenReflectionPointCompose
import CT04ActualExtendedRetainedMarkPatch

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenCoreMark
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


open CT04ActualPhysicalSamePrimal CT04OriginalAmbientAbsoluteLift CT04NativeRelativePairBridge
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

open CT04ActualOriginalXNamedTop
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation
open KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "V4" => E4
open CT04ActualRetainedSmoothMarkWindows CT04CanonicalRetainedFrozenChart
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open Filter

local notation "J" => AmbientBoundary d.disk
local notation "Y" => Ambient d.disk

open CT04ActualFrozenCoreGerm CT04CanonicalActualReflectedCollar CT01IntegralPositiveNativeChartGerm
-- Intended append after strict CT04ActualFrozenCoreGerm and the canonical
-- local compatibility owner; this fragment is deliberately unexecuted.
open CT04ActualFrozenCoreAnalyticReadback CT04ActualFrozenReflectionPointCompose
open CT04ActualGP02MarkPatchGlue CT04ActualGP02CenteredMarkCompatibility

-- Unexecuted final join, pending strict same-point signed germ and ambient smooth marks.
open CT04ActualOriginalAmbientSmoothMarks CT04ActualOriginalAmbientSmoothMarkCoherence
open CT04ActualExtendedRetainedMarkPatch CT04ExactActualXChartPropagation

theorem actual_CT04_core_matches_smooth_mark
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := G.ambientT2
    let F := frozenCoreOpenGerm x d q
    let hF := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
    (integralLocalHomologyOpenPartialHomeomorphIso 4 F q hF).toLinearEquiv
      (actualOriginalAmbientLocalFourClass d.disk q hq) =
    actualOriginalAmbientIndependentSmoothMark x d G
      (actualCollarCorrectionLinearEquiv true) (ambientCore d.disk q) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let t := ambientCore d.disk q
  let R := actualCollarCorrectionLinearEquiv true
  let O := G.ambientOrientation
  let F := frozenCoreOpenGerm x d q
  have hF : q ∈ F.source :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨a,ha⟩ := actualOriginalAmbientInteriorCharts_cover d.disk q hq
  let b := actualOriginalAmbientInteriorChart d.disk a
  let w := globalOrientationCoefficient d.disk a (b q)
  let y := actualSmoothFourCoefficient O t t
  let r := decide (¬0 < w)
  let s := decide (¬0 < y)
  let A := actualCollarCorrectionLinearEquiv s
  let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
  let f := (chartAt V4 t).trans (correctionHomeo s).toOpenPartialHomeomorph
  let fW := F.trans f
  let m := actualOriginalAmbientLocalFourClass d.disk q hq
  have en : q ∈ e.source := ⟨ha,trivial⟩
  have fn : t ∈ f.source := ⟨mem_chart_source _ _,trivial⟩
  have fnW : q ∈ fW.source := ⟨hF,fn⟩
  have hcor : actualSmoothFourCorrection R O t = A := by
    by_cases h : 0 < y
    · have hs : s = false := by simp [s,h]
      change (if 0 < y then ContinuousLinearEquiv.refl ℝ V4 else R) = A
      rw [ite_eq_left h]
      change ContinuousLinearEquiv.refl ℝ V4 = actualCollarCorrectionLinearEquiv s
      rw [hs]
      apply ContinuousLinearEquiv.ext
      rfl
    · have hs : s = true := by simp [s,h]
      change (if 0 < y then ContinuousLinearEquiv.refl ℝ V4 else R) = A
      simp [A,R,hs,h]
  have hR : A.toHomeomorph = correctionHomeo s := by
    ext u
    rfl
  have marked : actualOriginalAmbientIndependentSmoothMark x d G R t =
      (actualNativeChartAtPointEquiv f t fn).symm actualOriginalCubeFourLocalClass := by
    change actualSmoothNativeFourMark R O t = _
    unfold actualSmoothNativeFourMark actualPositiveSmoothPointChart
    rw [hcor]
    simp only [correctedActualFourChart,hR]
    rfl
  obtain ⟨_,_,hd,hpos⟩ := actualFrozenCorrectedOpenOverlap_positive x d G a q hF ha
  have same : (actualNativeChartAtPointEquiv fW q fnW).symm actualOriginalCubeFourLocalClass =
      (actualNativeChartAtPointEquiv e q en).symm actualOriginalCubeFourLocalClass :=
    nativeFourChartMarks_eq_of_positive_overlap e fW q en fnW hd hpos actualOriginalCubeFourLocalClass
  have raw : actualNativeChartAtPointEquiv b q ha m =
      (if 0 < w then (1:ℤ) else -1) • actualOriginalCubeFourLocalClass :=
    actualOriginalAmbientChartFourValue_normalization d.disk a q ha
  have fixed : actualNativeChartAtPointEquiv e q en m = actualOriginalCubeFourLocalClass := by
    rw [nativeChartPoint_correction_readback b q ha r m,raw]
    by_cases pw : 0 < w
    · have hr : r = false := by simp [r,pw]
      rw [hr,ite_eq_left pw,one_smul]
      change integralRelativeHomologyMap 4 (ContinuousMap.id _) _
        actualOriginalCubeFourLocalClass = _
      simp only [integralRelativeHomologyMap_id,LinearMap.id_apply]
    · have hr : r = true := by simp [r,pw]
      rw [hr,ite_eq_right pw,actualCollarReflection_local_four_neg]
      have hs : (-1:ℤ) • actualOriginalCubeFourLocalClass =
          -actualOriginalCubeFourLocalClass := by simp
      exact (congrArg Neg.neg hs).trans (neg_neg _)
  let Gmark := actualOriginalAmbientIndependentSmoothMark x d G R
  have hwRead : (actualNativeChartAtPointEquiv e q en).symm actualOriginalCubeFourLocalClass = m := by
    rw [← fixed,LinearEquiv.symm_apply_apply]
  have fwRead :
      (actualNativeChartAtPointEquiv fW q fnW).symm actualOriginalCubeFourLocalClass = m :=
    same.trans hwRead
  let M := pullNativePointMark F Gmark q hF
  have mco := pullNativePointMark_coordinate F f Gmark q hF fn
  have mu : actualNativeChartAtPointEquiv fW q fnW M = actualOriginalCubeFourLocalClass := by
    change actualNativeChartAtPointEquiv fW q fnW M =
      actualNativeChartAtPointEquiv f t fn (Gmark t) at mco
    refine mco.trans ?_
    change actualNativeChartAtPointEquiv f t fn
      (actualOriginalAmbientIndependentSmoothMark x d G R t) = _
    rw [marked,LinearEquiv.apply_symm_apply]
  have hm : M = m := by
    rw [← fwRead]
    exact (actualNativeChartAtPointEquiv fW q fnW).injective (mu.trans
      ((actualNativeChartAtPointEquiv fW q fnW).apply_symm_apply _).symm)
  change (integralLocalHomologyOpenPartialHomeomorphIso 4 F q hF).toLinearEquiv m = Gmark (F q)
  rw [← hm]
  exact (integralLocalHomologyOpenPartialHomeomorphIso 4 F q hF).toLinearEquiv.apply_symm_apply _

#print axioms actual_CT04_core_matches_smooth_mark
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenCoreMark
