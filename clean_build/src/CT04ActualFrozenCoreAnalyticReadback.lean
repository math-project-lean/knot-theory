import CT04ActualFrozenCoreGerm
import CT04ActualOriginalAmbientSmoothMarks

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenCoreAnalyticReadback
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
local notation "R" => capAttachmentOriginalPiece x d G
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
open CT01IntegralPhysicalChartCompatibility

/-- The modeled positive-degree source and the actual corrected frozen/G
coordinates are the same functions on the same retained overlap. -/
theorem frozenCoreSignedCharts_registered_germ
    (a : GlobalBlowupPieces d.disk) (q : W) (r s : Bool)
    (hq : q ∈ (J : Set W)ᶜ) (ha : q ∈ (actualOriginalAmbientInteriorChart d.disk a).source) :
    let := G.ambientCharts
    let b := actualOriginalAmbientInteriorChart d.disk a
    let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
    let f := (frozenCoreOpenGerm x d q).trans
      ((chartAt V4 (ambientCore d.disk q)).trans (correctionHomeo s).toOpenPartialHomeomorph)
    let g := signedCenteredTransition (frozenCoreRawTransition x d G a q) (b q) r s
    let C := (recenteredLocalChart e q).trans g
    let F := recenteredLocalChart f q
    ∃ U : Set W, IsOpen U ∧ q ∈ U ∧ U ⊆ C.source ∧ U ⊆ F.source ∧ EqOn C F U := by
  let := G.ambientCharts
  let b := actualOriginalAmbientInteriorChart d.disk a
  let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
  let f := (frozenCoreOpenGerm x d q).trans
    ((chartAt V4 (ambientCore d.disk q)).trans (correctionHomeo s).toOpenPartialHomeomorph)
  let raw := frozenCoreRawTransition x d G a q
  let g := signedCenteredTransition raw (b q) r s
  let C := (recenteredLocalChart e q).trans g
  let F := recenteredLocalChart f q
  have eq : q ∈ e.source := ⟨ha,trivial⟩
  have fq : q ∈ f.source := ⟨hq,mem_chart_source _ _,trivial⟩
  have f0 := recenteredLocalChart_mem f q fq
  have e0 := recenteredLocalChart_mem e q eq
  have g0 : (0:V4) ∈ g.source :=
    signedCentered_source raw (b q) r s (frozenCoreRawTransition_source x d G a q hq ha)
  have gq : recenteredLocalChart e q q ∈ g.source :=
    (recenteredLocalChart_point e q).symm ▸ g0
  let U := b.source ∩ (C.source ∩ F.source)
  refine ⟨U,b.open_source.inter (C.open_source.inter F.open_source),
    ⟨ha,⟨e0,gq⟩,f0⟩,fun u h => h.2.1,fun u h => h.2.2,?_⟩
  intro u hu
  change g (recenteredLocalChart e q u) = recenteredLocalChart f q u
  rw [signedCentered_apply,recenteredLocalChart_apply,recenteredLocalChart_apply]
  change correction s (raw (correction r (correction r (b u) - correction r (b q)) + b q) -
      raw (b q)) =
    correction s (chartAt V4 (ambientCore d.disk q) (ambientCore d.disk u)) -
      correction s (chartAt V4 (ambientCore d.disk q) (ambientCore d.disk q))
  rw [map_sub (correction r),correction_twice,correction_twice,sub_add_cancel,
    ← map_sub (correction s),frozenCoreRawTransition_apply,frozenCoreRawTransition_apply]
  rw [b.left_inv hu.1,b.left_inv ha]

open CT04ActualGP02MarkPatchGlue CT04ActualGP02CenteredMarkCompatibility

-- Unexecuted alternate receiver. Unlike the general H4 compositor this derives
-- the exact same-q overlap as a function using the two genuine chart inverses.
open CT04CanonicalActualReflectedCollar CT04ActualFrozenCoreGerm
open CT01IntegralPositiveNativeChartGerm CT01IntegralPhysicalChartCompatibility

/-- Exact raw transition under the two physical chart reflections, no
translation and no neighborhood transport of a local homology cast required. -/
theorem actualFrozenCorrectedOpenOverlap
    (a : GlobalBlowupPieces d.disk) (q : W) (r s : Bool) :
    let := G.ambientCharts
    let b := actualOriginalAmbientInteriorChart d.disk a
    let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
    let f := (frozenCoreOpenGerm x d q).trans
      ((chartAt V4 (ambientCore d.disk q)).trans (correctionHomeo s).toOpenPartialHomeomorph)
    (actualRelativeChartOverlap e f : V4 → V4) =
      fun z => correction s (frozenCoreRawTransition x d G a q (correction r z)) := by
  rfl

/-- Once the strictly verified raw analytic sign is normalized by the two
chosen reflections, ordinary physicalChartToZero_positive_overlap gives
the same original marked point readback directly. -/
theorem actualFrozenCorrectedOpenOverlap_hasFDerivAt
    (a : GlobalBlowupPieces d.disk) (q : W) (r s : Bool)
    (ha : q ∈ (actualOriginalAmbientInteriorChart d.disk a).source) :
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.ambientT2
    let b := actualOriginalAmbientInteriorChart d.disk a
    let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
    let f := (frozenCoreOpenGerm x d q).trans
      ((chartAt V4 (ambientCore d.disk q)).trans (correctionHomeo s).toOpenPartialHomeomorph)
    let L := fderiv ℝ (frozenCoreRawTransition x d G a q) (b q)
    HasFDerivAt (actualRelativeChartOverlap e f)
      ((correction s).comp (L.comp (correction r))) (e q) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let b := actualOriginalAmbientInteriorChart d.disk a
  let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
  let f := (frozenCoreOpenGerm x d q).trans
    ((chartAt V4 (ambientCore d.disk q)).trans (correctionHomeo s).toOpenPartialHomeomorph)
  let raw := frozenCoreRawTransition x d G a q
  let L := fderiv ℝ raw (b q)
  have hv : correction r (e q) = b q := correction_twice r (b q)
  have rhs := (frozenCoreRawTransition_det_from_literal_forms x d G a q ha).1.hasFDerivAt
  have hh : HasFDerivAt raw L (correction r (e q)) := hv.symm ▸ rhs
  change HasFDerivAt (actualRelativeChartOverlap e f)
    ((correction s).comp (L.comp (correction r))) (e q)
  rw [actualFrozenCorrectedOpenOverlap x d G a q r s]
  exact (correction s).hasFDerivAt.comp (e q) (hh.comp (e q) (correction r).hasFDerivAt)

private theorem signed_det_pattern (w y a : ℝ) (hw : w ≠ 0) (hy : y ≠ 0)
    (h : 0 < w * (y * a)) :
    0 < (if decide (¬0 < y) then (-1:ℝ) else 1) *
      (a * (if decide (¬0 < w) then (-1:ℝ) else 1)) := by
  rw [←mul_assoc] at h
  by_cases pw : 0 < w <;> by_cases py : 0 < y
  · simpa [pw,py] using pos_of_mul_pos_right h (mul_pos pw py).le
  · have ny : y < 0 := lt_of_le_of_ne (le_of_not_gt py) hy
    simpa [pw,py] using
      neg_pos.mpr (neg_of_mul_pos_right h (mul_neg_of_pos_of_neg pw ny).le)
  · have nw : w < 0 := lt_of_le_of_ne (le_of_not_gt pw) hw
    simpa [pw,py] using
      neg_pos.mpr (neg_of_mul_pos_right h (mul_neg_of_neg_of_pos nw py).le)
  · have nw : w < 0 := lt_of_le_of_ne (le_of_not_gt pw) hw
    have ny : y < 0 := lt_of_le_of_ne (le_of_not_gt py) hy
    simpa [pw,py] using pos_of_mul_pos_right h (mul_pos_of_neg_of_neg nw ny).le

/-- Pointwise comparison for the actual corrected frozen and G chart
at q, using existing positive native overlap and no type-cast diagram. -/
theorem actualFrozenCorrectedOpenOverlap_positive
    (a : GlobalBlowupPieces d.disk) (q : W) (hq : q ∈ (J:Set W)ᶜ)
    (ha : q ∈ (actualOriginalAmbientInteriorChart d.disk a).source)
    :
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.ambientT2
    let t := ambientCore d.disk q
    let b := actualOriginalAmbientInteriorChart d.disk a
    let r := decide (¬0 < globalOrientationCoefficient d.disk a (b q))
    let s := decide (¬0 < actualSmoothFourCoefficient G.ambientOrientation t t)
    let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
    let f := (frozenCoreOpenGerm x d q).trans
      ((chartAt V4 t).trans (correctionHomeo s).toOpenPartialHomeomorph)
    q ∈ e.source ∧ q ∈ f.source ∧
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e q) ∧
      0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e q)).toLinearMap := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let t := ambientCore d.disk q
  let b := actualOriginalAmbientInteriorChart d.disk a
  let w := globalOrientationCoefficient d.disk a (b q)
  let y := actualSmoothFourCoefficient G.ambientOrientation t t
  let r := decide (¬0 < w)
  let s := decide (¬0 < y)
  let e := b.trans (correctionHomeo r).toOpenPartialHomeomorph
  let f := (frozenCoreOpenGerm x d q).trans
    ((chartAt V4 t).trans (correctionHomeo s).toOpenPartialHomeomorph)
  let L := fderiv ℝ (frozenCoreRawTransition x d G a q) (b q)
  let A := (correction s).comp (L.comp (correction r))
  let g := actualRelativeChartOverlap e f
  have de : HasFDerivAt g A (e q) :=
    actualFrozenCorrectedOpenOverlap_hasFDerivAt x d G a q r s ha
  have h : 0 < w * (y * L.det) :=
    (frozenCoreRawTransition_det_from_literal_forms x d G a q ha).2
  have hw : w ≠ 0 := by
    intro hz
    have bad := h
    rw [hz,zero_mul] at bad
    exact (lt_irrefl 0) bad
  have hy : y ≠ 0 := actualSmoothFourCoefficient_ne_zero G.ambientOrientation t
  have pos : 0 < LinearMap.det (fderiv ℝ g (e q)).toLinearMap := by
    rw [de.fderiv]
    change 0 < LinearMap.det ((correction s).toLinearMap.comp
      (L.toLinearMap.comp (correction r).toLinearMap))
    rw [LinearMap.det_comp,LinearMap.det_comp,correction_det,correction_det]
    exact signed_det_pattern w y L.det hw hy h
  exact ⟨⟨ha,trivial⟩,⟨hq,mem_chart_source _ _,trivial⟩,de.differentiableAt,pos⟩

#print axioms frozenCoreSignedCharts_registered_germ
#print axioms actualFrozenCorrectedOpenOverlap
#print axioms actualFrozenCorrectedOpenOverlap_hasFDerivAt
#print axioms actualFrozenCorrectedOpenOverlap_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenCoreAnalyticReadback
