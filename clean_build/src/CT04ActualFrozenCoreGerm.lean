import CT04CanonicalRetainedFrozenChart
import CT04ActualRetainedSmoothMarkWindows
import CT04CanonicalActualSignedCollar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenCoreGerm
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

def frozenCoreContinuous : C(W,Y) :=
  ⟨ambientCore d.disk,core_continuous (J : Set W)⟩

theorem frozenCoreInterior_isOpenEmbedding :
    IsOpenEmbedding (fun z : ↥((J : Set W)ᶜ) => ambientCore d.disk z.val) := by
  let B : Set W := (J : Set W)ᶜ
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((frozenCoreContinuous x d).continuous.comp continuous_subtype_val)
  · exact (originalCore_injective (J : Set W)).comp Subtype.val_injective
  · intro S hS
    have hB : IsOpen B := ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := W) (by simp)).isOpen_compl
    have hSU : IsOpen (Subtype.val '' S : Set W) := hB.isOpenMap_subtype_val _ hS
    have hD : Disjoint (Subtype.val '' S : Set W) (J : Set W) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z,_,rfl⟩ hz
      exact z.property hz
    have eq : (fun z : B => ambientCore d.disk z.val) '' S =
        ambientCore d.disk '' (Subtype.val '' S : Set W) := by
      ext v
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact ⟨b.val,⟨b,hb,rfl⟩,rfl⟩
      · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
        exact ⟨b,hb,rfl⟩
    show IsOpen ((fun z : B => ambientCore d.disk z.val) '' S)
    rw [eq]
    exact originalCore_image_isOpen (J : Set W) _ hSU hD

def frozenCoreOpenGerm (q : W) : OpenPartialHomeomorph W Y :=
  pointGermOfOpenRestriction (frozenCoreContinuous x d) ((J : Set W)ᶜ)
    ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := W) (by simp)).isOpen_compl
    (frozenCoreInterior_isOpenEmbedding x d) q

theorem frozenCoreOpenGerm_source (q : W) :
    (frozenCoreOpenGerm x d q).source = (J : Set W)ᶜ := rfl

theorem frozenCoreOpenGerm_apply (q u : W) :
    frozenCoreOpenGerm x d q u = ambientCore d.disk u := rfl

/-- Literal frozen native chart to smooth G chart through the original core. -/
def frozenCoreRawTransition (a : GlobalBlowupPieces d.disk) (q : W) :
    let := G.ambientCharts
    OpenPartialHomeomorph V4 V4 := by
  let := G.ambientCharts
  exact ((actualOriginalAmbientInteriorChart d.disk a).symm.trans
    (frozenCoreOpenGerm x d q)).trans (chartAt V4 (ambientCore d.disk q))

theorem frozenCoreRawTransition_source (a : GlobalBlowupPieces d.disk) (q : W)
    (hq : q ∈ (J : Set W)ᶜ) (ha : q ∈ (actualOriginalAmbientInteriorChart d.disk a).source) :
    let := G.ambientCharts
    actualOriginalAmbientInteriorChart d.disk a q ∈ (frozenCoreRawTransition x d G a q).source := by
  let := G.ambientCharts
  let e := actualOriginalAmbientInteriorChart d.disk a
  have h : e.symm (e q) = q := e.left_inv ha
  refine ⟨⟨e.map_source ha,?_⟩,?_⟩
  · change e.symm (e q) ∈ (J : Set W)ᶜ
    rwa [h]
  · change ambientCore d.disk (e.symm (e q)) ∈ (chartAt V4 (ambientCore d.disk q)).source
    rw [h]
    exact mem_chart_source V4 _

theorem frozenCoreRawTransition_apply (a : GlobalBlowupPieces d.disk) (q : W) (z : V4) :
    let := G.ambientCharts
    frozenCoreRawTransition x d G a q z =
      chartAt V4 (ambientCore d.disk q)
        (ambientCore d.disk ((actualOriginalAmbientInteriorChart d.disk a).symm z)) := rfl

local notation "I4" => 𝓘(ℝ,V4)

theorem frozenCoreRawTransition_det_from_literal_forms
    (a : GlobalBlowupPieces d.disk) (q : W)
    (ha : q ∈ (actualOriginalAmbientInteriorChart d.disk a).source) :
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.ambientT2
    let z := actualOriginalAmbientInteriorChart d.disk a q
    DifferentiableAt ℝ (frozenCoreRawTransition x d G a q) z ∧
    0 < globalOrientationCoefficient d.disk a z *
      (actualSmoothFourCoefficient G.ambientOrientation (ambientCore d.disk q)
        (ambientCore d.disk q) * (fderiv ℝ (frozenCoreRawTransition x d G a q) z).det) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let e := actualOriginalAmbientInteriorChart d.disk a
  let g := globalPieceChart d.disk a
  let E := g.extend (𝓡∂ 4)
  let z := e q
  let t := ambientCore d.disk q
  have hz : z ∈ e.target := e.map_source ha
  have hzE : z ∈ E.target := interior_subset hz
  have hq : E.symm z = q := e.left_inv ha
  have hm : g ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := by
    rcases a with a | ⟨j,b⟩
    · exact globalExteriorChart_mem_maximalAtlas d.disk a
    · exact globalLocalChart_mem_maximalAtlas d.disk j b
  have he0 : ContMDiffOn I4 (𝓡∂ 4) ∞ E.symm E.target := by
    change ContMDiffOn I4 (𝓡∂ 4) ∞ E.symm (g.extend (𝓡∂ 4)).target
    have hh := contMDiffOn_extend_symm hm
    refine hh.mono ?_
    rw [OpenPartialHomeomorph.extend_target]
    intro x hx
    obtain ⟨v,hv⟩ := hx.2
    have htar : v ∈ g.target := by
      have hi := hx.1
      rw [← hv] at hi
      simpa only [Set.mem_preimage,ModelWithCorners.left_inv] using hi
    exact ⟨v,htar,hv⟩
  have he : MDifferentiableAt I4 (𝓡∂ 4) E.symm z :=
    ((he0.mono (show e.target ⊆ E.target from interior_subset)).contMDiffAt
      (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  let P : V4 → Y := ambientCore d.disk ∘ E.symm
  have hP : P z = t := congrArg (ambientCore d.disk) hq
  have hC : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (ambientCore d.disk) (E.symm z) :=
    (G.ambientCore_smooth _).mdifferentiableAt (by simp)
  have hD : MDifferentiableAt I4 (𝓡 4) P z := hC.comp z he
  have hS : P z ∈ (extChartAt I4 t).source := by rw [hP,extChartAt_source]; exact mem_chart_source _ _
  have hrange : z ∈ Set.range (𝓡∂ 4) :=
    g.extend_target_subset_range («I» := 𝓡∂ 4) hzE
  have hun : UniqueMDiffWithinAt I4 (Set.range (𝓡∂ 4)) z :=
    (𝓡∂ 4).uniqueMDiffOn z hrange
  have hTan : nativeOrientationParameterTangent P z =
      (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d.disk) (E.symm z)).comp
        (globalExtendedChartTangent d.disk a z) := by
    unfold nativeOrientationParameterTangent globalExtendedChartTangent
    rw [mfderiv_comp z hC he,mfderivWithin_eq_mfderiv hun he,ContinuousLinearMap.comp_assoc]
  have funEq : (extChartAt I4 t) ∘ P = (frozenCoreRawTransition x d G a q : V4 → V4) := rfl
  have hChart : MDifferentiableAt (𝓡 4) I4 (extChartAt I4 t) (P z) :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hS)).mdifferentiableAt (by simp)
  have hDiff := (hChart.comp z hD).differentiableAt
  rw [funEq] at hDiff
  refine ⟨hDiff,?_⟩
  have coef := nativeOrientationParameterCoefficient_fixedChart G.ambientOrientation t P z hD hS
  rw [orderedNativeFourMatrixDet] at coef
  have coef' : nativeOrientationParameterCoefficient G.ambientOrientation P z =
      actualSmoothFourCoefficient G.ambientOrientation t t *
        (fderiv ℝ (frozenCoreRawTransition x d G a q) z).det := by
    rw [funEq] at coef
    rw [hP] at coef
    exact coef
  have hp := frozen_cube_coordinate_sign_matches_actual_G x d G a z hzE
  have left : nativeOrientationParameterCoefficient G.ambientOrientation P z =
      (G.ambientOrientation.topForm (ambientCore d.disk (E.symm z))) (fun i =>
        mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d.disk) (E.symm z)
          (globalExtendedChartTangent d.disk a z ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i))) := by
    unfold nativeOrientationParameterCoefficient
    exact congrArg (fun L : V4 →L[ℝ] TangentSpace (𝓡 4) (P z) =>
      G.ambientOrientation.topForm (P z) (fun i =>
        L (EuclideanSpace.basisFun (Fin 4) ℝ i))) hTan
  rw [← coef',left]
  exact hp

open CT04CanonicalActualReflectedCollar CT01IntegralPositiveNativeChartGerm

private theorem mul_reflection_sign_pos (w y L : ℝ) (hw : w ≠ 0)
    (hy : y ≠ 0) (h : 0 < w * (y * L)) :
    0 < (if decide (¬0 < y) then (-1:ℝ) else 1) *
      (L * (if decide (¬0 < w) then (-1:ℝ) else 1)) := by
  by_cases pw : 0 < w <;> by_cases py : 0 < y
  · have m := mul_pos pw py
    simp [pw,py]
    rw [← mul_assoc] at h
    exact pos_of_mul_pos_right h m.le
  · have ny : y < 0 := lt_of_le_of_ne (le_of_not_gt py) hy
    have m := mul_neg_of_pos_of_neg pw ny
    rw [← mul_assoc] at h
    have n := neg_of_mul_pos_right h m.le
    simpa [pw,py] using neg_pos.mpr n
  · have nw : w < 0 := lt_of_le_of_ne (le_of_not_gt pw) hw
    have m := mul_neg_of_neg_of_pos nw py
    rw [← mul_assoc] at h
    have n := neg_of_mul_pos_right h m.le
    simpa [pw,py] using neg_pos.mpr n
  · have nw : w < 0 := lt_of_le_of_ne (le_of_not_gt pw) hw
    have ny : y < 0 := lt_of_le_of_ne (le_of_not_gt py) hy
    have m := mul_pos_of_neg_of_neg nw ny
    rw [← mul_assoc] at h
    simpa [pw,py] using pos_of_mul_pos_right h m.le

/-- Same original point, same original frozen cube and actual G chart:
geometric centered corrected transition acts identically on native origin H4. -/
theorem frozenCoreSignedTransition_local_four_identity
    (a : GlobalBlowupPieces d.disk) (q : W)
    (hq : q ∈ (J : Set W)ᶜ) (ha : q ∈ (actualOriginalAmbientInteriorChart d.disk a).source) :
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.ambientT2
    let t := ambientCore d.disk q
    let z := actualOriginalAmbientInteriorChart d.disk a q
    let r := decide (¬0 < globalOrientationCoefficient d.disk a z)
    let s := decide (¬0 < actualSmoothFourCoefficient G.ambientOrientation t t)
    let e := signedCenteredTransition (frozenCoreRawTransition x d G a q) z r s
    ∃ (h0 : (0:V4) ∈ e.source) (hz : e 0 = 0),
      (eqToHom (congrArg (integralLocalHomology 4) hz)).hom.comp
        (integralLocalHomologyOpenPartialHomeomorphIso 4 e 0 h0).hom.hom = LinearMap.id := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let z := actualOriginalAmbientInteriorChart d.disk a q
  let t := ambientCore d.disk q
  let w := globalOrientationCoefficient d.disk a z
  let y := actualSmoothFourCoefficient G.ambientOrientation t t
  let r := decide (¬0 < w)
  let s := decide (¬0 < y)
  let e0 := frozenCoreRawTransition x d G a q
  let e := signedCenteredTransition e0 z r s
  let L := fderiv ℝ e0 z
  obtain ⟨hd,h⟩ := frozenCoreRawTransition_det_from_literal_forms x d G a q ha
  have hw : w ≠ 0 := by
    intro hz
    have bad : 0 < w * (y * L.det) := h
    rw [hz, zero_mul] at bad
    exact (lt_irrefl 0) bad
  have hy : y ≠ 0 := actualSmoothFourCoefficient_ne_zero G.ambientOrientation t
  have hp : 0 < (if s then (-1:ℝ) else 1) * (L.det * (if r then (-1:ℝ) else 1)) :=
    mul_reflection_sign_pos w y L.det hw hy h
  let A := (correction s).comp (L.comp (correction r))
  have der : HasFDerivAt e A 0 := signedCentered_derivative e0 z r s hd.hasFDerivAt
  have det : 0 < LinearMap.det A.toLinearMap := by
    change 0 < LinearMap.det ((correction s).toLinearMap.comp
      (L.toLinearMap.comp (correction r).toLinearMap))
    rw [LinearMap.det_comp,LinearMap.det_comp,correction_det,correction_det]
    exact hp
  let U := A.toContinuousLinearEquivOfDetNeZero det.ne'
  have h0 : 0 ∈ e.source := signedCentered_source e0 z r s
    (frozenCoreRawTransition_source x d G a q hq ha)
  have hz : e 0 = 0 := signedCentered_zero e0 z r s
  exact ⟨h0,hz,centered_positive_chart_local_degree e h0 hz U der det 3 (by simp)⟩

#check contMDiffOn_extend_symm
#check OpenPartialHomeomorph.extend_target_subset_range
#check ModelWithCorners.uniqueMDiffOn
#check globalExteriorChart_mem_maximalAtlas
#check globalLocalChart_mem_maximalAtlas
#check ContinuousLinearMap.comp_assoc
#print globalExtendedChartTangent
#print globalPieceChart
#print actualOriginalAmbientInteriorChart
#print axioms frozenCoreInterior_isOpenEmbedding
#print axioms frozenCoreOpenGerm_source
#print axioms frozenCoreOpenGerm_apply
#print axioms frozenCoreRawTransition_source
#print axioms frozenCoreRawTransition_apply
#print axioms frozenCoreRawTransition_det_from_literal_forms
#print axioms frozenCoreSignedTransition_local_four_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenCoreGerm
