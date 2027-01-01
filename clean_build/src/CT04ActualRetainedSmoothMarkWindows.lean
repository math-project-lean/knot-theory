import CT04ActualGP02MarkPatchGlue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualRetainedSmoothMarkWindows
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
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
open CT01ActualSmoothChartOverlap CT04ActualGP02MarkPatchGlue
local notation "I4" => 𝓘(ℝ,E4)

section FourCharts
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y]
  [IsManifold I4 ∞ Y] [T2Space Y]

/-- The literal smooth volume in one fixed actual ambient Euclidean chart. -/
def actualSmoothFourCoefficient (O : SmoothOrientation (n:=4) Y) (j p : Y) :=
  let e := extChartAt I4 j
  O.topForm (e.symm (e p)) (chartFrame j (e p))

theorem actualSmoothFourCoefficient_ne_zero (O : SmoothOrientation (n:=4) Y) (p : Y) :
    actualSmoothFourCoefficient O p p ≠ 0 := by
  let e := extChartAt I4 p
  have ps : p ∈ e.source := mem_extChartAt_source _
  intro hz
  have h := nativeOrientation_fixedChart_coefficient O p p ps
  change _ = actualSmoothFourCoefficient O p p at h
  rw [hz] at h
  let b := nativeOrientationChartBasis p p ps
  have hb : O.topForm p b = 0 := by
    change O.topForm p (fun i => b i) = 0
    simpa only [b,nativeOrientationChartBasis_apply] using h
  exact O.nonvanishing p (ContinuousAlternatingMap.toAlternatingMap_injective
    ((AlternatingMap.map_basis_eq_zero_iff b (O.topForm p).toAlternatingMap).mp hb))

theorem actualSmoothFourCoefficient_continuousAt
    (O : SmoothOrientation (n:=4) Y) (j p : Y) (hp : p ∈ (chartAt E4 j).source) :
    ContinuousAt (actualSmoothFourCoefficient O j) p := by
  let e := extChartAt I4 j
  let f := fun z : E4 => O.topForm (e.symm z) (chartFrame j z)
  have hps : p ∈ e.source := by rw [extChartAt_source]; exact hp
  have cf : ContinuousOn f e.target := (O.coefficients_smooth j).continuousOn
  exact (cf.continuousAt ((isOpen_extChartAt_target j).mem_nhds (e.map_source hps))).comp
    ((continuousOn_extChartAt («I» := I4) j).continuousAt ((isOpen_extChartAt_source j).mem_nhds hps))

variable (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1)

def actualSmoothFourCorrection (O : SmoothOrientation (n:=4) Y) (p : Y) : E4 ≃L[ℝ] E4 :=
  if 0 < actualSmoothFourCoefficient O p p then ContinuousLinearEquiv.refl ℝ E4 else R

include Rdet in
theorem actualSmoothFourCorrection_pos (O : SmoothOrientation (n:=4) Y) (p : Y) :
    0 < (actualSmoothFourCorrection R O p).toContinuousLinearMap.det *
      actualSmoothFourCoefficient O p p := by
  unfold actualSmoothFourCorrection
  have nz := actualSmoothFourCoefficient_ne_zero O p
  by_cases h : 0 < actualSmoothFourCoefficient O p p
  · rw [ite_eq_left h]
    simpa [ContinuousLinearMap.det] using h
  · rw [ite_eq_right h,Rdet]
    have hn := lt_of_le_of_ne (le_of_not_gt h) nz
    linarith

include Rdet in
/-- The correction is fixed once at the chart's defining point and keeps
its physical sign on a true neighborhood, not pointwise redefined there. -/
theorem actualSmoothFourCorrection_window (O : SmoothOrientation (n:=4) Y) (j : Y) :
    ∃ U : Set Y, IsOpen U ∧ j ∈ U ∧ U ⊆ (chartAt E4 j).source ∧
      ∀ p ∈ U, 0 < (actualSmoothFourCorrection R O j).toContinuousLinearMap.det *
        actualSmoothFourCoefficient O j p := by
  have hs := mem_chart_source E4 j
  have hc := actualSmoothFourCoefficient_continuousAt O j j hs
  have hp := actualSmoothFourCorrection_pos R Rdet O j
  have near : ∀ᶠ p in 𝓝 j, 0 < (actualSmoothFourCorrection R O j).toContinuousLinearMap.det *
      actualSmoothFourCoefficient O j p :=
    (continuousAt_const.mul hc).eventually (Ioi_mem_nhds hp)
  obtain ⟨U,inc,op,hj⟩ := mem_nhds_iff.mp near
  exact ⟨U ∩ (chartAt E4 j).source,op.inter (chartAt E4 j).open_source,⟨hj,hs⟩,
    inter_subset_right,fun p hp => inc hp.1⟩

theorem orderedNativeFourMatrixDet (L : E4 →L[ℝ] E4) :
    (Matrix.det (fun i j : Fin 4 => (L (EuclideanSpace.basisFun (Fin 4) ℝ j)).ofLp i)) = L.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hh := LinearMap.det_toMatrix b L.toLinearMap
  rw [←show LinearMap.det L.toLinearMap = L.det from rfl,←hh]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply,b,OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

private theorem nativeFourParam_coefficient (O : SmoothOrientation (n:=4) Y)
    (p : Y) (f : E4 → Y) (z : E4)
    (df : MDifferentiableAt I4 I4 f z) (hz : f z ∈ (extChartAt I4 p).source) :
    nativeOrientationParameterCoefficient O f z = actualSmoothFourCoefficient O p (f z) *
      (fderiv ℝ ((extChartAt I4 p) ∘ f) z).det := by
  rw [nativeOrientationParameterCoefficient_fixedChart O p f z df hz,orderedNativeFourMatrixDet]
  rfl

theorem actualSmoothFourJacobian (O : SmoothOrientation (n:=4) Y) (j k p : Y)
    (jp : p ∈ (chartAt E4 j).source) (kp : p ∈ (chartAt E4 k).source) :
    actualSmoothFourCoefficient O j p =
      actualSmoothFourCoefficient O k p *
        (fderiv ℝ (actualRelativeChartOverlap (chartAt E4 j) (chartAt E4 k)) (chartAt E4 j p)).det := by
  let e := chartAt E4 j
  let z := e p
  have tz : z ∈ e.target := e.map_source jp
  have df : MDifferentiableAt I4 I4 e.symm z :=
    ((contMDiffOn_chart_symm («I» := I4) (n := ∞) (x :=j)).contMDiffAt
      (e.open_target.mem_nhds tz)).mdifferentiableAt (by simp)
  have jj : e.symm z ∈ (extChartAt I4 j).source := by rw [e.left_inv jp,extChartAt_source];exact jp
  have kk : e.symm z ∈ (extChartAt I4 k).source := by rw [e.left_inv jp,extChartAt_source];exact kp
  have eq := (nativeFourParam_coefficient O j e.symm z df jj).symm.trans
    (nativeFourParam_coefficient O k e.symm z df kk)
  rw [show e.symm z = p from e.left_inv jp] at eq
  have idloc : (fun w => extChartAt I4 j (e.symm w)) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨e.target,e.open_target.mem_nhds tz,fun w hw => e.right_inv hw⟩
  have der := idloc.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (extChartAt I4 j ∘ e.symm) z = _ at der
  rw [der,fderiv_id] at eq
  simpa [ContinuousLinearMap.det] using eq

def correctedActualFourChart (p : Y) (A : E4 ≃L[ℝ] E4) : OpenPartialHomeomorph Y E4 :=
  (chartAt E4 p).trans A.toHomeomorph.toOpenPartialHomeomorph

theorem correctedActualFourChart_source (p : Y) (A : E4 ≃L[ℝ] E4) :
    (correctedActualFourChart p A).source = (chartAt E4 p).source := by
  rw [correctedActualFourChart,OpenPartialHomeomorph.trans_source]
  change (chartAt E4 p).source ∩ _ ⁻¹' univ = _
  rw [preimage_univ,inter_univ]

/-- True native smooth G orientation: two locally physically positive
coordinates have positive Jacobian on their actual overlap. -/
theorem correctedActualFourChart_overlap (O : SmoothOrientation (n:=4) Y)
    (j k p : Y) (A B : E4 ≃L[ℝ] E4)
    (jp : p ∈ (chartAt E4 j).source) (kp : p ∈ (chartAt E4 k).source)
    (pos₁ : 0 < A.toContinuousLinearMap.det * actualSmoothFourCoefficient O j p)
    (pos₂ : 0 < B.toContinuousLinearMap.det * actualSmoothFourCoefficient O k p) :
    let e := correctedActualFourChart j A
    let f := correctedActualFourChart k B
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det := by
  let e := correctedActualFourChart j A
  let f := correctedActualFourChart k B
  have he : p ∈ e.source := ⟨jp,trivial⟩
  have hf : p ∈ f.source := ⟨kp,trivial⟩
  have es : ContMDiffOn I4 I4 ∞ e.symm e.target := by
    have hmaps : MapsTo (A.symm : E4 → E4) e.target (chartAt E4 j).target := fun _ h => h.2
    exact (contMDiffOn_chart_symm («I» := I4) (n := ∞) (x :=j)).comp
      A.symm.contDiff.contMDiff.contMDiffOn hmaps
  have ff : ContMDiffOn I4 I4 ∞ f f.source := by
    apply B.contDiff.contMDiff.comp_contMDiffOn
    exact (contMDiffOn_chart («I» := I4) (n := ∞) (x :=k)).mono inter_subset_left
  have dd := smooth_actual_coordinate_overlap e f p he hf es ff
  refine ⟨dd,?_⟩
  refine form_calibrated_overlap_positive (chartAt E4 j) (chartAt E4 k) e f p jp kp he hf
    A B (fun _ => rfl) (fun _ => rfl) A.differentiableAt B.differentiableAt
    (canonical_native_chart_overlap_differentiable j k p jp kp) dd _ _ ?_ ?_
    (actualSmoothFourJacobian O j k p jp kp)
  · change 0 < (fderiv ℝ (⇑A.toContinuousLinearMap) (chartAt E4 j p)).det * _
    rw [A.toContinuousLinearMap.fderiv]
    exact pos₁
  · change 0 < (fderiv ℝ (⇑B.toContinuousLinearMap) (chartAt E4 k p)).det * _
    rw [B.toContinuousLinearMap.fderiv]
    exact pos₂
end FourCharts

#print axioms actualSmoothFourCorrection_window
#print axioms orderedNativeFourMatrixDet
#print axioms actualSmoothFourJacobian
#print axioms correctedActualFourChart_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualRetainedSmoothMarkWindows
