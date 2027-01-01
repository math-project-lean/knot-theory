import KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeEndCompatibilityBundle
import KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamNormalOrientationBundle
import Mathlib.LinearAlgebra.Determinant
import KnotHolonomy.ContractRevision20261026.NativeActualJointConeProductMetricBundle

/- Exact original non-import body 1. -/
section

/-!
The actual original native normal pair and the actual T-gauged chart pair
are compared in the SAME ambient tangent space and the SAME surface-first
orientation.  Positivity of det(T) is used only through conjugation in the
preserved original quotient.  The native pair is never reflected.

The complete end-frame comparison below concerns the concrete restricted
chart family, before any final Raw record is constructed.  Its raw normal
transition is the derivative of the literal original tube, and its preferred
transition uses the original generated phase.  The original positive-time
contract is retained, while the native sign supplier also includes time0.

Unexecuted candidate.  The94 and64 imports denote the planned actual single
owners, with their namespaces preserved.  They are pending genuine native
qualification at writing; no standalone aliases or qualification credit are
provided here.  Raw, final Euler/intersection and other global obligations
are not concluded by this source.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubeOrientation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualSurfaceCoordinateDerivative
open NativeActualSurfaceOrientationCoefficient NativeActualNormalQuotientCoordinates
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open NativeAdaptedChartOrientationOperations NativeActualPositiveNormalTransition
open NativePositiveNormalTransition NativePreferredEndRate
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalMetric NativeActualRelativeGaugedNormalCharts
open NativeActualRelativeGaugedNormalFrame NativeActualRelativeNormalEndAgreement
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualRelativeOriginalEndConnectionRate
open NativeActualPreferredModelExtension NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredOriginalEndConnectionRate NativeActualWholeSeamQuotientLift
open NativeOriginalWholeSeamNormalOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.orthogonalFrameDet_linearMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.orthogonalFrameDet_comp,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualGaugedNormalTransition_original_det,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualGaugedNormalChart_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualPreferredRestrictedNormalChart_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.originalEndNativeNormal_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.originalEndNativeNormal_orientation_basis,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.alternating_four_smul_first,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.originalEndSeamChartMatrix_det_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.originalEndSeamChartMatrix_positiveOrthogonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualGaugedOriginalEndNormalTransition_positiveOrthogonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualPreferredOriginalEndNormalTransition_positiveOrthogonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.positiveOrthogonal_comp_actual,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.preferredRotationCLM_positiveOrthogonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualPreferredOriginalTube_frame_comparison,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualPreferredPreferredTube_frame_comparison,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison.actualPreferredEndNormalFrameComparison
  ] do
    if env.contains name then
      throwError "Actual preferred end-frame comparison declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison

variable {K : Representative} {d : ImmersedDisk K}

/-- The literal two-coordinate signed determinant equals the basis-independent
linear determinant, with the ORIGINAL coordinate order. -/
theorem orthogonalFrameDet_linearMap (g : Model 2 →L[ℝ] Model 2) :
    orthogonalFrameDet g = LinearMap.det g.toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe]
  unfold orthogonalFrameDet
  ring

theorem orthogonalFrameDet_comp (g h : Model 2 →L[ℝ] Model 2) :
    orthogonalFrameDet (g.comp h) = orthogonalFrameDet g * orthogonalFrameDet h := by
  rw [orthogonalFrameDet_linearMap, orthogonalFrameDet_linearMap,
    orthogonalFrameDet_linearMap]
  exact LinearMap.det_comp g.toLinearMap h.toLinearMap

/-- The new-to-original derivative transition is the actual conjugate of
the explicit T.  In particular its determinant uses no replacement metric
or new quotient orientation. -/
theorem actualGaugedNormalTransition_original_det (G : Geometry d) (s p : Surface d)
    (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    orthogonalFrameDet
      (normalTransition G (actualRelativeGaugedNormalChart G s)
        (givenNormalizedNormalCharts G s)
        (baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p))) =
      LinearMap.det (actualRelativeNormalAutomorphism G p).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  let C := actualRelativeGaugedNormalChart G s
  let O := givenNormalizedNormalCharts G s
  have ho : p ∈ normalizedBaseSet G s :=
    ((actualRelativeGaugedChart_surface_target_iff G s p).mp hp).1
  let E := chartNormalQuotientEquiv G O p ho
  let T := actualRelativeNormalAutomorphism G p
  let g := normalTransition G C O (baseCoordinates (surfaceCoordinates G C p))
  have hg : g.toLinearMap =
      E.symm.toLinearMap.comp (T.toLinearMap.comp E.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change normalTransition G C O (baseCoordinates (surfaceCoordinates G C p)) v =
      E.symm (T (E v))
    rw [← chartNormalQuotientChange_eq_original G C O p hp ho v]
    change E.symm (chartNormalQuotientEquiv G C p hp v) = E.symm (T (E v))
    rw [actualRelativeGaugedChart_quotientEquiv_apply G s p hp v]
    congr 1
    change T ((actualNormalTrivialization G s).symmL ℝ p v) = T (E v)
    rw [actualOriginalNormalizedFrame_eq_chartFrame G s p ho v]
  change orthogonalFrameDet g = LinearMap.det T.toLinearMap
  rw [orthogonalFrameDet_linearMap, hg]
  exact LinearMap.det_conj T.toLinearMap E.symm

/-- Every actual T-gauged chart has the ORIGINAL surface-first positive
normal condition.  This is derived from the actual T determinant and actual
derivative transition, not supplied as a chart-selection hypothesis. -/
theorem actualGaugedNormalChart_positive (G : Geometry d) (s : Surface d) :
    PositiveNormalChartCondition G (actualRelativeGaugedNormalChart G s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  apply (positiveNormalChartCondition_iff G _).mpr
  intro p hp v hv
  let C := actualRelativeGaugedNormalChart G s
  let O := givenNormalizedNormalCharts G s
  have ho : p ∈ normalizedBaseSet G s :=
    ((actualRelativeGaugedChart_surface_target_iff G s p).mp hp).1
  have hO : 0 < normalOrientationForm G O p v :=
    (positiveNormalChartCondition_iff G O).mp (givenNormalizedNormalCharts_positive G s)
      p ho v hv
  have hform := normalOrientationForm_original_transition G C O p hp ho v
  change normalOrientationForm G C p v =
    orthogonalFrameDet (normalTransition G C O
      (baseCoordinates (surfaceCoordinates G C p))) * normalOrientationForm G O p v at hform
  rw [actualGaugedNormalTransition_original_det G s p hp] at hform
  rw [hform]
  exact mul_pos (actualRelativeNormalAutomorphism_det_positive G p) hO

/-- The actual base-only restriction preserves this proved condition,
with the entire original chart family still covering the surface. -/
theorem actualPreferredRestrictedNormalChart_positive (G : Geometry d) (s : Surface d) :
    PositiveNormalChartCondition G (actualPreferredRestrictedNormalChart G s) := by
  exact restrictNormalChart_positive G (actualRelativeGaugedNormalChart G s)
    (actualPreferredNormalCoreSource G s) (actualPreferredNormalCoreSource_isOpen G s)
    (actualGaugedNormalChart_positive G s)

/-- Coordinates of the literal native normal pair in the actual chart
ambient basis.  The quotient-class identity comes from the proved SAME
new-frame equation; the native velocity is not silently renamed a frame. -/
theorem originalEndNativeNormal_coordinates (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source)
    (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let p := originalEndSurfacePoint d side c t
    let C := actualRelativeGaugedNormalChart G s
    let hp := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hs, hb⟩
    (chartAmbientBasis G C p hp).repr
        (wholeSeamNormalVelocity G side (surfaceMap d p)
          (EuclideanSpace.basisFun (Fin 2) ℝ j)) ⟨i.val + 2, by omega⟩ =
      (actualRelativeSeamChartMatrix G side s (fixedSurfaceChart G s p)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let p := originalEndSurfacePoint d side c t
  let C := actualRelativeGaugedNormalChart G s
  let hp := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hs, hb⟩
  let E := chartNormalQuotientEquiv G C p hp
  let g := actualRelativeSeamChartMatrix G side s (fixedSurfaceChart G s p)
  let v := EuclideanSpace.basisFun (Fin 2) ℝ j
  let n := wholeSeamNormalVelocity G side (surfaceMap d p) v
  have hf : E (g v) = (actualSurfaceTangentRange G p).mkQ n := by
    change chartNormalQuotientEquiv G C p hp (g v) = _
    rw [actualRelativeGaugedChart_quotientEquiv_apply G s p hp (g v)]
    exact actualRelativeSeamChartMatrix_originalEnd_frame G side s c t hs hb v
  have hq : E.symm ((actualSurfaceTangentRange G p).mkQ n) = g v := by
    rw [← hf, LinearEquiv.symm_apply_apply]
  have hc := chartNormalQuotientEquiv_symm_mkQ G C p hp n
  have hi := congrArg (fun w : Model 2 => w i) (hc.symm.trans hq)
  rw [chartAmbientBasis_repr_apply]
  rw [NativeCanonicalEndChart.original_normalProjection_eq] at hi
  fin_cases i <;>
    simpa [NativeCanonicalEndChart.endNormalCoordinates, p, C, hp, n, g, v] using hi

/-- Exact original surface-basis orientation comparison.  No absolute
determinant, reversed pair or new surface basis is used. -/
theorem originalEndNativeNormal_orientation_basis (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let p := originalEndSurfacePoint d side c t
    let C := actualRelativeGaugedNormalChart G s
    let hp := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hs, hb⟩
    let b := surfaceCoordinateBasis G C p hp
    let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p
    let N := wholeSeamNormalVelocity G side (surfaceMap d p)
    G.ambientOrientation.topForm (surfaceMap d p)
        ![D (b 0), D (b 1), N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] =
      orthogonalFrameDet (actualRelativeSeamChartMatrix G side s (fixedSurfaceChart G s p)) *
        normalOrientationForm G C p b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let p := originalEndSurfacePoint d side c t
  let C := actualRelativeGaugedNormalChart G s
  let hp := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hs, hb⟩
  let B := chartAmbientBasis G C p hp
  let N := wholeSeamNormalVelocity G side (surfaceMap d p)
  let g := actualRelativeSeamChartMatrix G side s (fixedSurfaceChart G s p)
  rw [normalOrientationForm_apply, ← chartAmbientBasis_frame G C p hp]
  rw [← chartAmbientBasis_surface G C p hp (0 : Fin 2),
    ← chartAmbientBasis_surface G C p hp (1 : Fin 2)]
  change G.ambientOrientation.topForm (surfaceMap d p)
    ![B (0 : Fin 4), B (1 : Fin 4), N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] =
    orthogonalFrameDet g * G.ambientOrientation.topForm (surfaceMap d p) B
  rw [alternating_four_first_two]
  have h0 (j : Fin 2) := originalEndNativeNormal_coordinates G side s c t hs hb 0 j
  have h1 (j : Fin 2) := originalEndNativeNormal_coordinates G side s c t hs hb 1 j
  change ∀ j : Fin 2,
    B.repr (N (EuclideanSpace.basisFun (Fin 2) ℝ j)) (2 : Fin 4) =
      (g (EuclideanSpace.basisFun (Fin 2) ℝ j)) 0 at h0
  change ∀ j : Fin 2,
    B.repr (N (EuclideanSpace.basisFun (Fin 2) ℝ j)) (3 : Fin 4) =
      (g (EuclideanSpace.basisFun (Fin 2) ℝ j)) 1 at h1
  rw [h0 0, h1 1, h1 0, h0 1]
  exact mul_comm _ _

/-- Only multilinearity in the original first surface column. -/
theorem alternating_four_smul_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (A : ContinuousAlternatingMap ℝ V ℝ (Fin 4))
    (a : ℝ) (v0 v1 n0 n1 : V) :
    A ![a • v0, v1, n0, n1] = a * A ![v0, v1, n0, n1] := by
  have h := A.toAlternatingMap.map_update_smul ![v0, v1, n0, n1] (0 : Fin 4) a v0
  have hl : Function.update (![v0, v1, n0, n1] : Fin 4 → V) 0 (a • v0) =
      ![a • v0, v1, n0, n1] := by
    funext i
    fin_cases i <;> simp
  have hr : Function.update (![v0, v1, n0, n1] : Fin 4 → V) 0 v0 =
      ![v0, v1, n0, n1] := by
    funext i
    fin_cases i <;> simp
  rw [hl, hr] at h
  exact h

/-- The two actual positive normal pairs force the signed original end
matrix determinant to be positive.  The native positivity supplier covers
all original EndTime, including0; no desired sign is a premise. -/
theorem originalEndSeamChartMatrix_det_positive (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    0 < orthogonalFrameDet
      (actualRelativeSeamChartMatrix G side s
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p := originalEndSurfacePoint d side c t
  let C := actualRelativeGaugedNormalChart G s
  let hp := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hs, hb⟩
  let b := surfaceCoordinateBasis G C p hp
  let A := G.ambientOrientation.topForm (surfaceMap d p)
  let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p
  let N := wholeSeamNormalVelocity G side (surfaceMap d p)
  let g := actualRelativeSeamChartMatrix G side s (fixedSurfaceChart G s p)
  let beta := G.surfaceOrientation.topForm p b
  let v : Fin 2 → TangentSpace (𝓡 2) p := ![beta • b 0, b 1]
  have hbasis : (![b 0, b 1] : Fin 2 → TangentSpace (𝓡 2) p) = b := by
    funext i
    fin_cases i <;> rfl
  have hbeta : beta ≠ 0 := surfaceCoordinateBasis_topForm_ne_zero G C p hp
  have hv : 0 < G.surfaceOrientation.topForm p v := by
    change 0 < G.surfaceOrientation.topForm p ![beta • b 0, b 1]
    rw [twoForm_smul_first, hbasis]
    exact mul_self_pos.mpr hbeta
  have hn := originalEndNativeNormal_positive G side c t v hv
  have hc : 0 < normalOrientationForm G C p v :=
    (positiveNormalChartCondition_iff G C).mp (actualGaugedNormalChart_positive G s)
      p hp v hv
  have he : A ![D (v 0), D (v 1), N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] =
      orthogonalFrameDet g * normalOrientationForm G C p v := by
    change A ![D (beta • b 0), D (b 1), N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] =
      orthogonalFrameDet g * normalOrientationForm G C p ![beta • b 0, b 1]
    rw [map_smul, alternating_four_smul_first, twoForm_smul_first, hbasis,
      originalEndNativeNormal_orientation_basis G side s c t hs hb]
    ring
  rw [he] at hn
  exact (mul_pos_iff_of_pos_right hc).mp hn

theorem originalEndSeamChartMatrix_positiveOrthogonal (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    PositiveOrthogonal (actualRelativeSeamChartMatrix G side s
      (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))) := by
  apply positiveOrthogonal_of_inner_signed_positive
  · exact actualRelativeSeamChartMatrix_orthogonal G side s _
      (actualRelativeSeamConnectionDomain_originalEnd G side s c t hs hb)
  · exact originalEndSeamChartMatrix_det_positive G side s c t hs hb

/-- The actual original derivative transition, not just its abstract
quotient representative, is positively orthogonal. -/
theorem actualGaugedOriginalEndNormalTransition_positiveOrthogonal (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    PositiveOrthogonal (endNormalTransitionInFrame G (actualRelativeGaugedNormalChart G s)
      (originalEndTube (d := d)) side z) := by
  rw [actualGaugedChart_originalEndNormalTransition_eq G side s z hs hb]
  rw [originalCoordinateEndSurfacePoint_eq] at *
  exact originalEndSeamChartMatrix_positiveOrthogonal G side s (Circle.exp (z 0))
    (originalCoordinateEndTime z) hs hb

/-- The concrete base restriction has the SAME actual inverse function,
so the original derivative transition and its sign are retained. -/
theorem actualPreferredOriginalEndNormalTransition_positiveOrthogonal (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hp : surfaceMap d (surfaceEndPoint (d := d) side z) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    PositiveOrthogonal (endNormalTransitionInFrame G (actualPreferredRestrictedNormalChart G s)
      (originalEndTube (d := d)) side z) := by
  have hpu := actualPreferredRestrictedNormalChart_target_subset G s hp
  have hparts := (actualRelativeGaugedChart_surface_target_iff G s
    (surfaceEndPoint (d := d) side z)).mp hpu
  rw [actualPreferredChart_originalEndNormalTransition_eq]
  exact actualGaugedOriginalEndNormalTransition_positiveOrthogonal G side s z hparts.1 hparts.2

theorem positiveOrthogonal_comp_actual (g h : Model 2 →L[ℝ] Model 2)
    (hg : PositiveOrthogonal g) (hh : PositiveOrthogonal h) :
    PositiveOrthogonal (g.comp h) := by
  refine ⟨?_, ?_⟩
  · intro u v
    change inner ℝ (g (h u)) (g (h v)) = inner ℝ u v
    rw [hg.1, hh.1]
  · change orthogonalFrameDet (g.comp h) = 1
    rw [orthogonalFrameDet_comp]
    have hgdet : orthogonalFrameDet g = 1 := hg.2
    have hhdet : orthogonalFrameDet h = 1 := hh.2
    rw [hgdet, hhdet, one_mul]

/-- The original phase rotation itself has positive determinant1.  Its
first column is the actual phase on Circle and its second is the ORIGINAL
positive quarter-turn, including the unchanged incoming end. -/
theorem preferredRotationCLM_positiveOrthogonal (frame : PreferredFraming.Output K)
    (side : Bool) (z : Model 2) : PositiveOrthogonal (preferredRotationCLM frame side z) := by
  cases side
  · change PositiveOrthogonal (ContinuousLinearMap.id ℝ (Model 2))
    refine ⟨fun _ _ => rfl, ?_⟩
    simp [EuclideanSpace.basisFun_apply]
  · let w := circleCoordinates (frame.phase (Circle.exp (z 0)))
    have hw : (w 0) ^ 2 + (w 1) ^ 2 = 1 := circleCoordinates_sq_sum _
    have h0 : preferredRotationCLM frame true z (EuclideanSpace.basisFun (Fin 2) ℝ 0) = w := by
      simp [preferredRotationCLM, EuclideanSpace.basisFun_apply, w]
    have h1 := preferredRotationCLM_second_column frame true z
    rw [h0] at h1
    refine ⟨?_, ?_⟩
    · intro u v
      change inner ℝ (u 0 • w + u 1 • normalQuarterTurn w)
        (v 0 • w + v 1 • normalQuarterTurn w) = inner ℝ u v
      calc
        _ = ((w 0) ^ 2 + (w 1) ^ 2) * inner ℝ u v := by
          simp only [inner_coordinates, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            normalQuarterTurn, EuclideanSpace.basisFun_apply]
          simp
          <;> ring
        _ = _ := by rw [hw, one_mul]
    · change orthogonalFrameDet (preferredRotationCLM frame true z) = 1
      unfold orthogonalFrameDet
      rw [h0, h1]
      simpa [normalQuarterTurn, EuclideanSpace.basisFun_apply, pow_two] using hw

/-- All three original raw-frame conclusions for the ACTUAL chosen center
chart.  The point is literally surfaceEndPoint; no replacement selector is
used, and no end-target membership is an additional premise. -/
theorem actualPreferredOriginalTube_frame_comparison (G : Geometry d)
    (side : Bool) (z : Model 2) :
    let p := surfaceEndPoint (d := d) side z
    let C := actualPreferredRestrictedNormalChart G p
    originalEndTube (d := d) side z 0 = surfaceMap d p ∧
      originalEndTube (d := d) side z 0 ∈ C.chart.target ∧
      PositiveOrthogonal (endNormalTransitionInFrame G C (originalEndTube (d := d)) side z) := by
  dsimp only
  let p := surfaceEndPoint (d := d) side z
  have hp := actualPreferredRestrictedNormalChart_cover_surface G p
  refine ⟨originalCoordinateEndTube_zero side z, ?_, ?_⟩
  · rw [originalCoordinateEndTube_zero]
    exact hp
  · exact actualPreferredOriginalEndNormalTransition_positiveOrthogonal G side p z hp

/-- The actual generated preferred tube has the same zero point and its
actual derivative transition is the positive composition with the literal
phase rotation.  Original positive z-time is retained in the chain rule. -/
theorem actualPreferredPreferredTube_frame_comparison (G : Geometry d)
    (frame : PreferredFraming.Output K) (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    let p := surfaceEndPoint (d := d) side z
    let C := actualPreferredRestrictedNormalChart G p
    preferredEndTube (d := d) frame side z 0 = surfaceMap d p ∧
      preferredEndTube (d := d) frame side z 0 ∈ C.chart.target ∧
      PositiveOrthogonal (endNormalTransitionInFrame G C (preferredEndTube (d := d) frame) side z) := by
  dsimp only
  let p := surfaceEndPoint (d := d) side z
  let C := actualPreferredRestrictedNormalChart G p
  have hraw := actualPreferredOriginalTube_frame_comparison G side z
  have he : preferredEndTube (d := d) frame side z 0 = originalEndTube (d := d) side z 0 := by
    change originalEndTube (d := d) side z (preferredEndNormalRotation frame side z 0) = _
    rw [← preferredRotationCLM_apply, map_zero]
  refine ⟨he.trans hraw.1, ?_, ?_⟩
  · rw [he]
    exact hraw.2.1
  · rw [preferred_original_frame_factorization G frame C side z hz hraw.2.1]
    exact positiveOrthogonal_comp_actual _ _ hraw.2.2
      (preferredRotationCLM_positiveOrthogonal frame side z)

/-- Concrete G-only contents of the original EndNormalFrameComparisonOutput
for the ACTUAL chart family.  A future Raw construction must select exactly
this family before the original record-level predicate can be concluded. -/
theorem actualPreferredEndNormalFrameComparison (G : Geometry d)
    (frame : PreferredFraming.Output K) :
    ∀ (preferred side : Bool) (z : Model 2), 0 < z 1 →
      let tube := if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d)
      let p := surfaceEndPoint (d := d) side z
      let C := actualPreferredRestrictedNormalChart G p
      tube side z 0 = surfaceMap d p ∧
        tube side z 0 ∈ C.chart.target ∧
        PositiveOrthogonal (endNormalTransitionInFrame G C tube side z) := by
  intro preferred side z hz
  cases preferred
  · exact actualPreferredOriginalTube_frame_comparison G side z
  · exact actualPreferredPreferredTube_frame_comparison G frame side z hz

end KnotHolonomy.ContractRevision20261026.NativeActualPreferredEndNormalFrameComparison
end

end

/- Exact original non-import body 2. -/
section

/-!
The original positive-normal and actual connection conditions for the SAME
concrete final MetricData. The final chart is the already constructed
restriction to the actual ambient cutoff-one core. Its global forward and
inverse functions are unchanged, while its target membership is supplied
by the actual final covering theorem.

The original plus-sign normal-connection law uses the actual whole-model
corrected coefficients at both actual overlap points. The cutoff equals
one there by the already constructed base restrictions. No new connection,
normal quotient, metric, chart selector, sign or end parameter is chosen.

This is an unexecuted candidate over frozen candidate parents. It does not
construct Raw or conclude any record-level output for an unconstructed
Raw. The literal scalar below agrees definitionally with the original raw
end-rate formula once the final MetricData is selected in the actual Raw.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeAdaptedChartOrientationOperations NativeAdaptedChartAxisDerivative
open NativeActualNormalConnectionCocycle NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeEndFlatConnection NativeActualPreferredModelExtension
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredConeOverlap
open NativeActualPreferredOriginalEndConnectionRate
open NativeActualPreferredEndNormalFrameComparison NativeActualFinalConeMetricData

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalNormalChart_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalNormalChart_normalTransition_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalNormalChart_baseTransition_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualInnerConeMetricData_normalConnectionCompatibility,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalEndNormalFrameComparison,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalOriginalEndConnectionRate,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalOriginalEndConnectionRate_eq_preferred,
    `KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention.actualFinalOriginalEndConnectionRate_zero
  ] do
    if env.contains name then
      throwError "Actual final normal-convention declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual final source restriction preserves the proved ORIGINAL
surface-first positive chart condition. -/
theorem actualFinalNormalChart_positive (G : Geometry d) (s : Surface d) :
    PositiveNormalChartCondition G (actualFinalNormalChart G s) := by
  exact restrictNormalChart_positive G (actualPreferredRestrictedNormalChart G s)
    (actualFinalNormalChartSource G s) (actualFinalNormalChartSource_isOpen G s)
    (actualPreferredRestrictedNormalChart_positive G s)

/-- Equality of entire derivative-defined transition functions, not only
their values at one overlap point. Both restrictions retain the same maps. -/
theorem actualFinalNormalChart_normalTransition_eq (G : Geometry d) (s t : Surface d) :
    normalTransition G (actualFinalNormalChart G s) (actualFinalNormalChart G t) =
      normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) := rfl

theorem actualFinalNormalChart_baseTransition_eq (G : Geometry d) (s t : Surface d) :
    baseTransition G (actualFinalNormalChart G s) (actualFinalNormalChart G t) =
      baseTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) := rfl

/-- The ORIGINAL NormalConnectionCompatibility for the SAME final
MetricData. All source and target conditions are the original actual
overlap conditions; no desired compatibility is an input premise. -/
theorem actualInnerConeMetricData_normalConnectionCompatibility (G : Geometry d)
    (nu : ℕ) (hnu : 0 < nu) :
    NormalConnectionCompatibility G (actualInnerConeMetricData G nu hnu) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro s t x hx hxt
  let C := actualFinalNormalChart G s
  let D := actualFinalNormalChart G t
  let g := normalTransition G C D
  let b := baseTransition G C D
  have hxs : axisCoordinates x ∈ (actualPreferredRestrictedNormalChart G s).chart.source :=
    ((actualFinalNormalChart_source G s (axisCoordinates x)).mp hx).1
  have hxt' : (actualPreferredRestrictedNormalChart G s).chart (axisCoordinates x) ∈
      (actualPreferredRestrictedNormalChart G t).chart.target :=
    actualFinalNormalChart_target_subset_preferred G t hxt
  have hxs' : axisCoordinates x ∈ (actualRelativeGaugedNormalChart G s).chart.source :=
    ((actualPreferredRestrictedNormalChart_source G s (axisCoordinates x)).mp hxs).1
  have hxt'' : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates x) ∈
      (actualRelativeGaugedNormalChart G t).chart.target :=
    actualPreferredRestrictedNormalChart_target_subset G t hxt'
  have hyt : axisCoordinates (b x) ∈ D.chart.source :=
    baseTransition_overlap_source G C D x hx hxt
  have hyt' : axisCoordinates (b x) ∈
      (actualPreferredRestrictedNormalChart G t).chart.source :=
    ((actualFinalNormalChart_source G t (axisCoordinates (b x))).mp hyt).1
  have hsValue : actualRelativeConnectionWholeModel G s x =
      actualRelativeEndCorrectedConnection G s x := by
    simpa only [baseCoordinates_axisCoordinates] using
      (actualPreferredRestrictedNormalChart_relativeConnection G s (axisCoordinates x) hxs)
  have htValue : actualRelativeConnectionWholeModel G t (b x) =
      actualRelativeEndCorrectedConnection G t (b x) := by
    simpa only [baseCoordinates_axisCoordinates] using
      (actualPreferredRestrictedNormalChart_relativeConnection G t
        (axisCoordinates (b x)) hyt')
  have h := actualRelativeEndCorrectedConnection_transition G s t x hxs' hxt''
  change PositiveOrthogonal (g x) ∧ ∀ v w : Model 2,
    (fderiv ℝ g x v) w +
      actualRelativeConnectionWholeModel G t (b x) (fderiv ℝ b x v) •
        normalQuarterTurn (g x w) =
      actualRelativeConnectionWholeModel G s x v • g x (normalQuarterTurn w)
  refine ⟨h.1, ?_⟩
  intro v w
  rw [hsValue, htValue]
  simpa only [g, b, C, D, actualFinalNormalChart_normalTransition_eq,
    actualFinalNormalChart_baseTransition_eq] using h.2 v w

/-- The full ORIGINAL end-frame-comparison contents for the actual final
chart family. Actual final target membership follows from whole-surface
coverage, while the raw/preferred transition is literally unchanged. -/
theorem actualFinalEndNormalFrameComparison (G : Geometry d)
    (frame : PreferredFraming.Output K) :
    ∀ (preferred side : Bool) (z : Model 2), 0 < z 1 →
      let tube := if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d)
      let p := surfaceEndPoint (d := d) side z
      let C := actualFinalNormalChart G p
      tube side z 0 = surfaceMap d p ∧
        tube side z 0 ∈ C.chart.target ∧
        PositiveOrthogonal (endNormalTransitionInFrame G C tube side z) := by
  intro preferred side z hz
  dsimp only
  let tube := if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d)
  let p := surfaceEndPoint (d := d) side z
  have h := actualPreferredEndNormalFrameComparison G frame preferred side z hz
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.1]
    exact actualFinalNormalChart_cover_surface G p
  · exact h.2.2

/-- The literal original raw endConnectionRateInFrame expression using
the SAME final MetricData and its actual fixed center chart. This local
name does not supply an unconstructed Raw. -/
def actualFinalOriginalEndConnectionRate (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (side : Bool) (z : Model 2) : ℝ :=
  let D := actualInnerConeMetricData G nu hnu
  let p := surfaceEndPoint (d := d) side z
  let C := D.normalCharts p
  let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
  let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  inner ℝ (g z (e 1))
    ((fderiv ℝ g z (e 0)) (e 0) +
      D.normalConnections p (x z) (fderiv ℝ x z (e 0)) •
        normalQuarterTurn (g z (e 0)))

/-- Whole-function equality comes from identical inverse functions and
identical concrete coefficients, so the original full derivatives agree. -/
theorem actualFinalOriginalEndConnectionRate_eq_preferred (G : Geometry d)
    (nu : ℕ) (hnu : 0 < nu) :
    actualFinalOriginalEndConnectionRate G nu hnu =
      actualPreferredOriginalEndConnectionRate G := rfl

/-- Actual vanishing on exactly the original positive-time contract range.
No frame correction or preferred rate is silently set to zero. -/
theorem actualFinalOriginalEndConnectionRate_zero (G : Geometry d)
    (nu : ℕ) (hnu : 0 < nu) (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    actualFinalOriginalEndConnectionRate G nu hnu side z = 0 := by
  rw [actualFinalOriginalEndConnectionRate_eq_preferred]
  exact actualPreferredOriginalEndConnectionRate_zero G side z hz

end KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConvention
end

end
