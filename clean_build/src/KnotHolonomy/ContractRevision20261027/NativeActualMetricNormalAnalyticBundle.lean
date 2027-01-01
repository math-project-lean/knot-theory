import KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatConnectionBundle
import KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeEndCompatibilityBundle
import KnotHolonomy.ContractRevision20261026.NativeActualEulerBoundarySourceHomologyBundle
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CircleTraceWinding
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact-body qualification bundle of the four SOURCE/audit verified actual constructions.
No new theorem statement, mathematical proof, axiom, or conditional Euler conclusion is added.
Original metric basis, actual normal core and partition curvature, and actual preferred phase trace retain all inputs.
Full03.06, original9, fullEuler and formal adoption remain OPEN. -/

/- BEGIN EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis -/
/-!
Pointwise algebra of the ORIGINAL native Sobolev coefficients. The metric
Gram matrix is proved positive definite from the supplied actual positive
metric tensor and its native tangent trivialization. Its literal CFC square
root is therefore invertible, and the existing inverse-square-root
metricFrame is the image of an actual basis. The fiber Gram matrix uses the
same actual fiber inner product and original coefficient basis; its CFC
square root gives the exact existing metricFiberCoefficient as an invertible
linear coordinate map.

These are actual constructions, with no frame identity, norm equivalence,
weak density, tensor representative, or completed analytic output taken as
an assumption. The original physical norm and original native bases are
preserved. No smooth dependence of a chosen basis on the point is asserted.
All finite dimensions, including empty indices, are retained.

SOURCE UNEXECUTED. This is a separate pointwise predecessor of actual tensor
realization, not a claim of the full weighted admission or 03.06 completion.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Module
open scoped Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualNativeTangentBasis,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualNativeTangentBasis_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalMetricGram_posDef,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalMetricSquareRoot_isUnit,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalMetricFrameBasis,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalMetricFrameBasis_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualNativeFiberBasis,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalFiberGram_posDef,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalFiberSquareRoot_isUnit,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalMetricFiberCoordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis.actualOriginalMetricFiberCoordinates_apply
  ] do
    if env.contains name then
      throwError "Actual original metric coordinate basis already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The computational tangent basis already used by the original definitions. -/
def actualNativeTangentBasis (q : M) :
    Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (tangentCoordinates q).symm.toLinearEquiv

@[simp] theorem actualNativeTangentBasis_apply (q : M) (i : Fin n) :
    actualNativeTangentBasis q i = tangentFrame q i := rfl

/-- Positivity follows from the actual metric and an actual native basis. -/
theorem actualOriginalMetricGram_posDef (g : SmoothMetric (n := n) M) (q : M) :
    (metricGram g q).PosDef := by
  let bt := actualNativeTangentBasis (n := n) q
  let L : LinearMap.BilinForm ℝ (TangentSpace (𝓡 n) q) :=
    (ContinuousLinearMap.coeLM ℝ).comp (g.tensor q).toLinearMap
  have hsym : L.IsSymm := ⟨fun u v => g.symmetric q u v⟩
  have hpos : L.toQuadraticMap.PosDef := by
    intro v hv
    exact g.positive q v hv
  have hmatrix : L.toMatrix bt = metricGram g q := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply bt L i j
  rw [← hmatrix]
  exact (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix bt L hsym).mp hpos

/-- The same literal square root, with no substitute normalizing matrix. -/
theorem actualOriginalMetricSquareRoot_isUnit (g : SmoothMetric (n := n) M) (q : M) :
    IsUnit (CFC.sqrt (metricGram g q)) := by
  exact CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr
    (actualOriginalMetricGram_posDef g q).isStrictlyPositive

/-- The original inverse-square-root vectors form an actual basis. -/
def actualOriginalMetricFrameBasis (g : SmoothMetric (n := n) M) (q : M) :
    Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) := by
  classical
  let bt := actualNativeTangentBasis (n := n) q
  let S := CFC.sqrt (metricGram g q)
  have hs : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    (actualOriginalMetricSquareRoot_isUnit g q)
  exact bt.map (Matrix.toLinearEquiv bt S⁻¹ (Matrix.isUnit_nonsing_inv_det S hs))

@[simp] theorem actualOriginalMetricFrameBasis_apply
    (g : SmoothMetric (n := n) M) (q : M) (i : Fin n) :
    actualOriginalMetricFrameBasis g q i = metricFrame g q i := by
  classical
  simpa only [actualOriginalMetricFrameBasis, Basis.map_apply, Matrix.toLinearEquiv_apply,
    actualNativeTangentBasis_apply, metricFrame] using
    (Matrix.toLin_self (actualNativeTangentBasis (n := n) q)
      (actualNativeTangentBasis (n := n) q) (CFC.sqrt (metricGram g q))⁻¹ i)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Basis (Fin r) ℝ F)

/-- The same actual bundle frame used to define fiberGram. -/
def actualNativeFiberBasis (q : M) : Basis (Fin r) ℝ (V q) :=
  b.map (fiberCoordinates F (V := V) q).symm.toLinearEquiv

/-- The fiber Gram matrix is positive definite without assuming a norm formula. -/
theorem actualOriginalFiberGram_posDef (q : M) :
    (fiberGram F (V := V) b q).PosDef := by
  change (Matrix.gram ℝ (actualNativeFiberBasis F b q)).PosDef
  exact Matrix.posDef_gram_of_linearIndependent
    (actualNativeFiberBasis F b q).linearIndependent

/-- Invertibility of the original physical fiber square-root matrix. -/
theorem actualOriginalFiberSquareRoot_isUnit (q : M) :
    IsUnit (CFC.sqrt (fiberGram F (V := V) b q)) := by
  exact CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr
    (actualOriginalFiberGram_posDef F b q).isStrictlyPositive

/-- The actual original metric-adjusted fiber coefficients as a linear equivalence. -/
def actualOriginalMetricFiberCoordinates (q : M) : (V q) ≃ₗ[ℝ] (Fin r → ℝ) := by
  classical
  let bf := actualNativeFiberBasis (V := V) F b q
  let S := CFC.sqrt (fiberGram F (V := V) b q)
  have hs : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    (actualOriginalFiberSquareRoot_isUnit F b q)
  exact (Matrix.toLinearEquiv bf S hs).trans bf.equivFun

/-- This is the literal original metricFiberCoefficient at every point and vector. -/
theorem actualOriginalMetricFiberCoordinates_apply (q : M) (v : V q) (i : Fin r) :
    actualOriginalMetricFiberCoordinates F b q v i =
      metricFiberCoefficient F (V := V) b q v i := by
  classical
  let bf := actualNativeFiberBasis (V := V) F b q
  let S := CFC.sqrt (fiberGram F (V := V) b q)
  change (bf.equivFun (Matrix.toLin bf bf S v)) i = _
  rw [Basis.equivFun_apply, Matrix.repr_toLin]
  rfl

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis
end

/- END EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualOriginalMetricCoordinateBasis -/

/- BEGIN EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature -/
/-!
Actual curvature on the original transition region of the already constructed
normal connection. The same O(2) seam frame, including its determinant sign,
supplies the hypotheses of the existing left-parallel curvature theorem.

The cutoff correction is computed on its genuine original seam domain. This
supplies the actual integrand needed by the core calculation. It does not
assert a core integral, winding, relative Euler number, or intersection value.
No Raw, GeometryConditions, desired Euler value, or flatness premise is added.

Candidate: native SOURCE, owned-axiom and same-source validation are pending.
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
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualSurfaceCoordinateDerivative NativeActualNormalQuotientBundle
open NativeActualSurfaceOrientationCoefficient
open NativeActualNormalBundleCore NativeNormalCurvatureTensor
open NativeNormalAngularCartan NativeNormalLeftConnectionCurvature
open NativeFixedOriginalNormalConnectionLaw
open NativeActualWholeSeamTubeCoordinates NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalConnectionPullback
open NativeActualRelativeNormalMetric
open NativeActualRelativeNormalEndAgreement NativeActualRelativeEndFlatLocalConnection
open NativeActualRelativeEndFlatConnection
open NativeActualPreferredModelExtension NativeActualPreferredConeOverlap

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature.actualRelativeSeamFlatConnection_curvature_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature.actualRelativeEndConnectionCorrection_curvature,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature.actualRelativeEndCorrectedConnection_seam_curvature,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature.actualRelativeConnectionWholeModel_core_curvature,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature.actualRelativeConnectionWholeModel_seam_curvature
  ] do
    if env.contains name then
      throwError "Actual normal core curvature declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature

variable {K : Representative} {d : ImmersedDisk K}

/-- Actual flatness on the whole original seam domain, including its compact
transition portion. The full smooth frame and parallel equation are supplied
by the existing joint construction, with no orientation-sign simplification. -/
theorem actualRelativeSeamFlatConnection_curvature_zero (G : Geometry d)
    (side : Bool) (s : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s) (v w : Model 2) :
    localNormalCurvature (actualRelativeSeamFlatConnection G side s) y v w = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let a := actualRelativeSeamFlatConnection G side s
  let g := actualRelativeSeamChartMatrix G side s
  let J : Model 2 →L[ℝ] Model 2 :=
    (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hJ (z : Model 2) : J z = normalQuarterTurn z := rfl
  have hnb := (actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy
  have ha : ContDiffAt ℝ ∞ a y :=
    (actualRelativeSeamFlatConnection_contDiffOn G side s).contDiffAt hnb
  have hg : ContDiffAt ℝ ∞ g y :=
    (actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt hnb
  have hparallel : ∀ᶠ x : Model 2 in 𝓝 y, ∀ r z : Model 2,
      (fderiv ℝ g x r) z + a x r • J (g x z) = 0 := by
    filter_upwards [hnb] with x hx
    intro r z
    exact actualRelativeSeamFlatConnection_parallel G side s x hx r z
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : Model 2 => z 0) h
    norm_num [e, EuclideanSpace.basisFun_apply] at h0
  have hnz : J (g y e) ≠ 0 := by
    intro h
    have hn := congrArg norm h
    rw [hJ, normalQuarterTurn_eq_coneQuarterTurn, NormalCone.quarterTurn_norm,
      norm_zero] at hn
    have hge : g y e = 0 := norm_eq_zero.mp hn
    have hinner := actualRelativeSeamChartMatrix_orthogonal G side s y hy e e
    rw [hge, inner_zero_left] at hinner
    exact he (inner_self_eq_zero.mp hinner.symm)
  exact left_parallel_frame_curvature_zero a g J y v w e
    (ha.differentiableAt (by simp)) hg hnz hparallel

private theorem curvature_smul_sub (f : Model 2 → ℝ)
    (a b : Model 2 → Model 2 →L[ℝ] ℝ) (y v w : Model 2)
    (hf : DifferentiableAt ℝ f y) (ha : DifferentiableAt ℝ a y)
    (hb : DifferentiableAt ℝ b y) :
    localNormalCurvature (fun x => f x • (a x - b x)) y v w =
      f y * (localNormalCurvature a y v w - localNormalCurvature b y v w) +
        fderiv ℝ f y v * (a y w - b y w) -
        fderiv ℝ f y w * (a y v - b y v) := by
  have hd (r z : Model 2) :
      fderiv ℝ (fun x => f x • (a x - b x)) y r z =
        f y * (fderiv ℝ a y r z - fderiv ℝ b y r z) +
          fderiv ℝ f y r * (a y z - b y z) := by
    rw [fderiv_fun_smul hf (ha.fun_sub hb), fderiv_fun_sub ha hb]
    simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  unfold localNormalCurvature
  rw [hd v w, hd w v]
  ring

/-- The SAME actual cutoff correction has its exact transition-band
curvature: the inherited curvature subtraction and both cutoff derivative
terms remain. The actual flat coefficient supplies its zero curvature. -/
theorem actualRelativeEndConnectionCorrection_curvature (G : Geometry d)
    (side : Bool) (s : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s) (v w : Model 2) :
    localNormalCurvature (actualRelativeEndConnectionCorrection G side s) y v w =
      -(actualRelativeEndCutoffInChart G side s y) *
        localNormalCurvature (preferredNormalConnectionPullback G s) y v w +
      fderiv ℝ (actualRelativeEndCutoffInChart G side s) y v *
        (actualRelativeSeamFlatConnection G side s y w -
          preferredNormalConnectionPullback G s y w) -
      fderiv ℝ (actualRelativeEndCutoffInChart G side s) y w *
        (actualRelativeSeamFlatConnection G side s y v -
          preferredNormalConnectionPullback G s y v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hf := (actualRelativeEndCutoffInChart_contDiffAt G side s y hy.1).differentiableAt
    (by simp)
  have ha := ((actualRelativeSeamFlatConnection_contDiffOn G side s).contDiffAt
    ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)).differentiableAt
      (by simp)
  have hb := (preferredNormalConnectionPullback_contDiffAt G s y hy.1).differentiableAt
    (by simp)
  change localNormalCurvature
    (fun x => actualRelativeEndCutoffInChart G side s x •
      (actualRelativeSeamFlatConnection G side s x -
        preferredNormalConnectionPullback G s x)) y v w = _
  rw [curvature_smul_sub _ _ _ y v w hf ha hb,
    actualRelativeSeamFlatConnection_curvature_zero G side s y hy v w]
  ring

private theorem curvature_add (a b : Model 2 → Model 2 →L[ℝ] ℝ)
    (y v w : Model 2) (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    localNormalCurvature (fun x => a x + b x) y v w =
      localNormalCurvature a y v w + localNormalCurvature b y v w := by
  unfold localNormalCurvature
  rw [fderiv_fun_add ha hb]
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- The full constructed connection on the actual whole seam. The opposite
seam correction has a zero germ by the actual disjoint domains and support
inclusion. Thus neither an off-domain coefficient nor an unproved flatness
premise is used in differentiating the original cutoff interpolation. -/
theorem actualRelativeEndCorrectedConnection_seam_curvature (G : Geometry d)
    (side : Bool) (s : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s) (v w : Model 2) :
    localNormalCurvature (actualRelativeEndCorrectedConnection G s) y v w =
      (1 - actualRelativeEndCutoffInChart G side s y) *
        localNormalCurvature (preferredNormalConnectionPullback G s) y v w +
      fderiv ℝ (actualRelativeEndCutoffInChart G side s) y v *
        (actualRelativeSeamFlatConnection G side s y w -
          preferredNormalConnectionPullback G s y w) -
      fderiv ℝ (actualRelativeEndCutoffInChart G side s) y w *
        (actualRelativeSeamFlatConnection G side s y v -
          preferredNormalConnectionPullback G s y v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hother : actualRelativeEndConnectionCorrection G (!side) s =ᶠ[𝓝 y]
      (fun _ : Model 2 => (0 : Model 2 →L[ℝ] ℝ)) := by
    filter_upwards [(actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy]
      with x hx
    have hn : (fixedSurfaceChart G s).symm x ∉
        wholeSeamSurfaceNormalDomain G (!side) := by
      cases side with
      | false => exact fun h =>
          Set.disjoint_left.mp (wholeSeamSurfaceNormalDomain_disjoint G) h hx.2
      | true => exact fun h =>
          Set.disjoint_left.mp (wholeSeamSurfaceNormalDomain_disjoint G) hx.2 h
    have hs : (fixedSurfaceChart G s).symm x ∉
        tsupport (actualRelativeNormalCutoff G (!side) : Surface d → ℝ) :=
      fun h => hn ((actualRelativeNormalCutoff_properties G (!side)).2.2 h)
    change actualRelativeNormalCutoff G (!side) ((fixedSurfaceChart G s).symm x) • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  have he : actualRelativeEndCorrectedConnection G s =ᶠ[𝓝 y]
      (fun x => preferredNormalConnectionPullback G s x +
        actualRelativeEndConnectionCorrection G side s x) := by
    filter_upwards [hother] with x hx
    cases side with
    | false =>
      change actualRelativeEndConnectionCorrection G true s x = 0 at hx
      simp only [actualRelativeEndCorrectedConnection, hx, add_zero]
    | true =>
      change actualRelativeEndConnectionCorrection G false s x = 0 at hx
      simp only [actualRelativeEndCorrectedConnection, hx, add_zero]
  have ha := (preferredNormalConnectionPullback_contDiffAt G s y hy.1).differentiableAt
    (by simp)
  have hb := ((actualRelativeEndConnectionCorrection_contDiffOn G side s).contDiffAt
    ((preferredNormalBaseDomain_isOpen G s).mem_nhds hy.1)).differentiableAt (by simp)
  have hc : localNormalCurvature (actualRelativeEndCorrectedConnection G s) y v w =
      localNormalCurvature (fun x => preferredNormalConnectionPullback G s x +
        actualRelativeEndConnectionCorrection G side s x) y v w := by
    simp only [localNormalCurvature, he.fderiv_eq]
  rw [hc, curvature_add _ _ y v w ha hb,
    actualRelativeEndConnectionCorrection_curvature G side s y hy v w]
  ring

/-- On the actual base core the whole-model extension has exactly the SAME
curvature as the corrected coefficient; both derivative slots are retained.
The membership is the existing chart-core membership used by the actual Raw. -/
theorem actualRelativeConnectionWholeModel_core_curvature (G : Geometry d)
    (s : Surface d) (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s)
    (v w : Model 2) :
    localNormalCurvature (actualRelativeConnectionWholeModel G s) y v w =
      localNormalCurvature (actualRelativeEndCorrectedConnection G s) y v w := by
  unfold localNormalCurvature
  rw [actualRelativeConnectionWholeModel_fderiv G s y hy]

/-- Actual whole-model curvature in its certified original seam/core
overlap. This is the literal coefficient used by the constructed normal Raw,
with its two cutoff-derivative terms and original orientation convention. -/
theorem actualRelativeConnectionWholeModel_seam_curvature (G : Geometry d)
    (side : Bool) (s : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s)
    (hcore : y ∈ actualPreferredBaseCore G s) (v w : Model 2) :
    localNormalCurvature (actualRelativeConnectionWholeModel G s) y v w =
      (1 - actualRelativeEndCutoffInChart G side s y) *
        localNormalCurvature (preferredNormalConnectionPullback G s) y v w +
      fderiv ℝ (actualRelativeEndCutoffInChart G side s) y v *
        (actualRelativeSeamFlatConnection G side s y w -
          preferredNormalConnectionPullback G s y w) -
      fderiv ℝ (actualRelativeEndCutoffInChart G side s) y w *
        (actualRelativeSeamFlatConnection G side s y v -
          preferredNormalConnectionPullback G s y v) := by
  rw [actualRelativeConnectionWholeModel_core_curvature G s y hcore]
  exact actualRelativeEndCorrectedConnection_seam_curvature G side s y hy v w

end KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature
end

/- END EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualNormalCoreCurvature -/

/- BEGIN EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral -/
/-!
The analytic integral of the SAME generated preferred phase is its actual
exponential-cover winding. The winding is the pre-existing integer obtained
from the endpoint of the canonical continuous lift, not an assigned number.

The continuous lift is differentiated through the unit-circle immersion.
Its differential has the actual left inverse given by the quarter-turn
inner product. Thus frame.smooth supplies all analytic hypotheses; no smooth
lift, angle endpoint, winding value, or integral formula is an input.

The original outgoing/incoming signs and every positive original end time
are retained. This computes the original framing correction only. It does
not identify the proper-source core integral with a normal Euler number,
evaluate the generated winding from its spanning chain, or establish the
universal ambient fundamental-cycle/intersection comparison.

Candidate: native SOURCE, owned-axiom and same-source validation are pending.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace unitInterval
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubeOrientation
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw
open KnotHolonomy.ContractRevision20261025.NativePreferredEndRate
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseCoordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseCoordinates_contDiff,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredNormalRotationRate_eq_phaseDerivative,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseAngle,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseAngle_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseAngle_exp,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseAngle_endpoint_difference,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredPhaseAngle_hasDerivAt,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.preferredNormalRotationRate_integral_eq_winding,
    `KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral.normalFramingCorrectionTrace_eq_winding
  ] do
    if env.contains name then
      throwError "Actual preferred phase integral declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The original generated phase, in its original ordered real normal plane. -/
def preferredPhaseCoordinates (frame : PreferredFraming.Output K) (theta : ℝ) : Model 2 :=
  circleCoordinates (frame.phase (Circle.exp theta))

theorem preferredPhaseCoordinates_contDiff (frame : PreferredFraming.Output K) :
    ContDiff ℝ ∞ (preferredPhaseCoordinates frame) :=
  (circleCoordinates_contMDiff.comp (frame.smooth.comp contMDiff_circleExp)).contDiff

/-- The original two-variable rate is the derivative of the literal same
one-variable generated phase, with no change of normal frame or angle sign. -/
theorem preferredNormalRotationRate_eq_phaseDerivative (frame : PreferredFraming.Output K)
    (z : Model 2) :
    preferredNormalRotationRate frame true z =
      inner ℝ (normalQuarterTurn (preferredPhaseCoordinates frame (z 0)))
        (deriv (preferredPhaseCoordinates frame) (z 0)) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let P : Model 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hw : (fun y : Model 2 => preferredEndNormalRotation frame true y (e 0)) =
      (fun y => preferredPhaseCoordinates frame (y 0)) := by
    funext y
    simp [preferredEndNormalRotation, preferredPhaseCoordinates, e,
      EuclideanSpace.basisFun_apply]
  have h := ((preferredPhaseCoordinates_contDiff frame).differentiable (by simp)
    (z 0)).hasFDerivAt.comp z P.hasFDerivAt
  have hd := congrArg (fun D : Model 2 →L[ℝ] Model 2 => D (e 0)) h.fderiv
  have hvalue : fderiv ℝ (fun y : Model 2 => preferredPhaseCoordinates frame (y 0))
      z (e 0) = deriv (preferredPhaseCoordinates frame) (z 0) := by
    simpa [P, e, Function.comp_def, ContinuousLinearMap.comp_apply,
      EuclideanSpace.basisFun_apply, fderiv_apply_one_eq_deriv] using hd
  change inner ℝ (normalQuarterTurn (preferredEndNormalRotation frame true z (e 0)))
    (fderiv ℝ (fun y : Model 2 => preferredEndNormalRotation frame true y (e 0))
      z (e 0)) = _
  have hwz := congrFun hw z
  rw [hw, hwz, hvalue]

/-- The existing covering lift, on the original interval [0,2*pi], translated
by the actual initial phase. The clamp is only a continuous extension outside
that integration interval and is never differentiated at its endpoints. -/
def preferredPhaseAngle (frame : PreferredFraming.Output K) (theta : ℝ) : ℝ :=
  circleTraceAngle frame.phase (projIcc 0 1 zero_le_one (theta / (2 * Real.pi))) +
    Complex.arg (frame.phase 1 : ℂ)

theorem preferredPhaseAngle_continuous (frame : PreferredFraming.Output K) :
    Continuous (preferredPhaseAngle frame) :=
  ((circleTraceAngle frame.phase).continuous.comp
    (continuous_projIcc.comp (continuous_id.div_const _))).add continuous_const

/-- The lift recovers the SAME phase on the full closed original integration
interval; neither a homotopic replacement nor a prescribed winding is used. -/
theorem preferredPhaseAngle_exp (frame : PreferredFraming.Output K) (theta : ℝ)
    (htheta : theta ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    Circle.exp (preferredPhaseAngle frame theta) = frame.phase (Circle.exp theta) := by
  have hscaled : theta / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg htheta.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).mpr htheta.2⟩
  have hp : positiveLoop (projIcc 0 1 zero_le_one (theta / (2 * Real.pi))) =
      Circle.exp theta := by
    change Circle.exp (2 * Real.pi *
      (projIcc 0 1 zero_le_one (theta / (2 * Real.pi)) : ℝ)) = _
    rw [projIcc_of_mem zero_le_one hscaled]
    congr 1
    field_simp
  rw [preferredPhaseAngle, Circle.exp_add, circleTraceAngle_exp, Circle.exp_arg]
  change (frame.phase (positiveLoop
    (projIcc 0 1 zero_le_one (theta / (2 * Real.pi)))) * (frame.phase 1)⁻¹) *
      frame.phase 1 = _
  rw [hp, inv_mul_cancel_right]

/-- The endpoint difference is the actual previously constructed covering
winding. Its value is computed from the lift, not supplied as a hypothesis. -/
theorem preferredPhaseAngle_endpoint_difference (frame : PreferredFraming.Output K) :
    preferredPhaseAngle frame (2 * Real.pi) - preferredPhaseAngle frame 0 =
      (circleTraceWinding frame.phase : ℝ) * (2 * Real.pi) := by
  simp only [preferredPhaseAngle, div_self Real.two_pi_pos.ne', zero_div,
    projIcc_left, projIcc_right]
  change (circleTraceAngle frame.phase 1 + Complex.arg (frame.phase 1 : ℂ)) -
    (circleTraceAngle frame.phase 0 + Complex.arg (frame.phase 1 : ℂ)) = _
  rw [circleTraceAngle_zero, circleTraceWinding_period]
  ring

private theorem circleCoordinates_exp_hasDerivAt (theta : ℝ) :
    HasDerivAt (fun t : ℝ => circleCoordinates (Circle.exp t))
      (normalQuarterTurn (circleCoordinates (Circle.exp theta))) theta := by
  have h := (circleCoordinates_angular_hasDerivAt (Circle.exp theta)).scomp_of_eq theta
    ((hasDerivAt_id theta).sub_const theta) (by simp)
  have he : circleAngularCoordinates (Circle.exp theta) =
      normalQuarterTurn (circleCoordinates (Circle.exp theta)) := by
    ext i
    fin_cases i <;> simp [circleAngularCoordinates_eq, normalQuarterTurn,
      EuclideanSpace.basisFun_apply]
  convert! h using 1
  · funext t
    dsimp only [Function.comp_def, id_eq,
      KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve]
    congr 1
    rw [← Circle.exp_add]
    congr 1
    ring
  · simpa only [one_smul] using he.symm

/-- Actual differentiability of the continuous covering lift follows from
the smooth same phase and the explicit left inverse of the circle immersion.
Only the interior is differentiated, exactly as required by the fundamental
theorem of calculus on the unchanged closed interval. -/
theorem preferredPhaseAngle_hasDerivAt (frame : PreferredFraming.Output K)
    (theta : ℝ) (htheta : theta ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt (preferredPhaseAngle frame)
      (inner ℝ (normalQuarterTurn (preferredPhaseCoordinates frame theta))
        (deriv (preferredPhaseCoordinates frame) theta)) theta := by
  let V := preferredPhaseCoordinates frame
  let A := preferredPhaseAngle frame
  let E : ℝ → Model 2 := fun t => circleCoordinates (Circle.exp t)
  let v := normalQuarterTurn (V theta)
  let L : Model 2 →L[ℝ] ℝ := innerSL ℝ v
  have hE : E (A theta) = V theta := congrArg circleCoordinates
    (preferredPhaseAngle_exp frame theta ⟨htheta.1.le, htheta.2.le⟩)
  have hf : HasFDerivAt E ((1 : ℝ →L[ℝ] ℝ).smulRight v) (A theta) := by
    have h := (circleCoordinates_exp_hasDerivAt (A theta)).hasFDerivAt
    change HasFDerivAt E
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalQuarterTurn (E (A theta)))) (A theta) at h
    simpa only [hE] using h
  have hv : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖normalQuarterTurn (V theta)‖ ^ 2 = 1
    rw [normalQuarterTurn_eq_coneQuarterTurn, NormalCone.quarterTurn_norm]
    simp only [V, preferredPhaseCoordinates, circleCoordinates_norm, one_pow]
  have hleft : Function.LeftInverse L ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    intro a
    change inner ℝ v (a • v) = a
    rw [inner_smul_right, hv, mul_one]
  have heq : E ∘ A =ᶠ[𝓝 theta] V := by
    filter_upwards [isOpen_Ioo.mem_nhds htheta] with t ht
    exact congrArg circleCoordinates (preferredPhaseAngle_exp frame t ⟨ht.1.le, ht.2.le⟩)
  have hA := HasFDerivAt.of_comp_of_leftInverse (f'symm := L)
    (preferredPhaseAngle_continuous frame).continuousAt hf
    (((preferredPhaseCoordinates_contDiff frame).differentiable (by simp) theta).hasFDerivAt)
    heq hleft
  simpa only [ContinuousLinearMap.comp_apply, L, innerSL_apply_apply,
    fderiv_apply_one_eq_deriv] using hA.hasDerivAt

private theorem phaseRate_continuous (frame : PreferredFraming.Output K) :
    Continuous (fun theta : ℝ =>
      inner ℝ (normalQuarterTurn (preferredPhaseCoordinates frame theta))
        (deriv (preferredPhaseCoordinates frame) theta)) := by
  have hJ : ContDiff ℝ ∞ normalQuarterTurn := originalNormalQuarterTurnCLM.contDiff
  have hV := preferredPhaseCoordinates_contDiff frame
  have hD : ContDiff ℝ ∞ (deriv (preferredPhaseCoordinates frame)) := hV.deriv'
  exact ((hJ.comp hV).inner ℝ hD).continuous

/-- The same original phase rate integrates to its actual covering winding.
This holds for every original time coordinate, without a time-tail change. -/
theorem preferredNormalRotationRate_integral_eq_winding (frame : PreferredFraming.Output K)
    (r : ℝ) :
    (∫ theta in Icc (0 : ℝ) (2 * Real.pi), preferredNormalRotationRate frame true
      (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        r • EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      (circleTraceWinding frame.phase : ℝ) * (2 * Real.pi) := by
  have heq : (fun theta : ℝ => preferredNormalRotationRate frame true
      (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        r • EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      (fun theta : ℝ =>
        inner ℝ (normalQuarterTurn (preferredPhaseCoordinates frame theta))
          (deriv (preferredPhaseCoordinates frame) theta)) := by
    funext theta
    rw [preferredNormalRotationRate_eq_phaseDerivative]
    simp [EuclideanSpace.basisFun_apply]
  rw [heq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.two_pi_pos.le
    (preferredPhaseAngle_continuous frame).continuousOn
    (fun theta htheta => preferredPhaseAngle_hasDerivAt frame theta htheta)
    ((phaseRate_continuous frame).intervalIntegrable _ _)
  exact h.trans (preferredPhaseAngle_endpoint_difference frame)

/-- The literal original preferred framing correction, with its existing
outward-normal-first signs, is the actual generated phase winding at every
positive original time. No normal Euler/intersection value is assumed. -/
theorem normalFramingCorrectionTrace_eq_winding (S : ASDSetup.Raw.{u} d nu omega)
    (frame : PreferredFraming.Output K) (r : ℝ) (hr : 0 < r) :
    normalFramingCorrectionTrace S frame r =
      (circleTraceWinding frame.phase : ℝ) * (2 * Real.pi) := by
  rw [original_normalFramingCorrectionTrace_exact_outer S frame r hr,
    preferredNormalRotationRate_integral_eq_winding frame r]

end KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral
end

/- END EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualPreferredPhaseIntegral -/

/- BEGIN EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature -/
/-!
Actual normal-curvature data for the original core calculation.

The one-form used by the construction is the original partition-weighted
sum of rates of the actual normalized normal-chart transitions. The actual
positive transition, its actual differential law, and its smooth overlap
supply closedness of every rate. Local finiteness supplies a fixed finite
sum on a genuine neighborhood, so the resulting curvature is the literal
sum of d(partition weight) wedge (actual transition rate).

Every transition and partition in these statements is already constructed
from the same original Geometry. No closedness, finite-support witness,
target-overlap witness, curvature formula, Stokes certificate, or Euler
value is supplied by the caller. The actual preferred-base pullback is
then evaluated with its original two derivative columns.

This is an actual core integrand computation. The integral-to-relative-Euler
and universal ambient-intersection comparison remain separate obligations.
Candidate: native SOURCE, owned-axiom and same-source validation are pending.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold InnerProductSpace BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalizedNormalCharts NativeActualPositiveNormalTransition
open NativePositiveNormalTransition NativeNormalCurvatureTensor
open NativeActualNormalConnectionCocycle NativeActualLocalNormalConnection
open NativeNormalLeftConnectionCurvature NativeFixedOriginalNormalConnectionLaw
open NativePreferredEndRate
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalConnectionCurvature

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature.givenNormalized_transitionRate_curvature_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature.actualCoreTransitionIndices,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature.actualCoreTransitionIndices_mem_target,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature.localNormalConnection_finite_germ,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature.localNormalConnection_partition_curvature,
    `KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature.preferredNormalConnectionPullback_partition_curvature
  ] do
    if env.contains name then
      throwError "Actual normal core partition declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature

variable {K : Representative} {d : ImmersedDisk K}

/-- Closedness of the rate of every actual normalized chart transition on
its full genuine overlap. The actual positive derivative equation supplies
the existing closed-rate theorem, including its nonzero frame column. -/
theorem givenNormalized_transitionRate_curvature_zero (G : Geometry d)
    (s t : Surface d) (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (hxy : (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target) (v w : Model 2) :
    localNormalCurvature
      (actualTransitionRate G (givenNormalizedNormalCharts G s)
        (givenNormalizedNormalCharts G t)) x v w = 0 := by
  let g := normalTransition G (givenNormalizedNormalCharts G s)
    (givenNormalizedNormalCharts G t)
  let a := actualTransitionRate G (givenNormalizedNormalCharts G s)
    (givenNormalizedNormalCharts G t)
  let J := originalNormalQuarterTurnCLM
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have ha := (actualTransitionRate_contDiffAt G (givenNormalizedNormalCharts G s)
    (givenNormalizedNormalCharts G t) x hx hxy).differentiableAt (by simp)
  have hg : ContDiffAt ℝ ∞ g x := normalTransition_smoothAt G _ _ x hx hxy
  have hp : ∀ᶠ y : Model 2 in 𝓝 x, ∀ r z : Model 2,
      fderiv ℝ g y r z = a y r • J (g y z) := by
    filter_upwards [transition_overlap_eventually G (givenNormalizedNormalCharts G s)
      (givenNormalizedNormalCharts G t) x hx hxy] with y hy
    intro r z
    change fderiv ℝ g y r z = a y r • normalQuarterTurn (g y z)
    rw [givenNormalized_rate_derivative G s t y hy.1 hy.2 r z,
      givenNormalizedNormalCharts_transition_commutes_quarterTurn G s t y hy.1 hy.2 z]
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : Model 2 => z 0) h
    norm_num [e, EuclideanSpace.basisFun_apply] at h0
  have hn : J (g x e) ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    change ‖normalQuarterTurn (g x e)‖ = ‖(0 : Model 2)‖ at hnorm
    rw [normalQuarterTurn_eq_coneQuarterTurn, NormalCone.quarterTurn_norm,
      norm_zero] at hnorm
    have hge : g x e = 0 := norm_eq_zero.mp hnorm
    have hi := (givenNormalizedNormalCharts_transition_positiveOrthogonal
      G s t x hx hxy).1 e e
    change inner ℝ (g x e) (g x e) = inner ℝ e e at hi
    rw [hge, inner_zero_left] at hi
    exact he (inner_self_eq_zero.mp hi.symm)
  exact left_transition_rate_closed a g J x v w e ha hg hn hp

/-- The original partition's actual finite closed-support indices at the
same axis point. This is the existing fintsupport, not an additional choice. -/
def actualCoreTransitionIndices (G : Geometry d) (s : Surface d) (x : Model 2) :
    Finset (Surface d) := by
  letI := G.ambientCharts
  exact (actualNormalPartition G).fintsupport
    (axisPoint G (givenNormalizedNormalCharts G s) x)

/-- Every index used in the actual finite derivative sum has the genuine
target overlap, supplied by the constructed partition subordination. -/
theorem actualCoreTransitionIndices_mem_target (G : Geometry d) (s : Surface d)
    (x : Model 2) (t : Surface d) (ht : t ∈ actualCoreTransitionIndices G s x) :
    (givenNormalizedNormalCharts G s).chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target := by
  letI := G.ambientCharts
  let p := axisPoint G (givenNormalizedNormalCharts G s) x
  change t ∈ (actualNormalPartition G).fintsupport p at ht
  exact actualNormalPartition_subordinate G t
    (((actualNormalPartition G).mem_fintsupport_iff p t).mp ht)

/-- The same actual connection is a fixed finite sum on a genuine
neighborhood. The summation index is frozen at x only after pulling back the
partition's proved local-finiteness neighborhood through the actual chart. -/
theorem localNormalConnection_finite_germ (G : Geometry d) (s : Surface d)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source) :
    localNormalConnection G s =ᶠ[𝓝 x]
      (fun y => ∑ t ∈ actualCoreTransitionIndices G s x,
        partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t y •
          actualTransitionRate G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t) y) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := givenNormalizedNormalCharts G s
  let rho := actualNormalPartition G
  let p := axisPoint G C x
  let I := rho.fintsupport p
  have hpoint := axisPoint_contMDiffAt G C x hx
  have hfin : ∀ᶠ y in 𝓝 x, rho.finsupport (axisPoint G C y) ⊆ I :=
    hpoint.continuousAt.tendsto.eventually (rho.eventually_finsupport_subset p)
  filter_upwards [hfin] with y hy
  change (∑ t ∈ rho.finsupport (axisPoint G C y), partitionWeightAtAxis G C t y •
    actualTransitionRate G C (givenNormalizedNormalCharts G t) y) = _
  apply Finset.sum_subset hy
  intro t ht hnot
  have hzero : rho t (axisPoint G C y) = 0 := by
    by_contra h
    exact hnot ((rho.mem_finsupport (axisPoint G C y)).mpr h)
  change rho t (axisPoint G C y) • actualTransitionRate G C
    (givenNormalizedNormalCharts G t) y = 0
  rw [hzero, zero_smul]

private theorem curvature_smul (f : Model 2 → ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (x v w : Model 2)
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    localNormalCurvature (fun y => f y • a y) x v w =
      f x * localNormalCurvature a x v w +
        fderiv ℝ f x v * a x w - fderiv ℝ f x w * a x v := by
  unfold localNormalCurvature
  rw [fderiv_fun_smul hf ha]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private theorem curvature_sum {ι : Type*} (I : Finset ι)
    (a : ι → Model 2 → Model 2 →L[ℝ] ℝ) (x v w : Model 2)
    (ha : ∀ i ∈ I, DifferentiableAt ℝ (a i) x) :
    localNormalCurvature (fun y => ∑ i ∈ I, a i y) x v w =
      ∑ i ∈ I, localNormalCurvature (a i) x v w := by
  unfold localNormalCurvature
  rw [fderiv_fun_sum ha]
  simp only [sum_apply, Finset.sum_sub_distrib]

/-- The actual core coefficient has its exact partition curvature. All
rate-curvature terms vanish by the original normalized chart equations;
both derivatives of each actual weight remain, with their original signs. -/
theorem localNormalConnection_partition_curvature (G : Geometry d) (s : Surface d)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (givenNormalizedNormalCharts G s).chart.source)
    (v w : Model 2) :
    localNormalCurvature (localNormalConnection G s) x v w =
      ∑ t ∈ actualCoreTransitionIndices G s x,
        (fderiv ℝ (partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t) x v *
          actualTransitionRate G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t) x w -
        fderiv ℝ (partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t) x w *
          actualTransitionRate G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t) x v) := by
  let C := givenNormalizedNormalCharts G s
  let I := actualCoreTransitionIndices G s x
  let weight (t : Surface d) := partitionWeightAtAxis G C t
  let rate (t : Surface d) := actualTransitionRate G C (givenNormalizedNormalCharts G t)
  have htarget (t : Surface d) (ht : t ∈ I) : C.chart (axisCoordinates x) ∈
      (givenNormalizedNormalCharts G t).chart.target :=
    actualCoreTransitionIndices_mem_target G s x t ht
  have hw (t : Surface d) : DifferentiableAt ℝ (weight t) x :=
    (partitionWeightAtAxis_contDiffAt G C t x hx).differentiableAt (by simp)
  have hr (t : Surface d) (ht : t ∈ I) : DifferentiableAt ℝ (rate t) x :=
    (actualTransitionRate_contDiffAt G C (givenNormalizedNormalCharts G t)
      x hx (htarget t ht)).differentiableAt (by simp)
  have heq := localNormalConnection_finite_germ G s x hx
  change localNormalConnection G s =ᶠ[𝓝 x]
    (fun y => ∑ t ∈ I, weight t y • rate t y) at heq
  have hc : localNormalCurvature (localNormalConnection G s) x v w =
      localNormalCurvature (fun y => ∑ t ∈ I, weight t y • rate t y) x v w := by
    simp only [localNormalCurvature, heq.fderiv_eq]
  rw [hc, curvature_sum I (fun t y => weight t y • rate t y) x v w
    (fun t ht => (hw t).fun_smul (hr t ht))]
  apply Finset.sum_congr rfl
  intro t ht
  rw [curvature_smul (weight t) (rate t) x v w (hw t) (hr t ht)]
  have hz : localNormalCurvature (rate t) x v w = 0 :=
    givenNormalized_transitionRate_curvature_zero G s t x hx (htarget t ht) v w
  rw [hz, mul_zero, zero_add]

/-- The same actual core calculation in the preferred base coordinates.
The actual base map and both of its full derivative columns are retained;
its established curvature pullback supplies the second-derivative cancellation. -/
theorem preferredNormalConnectionPullback_partition_curvature (G : Geometry d)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s)
    (v w : Model 2) :
    let x := preferredNormalBaseMap G s y
    let V := fderiv ℝ (preferredNormalBaseMap G s) y v
    let W := fderiv ℝ (preferredNormalBaseMap G s) y w
    localNormalCurvature (preferredNormalConnectionPullback G s) y v w =
      ∑ t ∈ actualCoreTransitionIndices G s x,
        (fderiv ℝ (partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t) x V *
          actualTransitionRate G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t) x W -
        fderiv ℝ (partitionWeightAtAxis G (givenNormalizedNormalCharts G s) t) x W *
          actualTransitionRate G (givenNormalizedNormalCharts G s)
            (givenNormalizedNormalCharts G t) x V) := by
  dsimp only
  rw [preferredNormalConnectionPullback_curvature G s y hy v w]
  exact localNormalConnection_partition_curvature G s (preferredNormalBaseMap G s y)
    (preferredNormalBaseMap_mem_axisDomain G s y hy)
    (fderiv ℝ (preferredNormalBaseMap G s) y v)
    (fderiv ℝ (preferredNormalBaseMap G s) y w)

end KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature
end

/- END EXACT SOURCE BODY KnotHolonomy.ContractRevision20261027.NativeActualNormalCorePartitionCurvature -/
