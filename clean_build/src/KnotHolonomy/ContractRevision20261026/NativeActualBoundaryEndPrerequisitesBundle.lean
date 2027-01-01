import KnotHolonomy.ContractRevision20261026.NativeActualReferencePrerequisitesBundle
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual
import KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConventionBundle
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeConnection
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference
import KnotHolonomy.ContractRevision20261027.NativeActualParallelReductionBundle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Exact first12/136 original prerequisites; no actual Abar body is owned here.

Every mathematical body below was individually whole SOURCE-passed. The old
210-owner actually timed out at120.215s; it provides NO whole or prefix credit.
The former164-owner actually SOURCE-passed at105.711s and is preserved as such.
The stricter136 ->28 ->46 division reduces measured runtime exposure while
leaving the native120s limit and all flags unchanged. No unexecuted strict
phase is called a failure. Every new owner needs its OWN whole SOURCE,
all-owned recursive axiom audit and same-source strict check.

Only imports and outer isolated section names change. Original bodies,
declaration guards, options, hB radius, signs, full B, both ends, allt>1,
all tangent vectors and every original smooth complement section remain.
Previously qualified owners stay external. Each later owner imports only
its immediate exact predecessor, which exports the earlier prerequisites.
SOURCE requires actual PASS receipts for the entire unqualified closure;
strict validation requires the predecessor's actual qualified receipt.
External restore and formal adoption remain separate gates.

No full OffAxis atlas, joint Raw/weighted analysis, cap/Euler/signature/final
intersection, full03.06 or full6-10 completion is asserted by this assembly.
-/


section NormalEndThreeOwnerExactBody01

/-!
The ORIGINAL BoundaryNormalForm, in its actual regular-cover Cartesian frame,
is converted back to the SAME physical boundary connection. The true longitude
speed, original witness radius, killing-gauge sign, and cover differential are
retained. Neither a physical collar formula nor an inverse tangent map is an
input: both are proved from the original hB and actual frame/coframe suppliers.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis.FixedCone SingularAnalysis.NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryRelativeReduction


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalFormConverse

/-- The actual Cartesian source frame spans every actual tangent, with the
true-speed longitude covector and both literal normal components. -/
theorem actualCartesianSource_expansion (K : Representative)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    nativeTubeSourceCoframe K 1 x 0 v • nativeTubeCartesianFrame K x 0 +
      (nativeTubeSourceDerivativeEquiv K x v).2 0 • nativeTubeCartesianFrame K x 1 +
      (nativeTubeSourceDerivativeEquiv K x v).2 1 • nativeTubeCartesianFrame K x 2 = v := by
  apply (nativeTubeSourceDerivativeEquiv K x).injective
  simp only [map_add, map_smul]
  change
    (tubeLongitudinalSpeed K x.1.1 *
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) •
        (nativeTubeSourceDerivativeEquiv K x
          ((nativeTubeSourceDerivativeEquiv K x).symm (tubeConeSourceFrame K 1 x.1 0))) +
      (nativeTubeSourceDerivativeEquiv K x v).2 0 •
        (nativeTubeSourceDerivativeEquiv K x
          ((nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 0 1))) +
      (nativeTubeSourceDerivativeEquiv K x v).2 1 •
        (nativeTubeSourceDerivativeEquiv K x
          ((nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 1 1))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change (tubeLongitudinalSpeed K x.1.1 *
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) •
      ((tubeLongitudinalSpeed K x.1.1)⁻¹ •
        KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection x.1.1) +
      (nativeTubeSourceDerivativeEquiv K x v).2 0 • 0 +
      (nativeTubeSourceDerivativeEquiv K x v).2 1 • 0 =
        (nativeTubeSourceDerivativeEquiv K x v).1
    rw [smul_zero, smul_zero, add_zero, add_zero, smul_smul]
    have hc : tubeLongitudinalSpeed K x.1.1 *
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 *
          (tubeLongitudinalSpeed K x.1.1)⁻¹ =
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 := by
      field_simp [(tubeLongitudinalSpeed_pos K x.1.1).ne']
    rw [hc, tubeLongitudeForm_expansion]
  · change _ • (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2) +
        (nativeTubeSourceDerivativeEquiv K x v).2 0 • EuclideanSpace.single 0 1 +
        (nativeTubeSourceDerivativeEquiv K x v).2 1 • EuclideanSpace.single 1 1 = _
    rw [smul_zero, zero_add]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp

/-- Surjectivity of the LITERAL cover differential follows from its action on
actual frames and the actual target coframe expansion. -/
theorem actualSourceCover_tangent_surjective (K : Representative) {nu : ℕ}
    (hnu : nu ≠ 0) (x : nativeTubeSourceOpen K) :
    Function.Surjective (mfderiv sourceModel sourceModel (nativeTubeSourceCover K nu) x) := by
  intro v
  refine ⟨∑ j : Fin 3, nativeTubeSourceCoframe K (nu : ℝ)
      (nativeTubeSourceCover K nu x) j v • nativeTubeSourceConeFrame K 1 x j, ?_⟩
  simp only [map_sum, map_smul, nativeTubeSourceCover_frame K hnu]
  exact nativeTubeSourceCoframe_expansion K (by exact_mod_cast hnu : (nu : ℝ) ≠ 0) _ v

/-- The original radius-preserving cover is surjective on the SAME punctured
source, retaining each longitude and every point of the original open tube. -/
theorem actualSourceCover_surjective (K : Representative) {nu : ℕ} (hnu : nu ≠ 0) :
    Function.Surjective (nativeTubeSourceCover K nu) := by
  intro x
  obtain ⟨z, hz⟩ := coverMap_surjective hnu x.1.2
  have hn : ‖z‖ = ‖x.1.2‖ := by
    rw [← hz, coverMap_norm]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact x.property.2 (norm_eq_zero.mp hn.symm)
  let y : nativeTubeSourceOpen K := ⟨(x.1.1, z), by
    exact ⟨by change ‖z‖ < tubeRadius K; rw [hn]; exact x.property.1, hz0⟩⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact hz

/-- Pointwise inverse of the ACTUAL regular gauge, retaining its negative
logarithmic derivative. No physical collar normal form is assumed. -/
theorem actualRegularMatrix_diagonal_converse (K : Representative) (nu ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) (c : ℝ)
    (hR : nativeRegularMatrix K nu ell A x v = c • KnotHolonomy.Analysis.SU2AngularConnection.H) :
    nativeTubeCoveredMatrix K nu A x v =
      (c - (ell : ℝ) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  let g : SU2 := nativeRegularGauge K ell x
  let gi : Matrix2 := ((g⁻¹ : SU2) : Matrix2)
  have hi : gi * (g : Matrix2) = 1 := by
    change (((g⁻¹ * g : SU2)) : Matrix2) = 1
    simp
  have hc (T : Matrix2) : gi * ((g : Matrix2) * T * gi) * (g : Matrix2) = T := by
    calc
      gi * ((g : Matrix2) * T * gi) * (g : Matrix2) =
          (gi * (g : Matrix2)) * T * (gi * (g : Matrix2)) := by noncomm_ring
      _ = T := by rw [hi, one_mul, mul_one]
  have hconj : (g : Matrix2) * nativeTubeCoveredMatrix K nu A x v * gi =
      (c - (ell : ℝ) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    rw [nativeRegularMatrix, manifoldGaugeTransform_apply,
      nativeRegularGauge_logDerivative] at hR
    have he := eq_add_of_sub_eq hR
    change (g : Matrix2) * nativeTubeCoveredMatrix K nu A x v * gi = _ at he
    rw [← add_smul] at he
    convert he using 1 <;> congr 1 <;> ring
  have hmodel (r : ℝ) : (g : Matrix2) * (r • KnotHolonomy.Analysis.SU2AngularConnection.H) * gi = r • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun T : Matrix2 => r • T)
      (SingularAnalysis.CompatibleCover.killingGauge_conjugates_H ell x.1.2)
  calc
    nativeTubeCoveredMatrix K nu A x v =
        gi * ((g : Matrix2) * nativeTubeCoveredMatrix K nu A x v * gi) * (g : Matrix2) :=
      (hc _).symm
    _ = gi * ((g : Matrix2) *
        ((c - (ell : ℝ) * thetaForm x.1.2
          (nativeTubeSourceDerivativeEquiv K x v).2) • KnotHolonomy.Analysis.SU2AngularConnection.H) * gi) * (g : Matrix2) := by
      rw [hconj, hmodel]
    _ = _ := hc _

variable {K : Representative}
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The smooth physical longitude coefficient includes the ACTUAL knot speed. -/
def actualBoundaryLongitudeScalar (side : Bool) (c : Circle) : ℝ :=
  actualBoundaryModelLongitude nu ell B hB side (c, 0) *
    tubeLongitudinalSpeed (endKnot (K := K) side) c

theorem actualBoundaryLongitudeScalar_smooth (side : Bool) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (actualBoundaryLongitudeScalar nu ell B hB side) := by
  exact ((actualBoundaryModelData nu ell B hB side).2.2.1.comp
    (contMDiff_id.prodMk contMDiff_const)).mul
      (tubeLongitudinalSpeed_contMDiff (endKnot (K := K) side))

/-- The full genuine base-circle covector, in the original longitude convention. -/
def actualBoundaryLongitudeCovector (side : Bool) (c : Circle) :
    TangentSpace (𝓡 1) c →L[ℝ] ℝ :=
  actualBoundaryLongitudeScalar nu ell B hB side c • tubeLongitudeForm c

theorem actualBoundaryLongitudeCovector_evaluation_smooth (side : Bool) :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun v : TangentBundle (𝓡 1) Circle =>
        actualBoundaryLongitudeCovector nu ell B hB side v.proj v.2) := by
  exact ((actualBoundaryLongitudeScalar_smooth nu ell B hB side).comp
    (Bundle.contMDiff_proj (TangentSpace (𝓡 1)))).mul tubeLongitudeForm_contMDiff

/-- Original Cartesian hB determines the ENTIRE regular tangent covector. -/
theorem actualBoundaryRegularMatrix_fullTangent (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side))
    (hx : ‖x.1.2‖ < actualBoundaryModelRadius nu ell B hB side)
    (v : TangentSpace sourceModel x) :
    nativeRegularMatrix (endKnot (K := K) side) nu ell (B side).val x v =
      actualBoundaryLongitudeCovector nu ell B hB side x.1.1
        (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v).1 • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  let k := endKnot (K := K) side
  have hd := actualBoundaryModelData nu ell B hB side
  have he := congrArg (nativeRegularMatrix k nu ell (B side).val x)
    (actualCartesianSource_expansion k x v)
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    hd.2.2.2.2 x hx 0, hd.2.2.2.2 x hx 1, hd.2.2.2.2 x hx 2] at he
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [if_pos rfl, if_neg h10, if_neg h20, ite_true, smul_zero, add_zero] at he
  rw [← he, smul_smul]
  change (nativeTubeSourceCoframe k 1 x 0 v *
    actualBoundaryModelLongitude nu ell B hB side x.1) • KnotHolonomy.Analysis.SU2AngularConnection.H = _
  rw [hd.2.2.2.1 x.1]
  change ((tubeLongitudinalSpeed k x.1.1 *
      tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv k x v).1) *
        actualBoundaryModelLongitude nu ell B hB side (x.1.1, 0)) • KnotHolonomy.Analysis.SU2AngularConnection.H =
      ((actualBoundaryModelLongitude nu ell B hB side (x.1.1, 0) *
        tubeLongitudinalSpeed k x.1.1) *
          tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv k x v).1) • KnotHolonomy.Analysis.SU2AngularConnection.H
  congr 1
  ring

/-- The actual covered original B, with its genuine negative angular residue. -/
theorem actualBoundaryCoveredMatrix_fullTangent (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side))
    (hx : ‖x.1.2‖ < actualBoundaryModelRadius nu ell B hB side)
    (v : TangentSpace sourceModel x) :
    nativeTubeCoveredMatrix (endKnot (K := K) side) nu (B side).val x v =
      (actualBoundaryLongitudeCovector nu ell B hB side x.1.1
          (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v).1 -
        (ell : ℝ) * thetaForm x.1.2
          (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v).2) • KnotHolonomy.Analysis.SU2AngularConnection.H :=
  actualRegularMatrix_diagonal_converse (endKnot (K := K) side) nu ell (B side).val
    x v _ (actualBoundaryRegularMatrix_fullTangent nu ell B hB side x hx v)

/-- The physical collar formula for the SAME original B follows from hB.
Every original point and tangent inside its unchanged witness radius is retained.
The compatible relation is exactly nu*omega=ell, with the original sign. -/
theorem actualBoundaryModel_physicalCollar (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) :
    NativeCollarNormalForm (endKnot (K := K) side) (B side).val omega
      (actualBoundaryLongitudeCovector nu ell B hB side)
      (actualBoundaryModelRadius nu ell B hB side) := by
  let k := endKnot (K := K) side
  have himage (x : nativeTubeSourceOpen k)
      (hx : ‖x.1.2‖ < actualBoundaryModelRadius nu ell B hB side)
      (v : TangentSpace sourceModel (nativeTubeSourceCover k nu x)) :
      nativeTubeMatrixPullback k (B side).val (nativeTubeSourceCover k nu x) v =
        (-omega * sourceAngularForm (nativeTubeSourceCover k nu x : Source)
          (nativeTubeSourceDerivativeEquiv k (nativeTubeSourceCover k nu x) v)) • KnotHolonomy.Analysis.SU2AngularConnection.H +
        actualBoundaryLongitudeCovector nu ell B hB side (nativeTubeSourceCover k nu x).1.1
          (nativeTubeSourceDerivativeEquiv k (nativeTubeSourceCover k nu x) v).1 • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    obtain ⟨u, rfl⟩ := actualSourceCover_tangent_surjective k hnu x v
    have hc := actualBoundaryCoveredMatrix_fullTangent nu ell B hB side x hx u
    rw [nativeTubeCoveredMatrix_eq_iterated, manifoldPullback_apply] at hc
    rw [hc, sourceAngularForm_eq_normalTheta]
    simp only [nativeTubeSourceCover_mfderiv k nu x u, tubeSourceCover_mfderiv nu x.property.2]
    change _ = (-omega * thetaForm (coverMap nu x.1.2)
      (fderiv ℝ (coverMap nu) x.1.2 (nativeTubeSourceDerivativeEquiv k x u).2)) • KnotHolonomy.Analysis.SU2AngularConnection.H +
      actualBoundaryLongitudeCovector nu ell B hB side x.1.1
        (nativeTubeSourceDerivativeEquiv k x u).1 • KnotHolonomy.Analysis.SU2AngularConnection.H
    rw [coverMap_thetaForm nu x.property.2, ← add_smul, ← hcompat]
    congr 1
    ring
  intro x hx v
  obtain ⟨y, hy⟩ := actualSourceCover_surjective k hnu x
  have hrad : ‖y.1.2‖ = ‖x.1.2‖ := by
    rw [← hy]
    exact (coverMap_norm nu y.1.2).symm
  have hyR : ‖y.1.2‖ < actualBoundaryModelRadius nu ell B hB side := by
    rw [hrad]
    exact hx
  have h := himage y hyR
  rw [hy] at h
  exact h v

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalFormConverse
end
end NormalEndThreeOwnerExactBody01

section NormalEndThreeOwnerExactBody02

/-!
Actual full end-tangent pullback of the SAME B-dependent cutoff angular form.
Uses the already supplied actual whole-seam inverse coordinates, full joint
normal derivative, corrected connection parallelness and positive orientation.
The original full tube radius, both ends and all positive end times are retained;
the underlying coordinate identity also retains original EndTime zero.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualSurfaceOrientationCoefficient
open NativeActualNormalizedNormalCharts NativeActualNormalQuotientBundle
open NativeActualWholeSeamTubeCoordinates NativeNormalCutoffCovariance
open NativeActualNormalBundleCore NativeNormalFullSurfaceIntegrability
open NativeNormalAngularCartan NativePositiveNormalTransition
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalEndAgreement NativeActualRelativeGaugedNormalCharts
open NativeActualNormalEndParameterRegularity
open NativeActualRelativeGaugedNormalTransition NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualRelativeOriginalEndConnectionRate
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalEndInverseFunction
open NativeActualPreferredModelExtension NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredConeOverlap NativeActualPreferredInnerEndMetric
open NativeActualPreferredOriginalEndConnectionRate NativeActualPreferredEndNormalFrameComparison
open NativeActualInnerConeGlobalProductEnd NativeActualCutoffAngularForm
open NativeActualSectionCutoffAngularForm NativeActualBoundaryRelativeReduction


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAngularEnd

universe u
variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The original geometric normal angular coefficient equals the original
native dtheta, with the same positive quarter-turn and unchanged Euclidean norm. -/
theorem originalNormalAngular_eq_nativeTheta (w xi : Model 2) (hw : w ≠ 0) :
    normalAngular w xi = NormalCone.thetaForm w xi := by
  have hJ : NormalCone.quarterTurn w = normalQuarterTurn w := by
    apply coordinate_ext <;> simp [NormalCone.quarterTurn, normalQuarterTurn]
  rw [NormalCone.thetaForm_eq hw]
  change normalArea w xi / ‖w‖ ^ 2 = ‖w‖⁻¹ * NormalCone.angularForm w xi
  rw [NormalCone.angularForm_apply, NormalCone.angularUnit, real_inner_smul_left,
    hJ, ← normalArea_eq_quarterTurn_inner]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- FULL actual angular cancellation on the whole seam, including EndTime 0.
The chart memberships are genuine local coordinate premises; the center version
below supplies them from the original actual geometry, without any extra input. -/
theorem actualOriginalEndAngularCoordinates (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime) (w : N2) (hw : w ≠ 0)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source)
    (hc : fixedSurfaceChart G s (originalEndSurfacePoint d side c t) ∈ actualPreferredBaseCore G s)
    (u : TangentSpace wholeSeamTubeModel ((c, w), seamTimeOfEndTime d t)) :
    normalRadius (actualOriginalEndCoordinateMap G side s ((c, w), seamTimeOfEndTime d t)) =
        ‖w‖ ∧
    angularCoefficient (actualOriginalEndCoordinateMap G side s ((c, w), seamTimeOfEndTime d t))
        (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s)
          ((c, w), seamTimeOfEndTime d t) u) +
      actualRelativeConnectionWholeModel G s
        (baseCoordinates (actualOriginalEndCoordinateMap G side s ((c, w), seamTimeOfEndTime d t)))
        (baseCoordinates (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s)
          ((c, w), seamTimeOfEndTime d t) u)) =
        NormalCone.thetaForm w u.1.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let z : Source × SeamTime d := ((c, w), seamTimeOfEndTime d t)
  let y := actualOriginalEndBaseCoordinates G side s z
  let g := actualRelativeSeamChartMatrix G side s y
  let du := actualOriginalEndBaseDerivative G side s z u
  let xi := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w) u.1.2
  let drift := (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y du) w
  have hz : z ∈ actualOriginalEndCoordinateDomain G side s := by
    change originalSurfaceSeam (d := d) side (c, seamTimeOfEndTime d t) ∈
      normalizedBaseSet G s ∩ (fixedSurfaceChart G s).source
    rw [originalSurfaceSeam_nonnegative_time G side c t]
    exact ⟨hs, hb⟩
  have hy : y = fixedSurfaceChart G s (originalEndSurfacePoint d side c t) := by
    change fixedSurfaceChart G s (originalSurfaceSeam (d := d) side
      (c, seamTimeOfEndTime d t)) = _
    rw [originalSurfaceSeam_nonnegative_time G side c t]
  have hcore : y ∈ actualPreferredBaseCore G s := by rw [hy]; exact hc
  have hg := actualRelativeSeamChartMatrix_orthogonal G side s y
    (actualOriginalEndBaseCoordinates_mem_seamDomain G side s z hz)
  have hdet : orthogonalFrameDet g = 1 := by
    have hp := originalEndSeamChartMatrix_positiveOrthogonal G side s c t hs hb
    have hpdet := hp.2
    change orthogonalFrameDet
      (actualRelativeSeamChartMatrix G side s
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))) = 1 at hpdet
    simpa only [g, hy] using hpdet
  have hparallel : drift + actualRelativeConnectionWholeModel G s y du •
      normalQuarterTurn (g w) = 0 := by
    rw [actualRelativeConnectionWholeModel_eq G s y hcore]
    have h := actualRelativeEndCorrectedConnection_originalEnd_parallel G side s c t hs hb du w
    simpa only [← hy] using h
  have hangular := orthogonalParallel_angular g hg w xi drift hw
    (actualRelativeConnectionWholeModel G s y du) hparallel
  rw [hdet, one_mul, originalNormalAngular_eq_nativeTheta w xi hw] at hangular
  have hdu := actualOriginalEndCoordinateMap_mvfderiv G side s z hz u
  have hbu : baseCoordinates (mvfderiv wholeSeamTubeModel
      (actualOriginalEndCoordinateMap G side s) z u) = du := by
    rw [hdu, actualBaseCoordinates_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  have hnu : normalProjection (mvfderiv wholeSeamTubeModel
      (actualOriginalEndCoordinateMap G side s) z u) = drift + g xi := by
    rw [hdu, actualNormalProjection_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  constructor
  · rw [normalRadius_eq_normalProjection_norm, actualOriginalEndCoordinateMap_normal]
    exact orthogonalFrame_norm g hg w
  · rw [angularCoefficient_eq_normalAngular, actualOriginalEndCoordinateMap_normal,
      actualOriginalEndCoordinateMap_base, hnu, hbu]
    exact hangular

/-- Actual B-dependent covector in any actual covering chart, on every
complement tangent. All three existing cutoffs are combined by their proved laws. -/
theorem actualBoundaryAngularForm_inChart (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B)
    (s : Surface d) (q : Complement G)
    (hq : q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualBoundaryCutoffAngularForm G E nu ell B hB q v =
        actualBoundaryAngularCutoff G E nu ell B hB
          (normalRadius ((actualPreferredRestrictedNormalChart G s).chart.symm q.val)) *
        (angularCoefficient ((actualPreferredRestrictedNormalChart G s).chart.symm q.val)
            (actualPreferredConeInverseDerivative G s q.val
              (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v)) +
          actualRelativeConnectionWholeModel G s
            (baseCoordinates ((actualPreferredRestrictedNormalChart G s).chart.symm q.val))
            (baseCoordinates (actualPreferredConeInverseDerivative G s q.val
              (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v)))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [actualBoundaryCutoffAngularForm_apply, actualSectionCutoffAngularForm_apply,
    actualCutoffAngularForm_eq_chart G s q hq, actualAngularChartForm_apply,
    actualAngularModelCovector_apply, actualPreferredChart_ambientRadius G s q.val hq]
  let r := normalRadius ((actualPreferredRestrictedNormalChart G s).chart.symm q.val)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rw [← mul_assoc (actualSectionAngularCutoff G E r),
    actualSectionAngularCutoff_mul_original G E r hr, ← mul_assoc,
    actualBoundaryAngularCutoff_mul_section G E nu ell B hB r hr]

/-- Exact original endVector/endSpatialVector identity on the FULL original
punctured tube, every positive time on both ends, and every original tangent.
The actual cutoff is retained. This supplies the near-axis singular cancellation
needed for Abar without replacing physical B by its regular-cover transform. -/
theorem actualBoundaryAngularForm_originalEndTube (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (nu ell : ℕ)
    (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : PositiveTime)
    (hp : openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) ∉
      range (surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let p := (tubeMap (endKnot (K := K) side) (x : Source), t)
    ∀ v : TangentSpace ambientEndModel p,
      actualBoundaryCutoffAngularForm G E nu ell B hB (endPoint G side p hp)
          (endVector G side p hp v) =
        actualBoundaryAngularCutoff G E nu ell B hB ‖x.1.2‖ *
          sourceAngularForm (x : Source)
            (mfderiv (𝓡 3) sourceModel (tubeInverse (endKnot (K := K) side))
              (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro v
  let L := endKnot (K := K) side
  let p := (tubeMap L (x : Source), t)
  let s := originalEndSurfacePoint d side x.1.1 (positiveTimeToEndTime t)
  let z : Source × SeamTime d := ((x : Source), seamTimeOfEndTime d (positiveTimeToEndTime t))
  let T := (tubeMap_isLocalDiffeomorphOn L ⟨(x : Source), x.property.1⟩).mfderivToContinuousLinearEquiv
    (by simp)
  obtain ⟨a, ha⟩ := T.surjective v.1
  change mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source) a = v.1 at ha
  have hd := wholeSeamTubeMap_positive_mfderiv G side ((x : Source), t) (a, v.2)
  rw [ha] at hd
  change mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) z (a, v.2) =
    mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v at hd
  have hpoint : wholeSeamTubeMap d side z = openEndMap (d := d) side p :=
    congrFun (wholeSeamTubeMap_positive_composition d side) ((x : Source), t)
  have hz : z ∈ originalEndParameterRegion d side :=
    ⟨x.property.1, by change 0 ≤ (t : ℝ); exact t.property.le⟩
  have hs : s ∈ normalizedBaseSet G s := givenNormalizedNormalCharts_cover G s
  have hb : s ∈ (fixedSurfaceChart G s).source := mem_extChartAt_source (I := 𝓡 2) s
  have hc : fixedSurfaceChart G s s ∈ actualPreferredBaseCore G s :=
    actualPreferredBaseCenter_mem_core G s
  have hdom : z ∈ actualOriginalEndCoordinateDomain G side s := by
    change originalSurfaceSeam (d := d) side (x.1.1, seamTimeOfEndTime d (positiveTimeToEndTime t)) ∈
      normalizedBaseSet G s ∩ (fixedSurfaceChart G s).source
    rw [originalSurfaceSeam_nonnegative_time G side x.1.1 (positiveTimeToEndTime t)]
    exact ⟨hs, hb⟩
  have hi := (actualOriginalEndCoordinateMap_inverse G side s z hz hdom).2
  rw [hpoint] at hi
  have hcoords : (actualPreferredRestrictedNormalChart G s).chart.symm
      (openEndMap (d := d) side p) = actualOriginalEndCoordinateMap G side s z := by
    rw [actualPreferredRestrictedNormalChart_symm_apply]
    exact hi
  have hD := actualOriginalEndCoordinateMap_fullDerivative G side s z hz hdom (a, v.2)
  rw [hd, hpoint] at hD
  have hangular := actualOriginalEndAngularCoordinates G side s x.1.1
    (positiveTimeToEndTime t) x.1.2 x.property.2 hs hb hc (a, v.2)
  have h := actualBoundaryAngularForm_inChart G E nu ell B hB s (endPoint G side p hp)
    (actualPreferredRestrictedChart_originalPositiveTube_mem G side x t) (endVector G side p hp v)
  rw [originalEndVector_ambient_mfderiv] at h
  change actualBoundaryCutoffAngularForm G E nu ell B hB (endPoint G side p hp)
      (endVector G side p hp v) =
    actualBoundaryAngularCutoff G E nu ell B hB
      (normalRadius ((actualPreferredRestrictedNormalChart G s).chart.symm (openEndMap (d := d) side p))) *
      (angularCoefficient ((actualPreferredRestrictedNormalChart G s).chart.symm (openEndMap (d := d) side p))
        (actualPreferredConeInverseDerivative G s (openEndMap (d := d) side p)
          (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v)) +
        actualRelativeConnectionWholeModel G s
          (baseCoordinates ((actualPreferredRestrictedNormalChart G s).chart.symm (openEndMap (d := d) side p)))
          (baseCoordinates (actualPreferredConeInverseDerivative G s (openEndMap (d := d) side p)
            (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v)))) at h
  rw [hcoords, hD, hangular.1, hangular.2] at h
  rw [h, originalTubeEndSpatialVector_eq G side x t hp v a ha]
  change actualBoundaryAngularCutoff G E nu ell B hB ‖x.1.2‖ *
      NormalCone.thetaForm x.1.2 a.2 =
    actualBoundaryAngularCutoff G E nu ell B hB ‖x.1.2‖ *
      sourceAngularForm (x : Source)
        (mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x)
          (nativeTubeWholeSourceDerivative L x a))
  rw [nativeTubeWholeSourceDerivative_inverse, sourceAngularForm_eq_normalTheta]

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAngularEnd
end
end NormalEndThreeOwnerExactBody02

section NormalEndThreeOwnerExactBody03

/-!
An ACTUAL smooth full-source matrix for the physical regularized end connection.
The normal covector is omega*(chi_B-1)*dtheta; chi_B is exactly one on an actual
neighborhood of the axis, so this covector is literally zero there. The original
nonzero longitude covector and original hB radius are retained. This is a local
matrix supplier for Abar, not a claimed global EndReference connection.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalFormConverse


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundarySmoothEndMatrix

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- Native dtheta is C∞ off its actual normal origin, with its original norm. -/
theorem actualNativeTheta_contDiffAt (w : KnotHolonomy.Family.KnotNormalTwoFrame.E2) (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ NormalCone.thetaForm w := by
  have h := ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul
    (NormalCone.angularForm_contDiffAt hw)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with y hy
  exact NormalCone.thetaForm_eq hy

variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B) (omega : ℝ)

/-- Literal full-space normal remainder. Its value at zero is the same formula;
local vanishing is proved from the ACTUAL cutoff, not stipulated as smoothness. -/
def actualRegularizedNormalCovector (w : KnotHolonomy.Family.KnotNormalTwoFrame.E2) : KnotHolonomy.Family.KnotNormalTwoFrame.E2 →L[ℝ] ℝ :=
  (omega * (actualBoundaryAngularCutoff G E nu ell B hB ‖w‖ - 1)) •
    NormalCone.thetaForm w

theorem actualRegularizedNormalCovector_zero_near (w : KnotHolonomy.Family.KnotNormalTwoFrame.E2)
    (hw : ‖w‖ ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4) :
    actualRegularizedNormalCovector G E nu ell B hB omega w = 0 := by
  rw [actualRegularizedNormalCovector,
    (actualBoundaryAngularCutoff_properties G E nu ell B hB).2.1 ‖w‖ (norm_nonneg _) hw,
    sub_self, mul_zero, zero_smul]

/-- ACTUAL C∞ extension across every normal-axis point. -/
theorem actualRegularizedNormalCovector_smooth :
    ContDiff ℝ ∞ (actualRegularizedNormalCovector G E nu ell B hB omega) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst w
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)
      (div_pos (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1
        (by norm_num : (0 : ℝ) < 4))] with y hy
    apply actualRegularizedNormalCovector_zero_near
    have hyr : ‖y‖ < actualBoundaryUniformNormalRadius G E nu ell B hB / 4 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact hyr.le
  · exact (contDiffAt_const.mul
      (((actualBoundaryAngularCutoff_properties G E nu ell B hB).1.contDiffAt.comp w
        (contDiffAt_norm ℝ hw)).sub contDiffAt_const)).smul
          (actualNativeTheta_contDiffAt w hw)

/-- An actual matrix-valued one-form on full Circle × KnotHolonomy.Family.KnotNormalTwoFrame.E2, including the axis.
Its longitude part is the smooth original true-speed beta, with no zeroing. -/
def actualRegularizedSourceMatrix (side : Bool) :
    TangentMatrixForm sourceModel (M := Source) :=
  regularLongitudeMatrix (actualBoundaryLongitudeCovector nu ell B hB side) +
    manifoldPullback sourceModel 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2)
      (fun w => (actualRegularizedNormalCovector G E nu ell B hB omega w).smulRight KnotHolonomy.Analysis.SU2AngularConnection.H) Prod.snd

theorem actualRegularizedSourceMatrix_apply (side : Bool)
    (x : Source) (v : TangentSpace sourceModel x) :
    actualRegularizedSourceMatrix G E nu ell B hB omega side x v =
      actualBoundaryLongitudeCovector nu ell B hB side x.1 v.1 • KnotHolonomy.Analysis.SU2AngularConnection.H +
      (omega * (actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ - 1) *
        NormalCone.thetaForm x.2 v.2) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  change regularLongitudeMatrix (actualBoundaryLongitudeCovector nu ell B hB side) x v +
    manifoldPullback sourceModel 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2)
      (fun w => (actualRegularizedNormalCovector G E nu ell B hB omega w).smulRight KnotHolonomy.Analysis.SU2AngularConnection.H)
        Prod.snd x v = _
  rw [regularLongitudeMatrix_apply, manifoldPullback_apply, mfderiv_snd]
  rfl

/-- The actual full-source coefficient is diagonal in exactly the original KnotHolonomy.Analysis.SU2AngularConnection.H. -/
theorem actualRegularizedSourceMatrix_diagonal (side : Bool)
    (x : Source) (v : TangentSpace sourceModel x) :
    actualRegularizedSourceMatrix G E nu ell B hB omega side x v =
      (actualBoundaryLongitudeCovector nu ell B hB side x.1 v.1 +
        omega * (actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ - 1) *
          NormalCone.thetaForm x.2 v.2) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [actualRegularizedSourceMatrix_apply, ← add_smul]

/-- The literal original matrix action commutes with the first-coordinate
projection. Actual unitary end frames transport this identity to the SAME P. -/
theorem actualRegularizedSourceMatrix_firstProjection (side : Bool)
    (x : Source) (v : TangentSpace sourceModel x) (w : SU2Model) :
    ASDNormalConventions.matrixOnVector
        (actualRegularizedSourceMatrix G E nu ell B hB omega side x v)
        (w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      (ASDNormalConventions.matrixOnVector
        (actualRegularizedSourceMatrix G E nu ell B hB omega side x v) w) 0 •
          EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  rw [actualRegularizedSourceMatrix_diagonal]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ASDNormalConventions.matrixOnVector, KnotHolonomy.Analysis.SU2AngularConnection.H, Fin.sum_univ_two]

theorem actualRegularizedSourceMatrix_su2 (side : Bool)
    (x : Source) (v : TangentSpace sourceModel x) :
    actualRegularizedSourceMatrix G E nu ell B hB omega side x v ∈ su2 := by
  rw [actualRegularizedSourceMatrix_apply]
  exact su2.add_mem (su2.smul_mem _ H_mem_su2) (su2.smul_mem _ H_mem_su2)

/-- Smoothness on the original tangent bundle, including the entire axis. -/
theorem actualRegularizedSourceMatrix_smooth (side : Bool) :
    ContMDiff sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel Source =>
        actualRegularizedSourceMatrix G E nu ell B hB omega side z.proj z.2) := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun z : TangentBundle sourceModel Source => z.proj) := contMDiff_proj _
  have hw : ContMDiff sourceModel.tangent 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2) ∞
      (fun z : TangentBundle sourceModel Source => z.proj.2) := contMDiff_snd.comp hb
  have hnormal := ((actualRegularizedNormalCovector_smooth G E nu ell B hB omega).contMDiff.comp hw).clm_apply
    tubeNormalVelocity_contMDiff
  have hlong := regularLongitudeMatrix_contMDiff
    (actualBoundaryLongitudeCovector nu ell B hB side)
    (actualBoundaryLongitudeCovector_evaluation_smooth nu ell B hB side)
  convert hlong.add (hnormal.smul (contMDiff_const (c := KnotHolonomy.Analysis.SU2AngularConnection.H))) using 1
  funext z
  dsimp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
  rw [actualRegularizedSourceMatrix_apply, regularLongitudeMatrix_apply]
  rfl

/-- This actual smooth matrix equals the physical original B plus its actual
cutoff angular correction on the unchanged hB collar. The eta end-tangent theorem
identifies that cutoff coefficient with the SAME constructed four-dimensional eta.
This equality is on the physical tube pullback, not on nativeRegularMatrix. -/
theorem actualRegularizedSourceMatrix_originalB (hnu : nu ≠ 0)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side))
    (hx : ‖x.1.2‖ < actualBoundaryModelRadius nu ell B hB side)
    (v : TangentSpace sourceModel x) :
    actualRegularizedSourceMatrix G E nu ell B hB omega side (x : Source)
        (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v) =
      nativeTubeMatrixPullback (endKnot (K := K) side) (B side).val x v +
        (omega * actualBoundaryAngularCutoff G E nu ell B hB ‖x.1.2‖ *
          sourceAngularForm (x : Source)
            (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v)) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [actualRegularizedSourceMatrix_apply,
    actualBoundaryModel_physicalCollar nu ell B hB hnu omega hcompat side x hx v,
    sourceAngularForm_eq_normalTheta, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  ring

end KnotHolonomy.ContractRevision20261026.NativeActualBoundarySmoothEndMatrix
end
end NormalEndThreeOwnerExactBody03

section NormalEndThreeOwnerExactBody04

/-!
The actual B-dependent neighborhood supplies the original spatial tube and its
original hB collar on BOTH entire ends.  These are consequences of the already
constructed neighborhood and support, rather than additional geometric inputs.
The corresponding actual angular covector vanishes outside the original tube.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026
open NativeActualInnerEndAmbientNeighborhood NativeActualStrongInnerEndAmbientNeighborhood
open NativeActualUniformNormalSupport NativeActualBoundaryRelativeReduction


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndSupport

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

theorem actualBoundaryNormalNeighborhood_subset_innerEndAmbientOpen :
    (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) ⊆
      actualInnerEndAmbientOpen G := by
  intro q hq
  have hc := ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
    (subset_closure hq)).2
  exact actualStrongInnerEndAmbientCore_closure_subset_open G (subset_closure hc)

/-- No restriction on the original nonnegative time, including the seam. -/
theorem actualBoundaryNormalNeighborhood_originalEnd_spatial_mem_innerTube
    (side : Bool) (p : UnitS3) (t : EndTime)
    (hq : originalEndWithZero d side (p, t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB) :
    p ∈ actualInnerSpatialEndTube K side :=
  actualInnerEndAmbientOpen_originalEnd_mem_innerTube G side p t
    (actualBoundaryNormalNeighborhood_subset_innerEndAmbientOpen G E nu ell B hB hq)

/-- Actual whole-end coordinates, INCLUDING the axis and every nonnegative
time. This is the domain needed to preserve the reduction even on the surface. -/
theorem actualBoundaryNormalNeighborhood_originalEnd_coordinates
    (side : Bool) (p : UnitS3) (t : EndTime)
    (hq : originalEndWithZero d side (p, t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB) :
    ∃ z : Source, ‖z.2‖ < actualBoundaryModelRadius nu ell B hB side ∧
      tubeMap (endKnot (K := K) side) z = p := by
  obtain ⟨z, hz, hzp⟩ :=
    actualBoundaryNormalNeighborhood_originalEnd_spatial_mem_innerTube G E nu ell B hB side p t hq
  have hr : ‖z.2‖ < innerRadius (endKnot (K := K) side) := hz
  have hsrc : ‖z.2‖ < tubeRadius (endKnot (K := K) side) :=
    hr.trans ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _))
  refine ⟨z, ?_, hzp⟩
  apply actualBoundaryNormalNeighborhood_originalEnd_radius G E nu ell B hB side z.1 t z.2 hsrc
  simpa only [hzp] using hq

/-- Every actual complement end point in N_B has actual native tube coordinates
inside its UNCHANGED original hB witness radius.  Puncture follows from the same
original complement point, and no normal-coordinate witness is assumed. -/
theorem actualBoundaryNormalNeighborhood_originalPositiveEnd_coordinates
    (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d))
    (hq : openEndMap (d := d) side p ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB) :
    ∃ x : nativeTubeSourceOpen (endKnot (K := K) side),
      ‖x.val.2‖ < actualBoundaryModelRadius nu ell B hB side ∧
      tubeMap (endKnot (K := K) side) x.val = p.1 := by
  have he : originalEndWithZero d side (p.1, positiveTimeToEndTime p.2) =
      openEndMap (d := d) side p := by cases side <;> rfl
  have hq0 := hq
  rw [← he] at hq0
  obtain ⟨z, hz, hzp⟩ :=
    actualBoundaryNormalNeighborhood_originalEnd_spatial_mem_innerTube
      G E nu ell B hB side p.1 (positiveTimeToEndTime p.2) hq0
  have hr : ‖z.2‖ < innerRadius (endKnot (K := K) side) := hz
  have hsrc : z ∈ tubeDomainOpen (endKnot (K := K) side) :=
    hr.trans ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _))
  change tubeMap (endKnot (K := K) side) z = p.1 at hzp
  have hn : z.2 ≠ 0 := by
    intro hzero
    apply (endBoundaryPoint G side p hp).property
    refine ⟨z.1, ?_⟩
    have hz0 : z = (z.1, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)) := by
      apply Prod.ext
      · rfl
      · exact hzero
    change (endKnot (K := K) side) z.1 = p.1
    rw [← hzp, hz0, tubeMap_zero]
  refine ⟨⟨z, hsrc, hn⟩, ?_, hzp⟩
  apply actualBoundaryNormalNeighborhood_originalEnd_radius G E nu ell B hB
    side z.1 (positiveTimeToEndTime p.2) z.2 hsrc
  simpa only [hzp] using hq0

theorem actualBoundaryCutoffAngularForm_nonzero_mem_neighborhood
    (q : Complement G) :
    letI := G.ambientCharts
    actualBoundaryCutoffAngularForm G E nu ell B hB q ≠ 0 →
      q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB := by
  letI := G.ambientCharts
  intro hq
  exact actualBoundaryClosedHalfDisk_subset_neighborhood G E nu ell B hB
    ((actualNormalOpenDiskImage_subset_closedImage G _)
      (actualBoundaryCutoffAngularForm_nonzero_mem G E nu ell B hB q hq))

/-- The already qualified ambient CLOSED SUPPORT inclusion supplies an actual
zero germ at every complement point outside N_B. This is stronger than merely
knowing the point value is zero and justifies smooth extension of eta times a
locally defined projector through the boundary of N_B. -/
theorem actualBoundaryCutoffAngularForm_zero_germ_off_neighborhood
    (q : Complement G)
    (hq : q.val ∉ actualBoundaryNormalNeighborhood G E nu ell B hB) :
    letI := G.ambientCharts
    ∀ᶠ r in 𝓝 q, actualBoundaryCutoffAngularForm G E nu ell B hB r = 0 := by
  letI := G.ambientCharts
  let C := closure (actualBoundaryCutoffAngularAmbientSupport G E nu ell B hB)
  have hc : C ⊆ (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) :=
    (actualBoundaryCutoffAngularAmbientSupport_closure G E nu ell B hB).2
  have hqc : q.val ∉ C := fun h => hq (hc h)
  have hne : ∀ᶠ r in 𝓝 q, r.val ∉ C :=
    continuous_subtype_val.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hqc)
  filter_upwards [hne] with r hr
  by_contra hnonzero
  exact hr (subset_closure ⟨r, hnonzero, rfl⟩)

/-- The same actual covector is zero outside the original spatial inner tube,
at every original nonnegative time.  There is no time cutoff in this identity. -/
theorem actualBoundaryCutoffAngularForm_originalEnd_zero_off_innerTube
    (side : Bool) (p : UnitS3) (t : EndTime) (q : Complement G)
    (hq : q.val = originalEndWithZero d side (p, t))
    (hp : p ∉ actualInnerSpatialEndTube K side) :
    letI := G.ambientCharts
    actualBoundaryCutoffAngularForm G E nu ell B hB q = 0 := by
  letI := G.ambientCharts
  by_contra hne
  have hn := actualBoundaryCutoffAngularForm_nonzero_mem_neighborhood G E nu ell B hB q hne
  rw [hq] at hn
  exact hp (actualBoundaryNormalNeighborhood_originalEnd_spatial_mem_innerTube
    G E nu ell B hB side p t hn)

/-- Literal whole-end vanishing outside the original full punctured tube. -/
theorem actualBoundaryCutoffAngularForm_originalPositiveEnd_zero_off_tube
    (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d))
    (htube : endBoundaryPoint G side p hp ∉ puncturedTube (endKnot (K := K) side)) :
    letI := G.ambientCharts
    actualBoundaryCutoffAngularForm G E nu ell B hB (endPoint G side p hp) = 0 := by
  letI := G.ambientCharts
  apply actualBoundaryCutoffAngularForm_originalEnd_zero_off_innerTube G E nu ell B hB
    side p.1 (positiveTimeToEndTime p.2) (endPoint G side p hp)
  · cases side <;> rfl
  · intro hin
    apply htube
    obtain ⟨z, hz, hzp⟩ := hin
    have hr : ‖z.2‖ < innerRadius (endKnot (K := K) side) := hz
    exact ⟨z, hr.trans ((innerRadius_lt_outerRadius _).trans
      (outerRadius_lt_tubeRadius _)), hzp⟩

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndSupport
end
end NormalEndThreeOwnerExactBody04

section NormalEndThreeOwnerExactBody05

/-!
The actual boundary correction on the ENTIRE original three-dimensional knot
complement. The literal B-dependent cutoff angular matrix is pulled through
the actual tube inverse and extended by zero using its proved support margin.
Every original component of B is retained. The resulting matrix is smooth on
the whole complement and agrees with the actual smooth full-source matrix on
the original hB collar. The subsequent full-sphere extension is separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration ReferenceConnection ManifoldConnections SingularAnalysis.FixedCone
open FixedConeBridge
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalFormConverse
open NativeActualBoundarySmoothEndMatrix


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndComplementMatrix

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
local notation "Hgen" => KnotHolonomy.Analysis.SU2AngularConnection.H
local notation "KComp" => KnotHolonomy.Family.KnotComplement.Complement
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

def actualBoundarySourceAngularMatrix : TangentMatrixForm sourceModel (M := Source) :=
  fun x => actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ •
    (sourceAngularForm x).smulRight Hgen

theorem actualBoundarySourceAngularMatrix_apply (x : Source)
    (v : TangentSpace sourceModel x) :
    actualBoundarySourceAngularMatrix G E nu ell B hB x v =
      (actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ * sourceAngularForm x v) • Hgen := by
  simp only [actualBoundarySourceAngularMatrix, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul]

theorem actualBoundarySourceAngularMatrix_su2 (x : Source)
    (v : TangentSpace sourceModel x) :
    actualBoundarySourceAngularMatrix G E nu ell B hB x v ∈ su2 := by
  rw [actualBoundarySourceAngularMatrix_apply]
  exact su2.smul_mem _ H_mem_su2

theorem actualBoundarySourceAngularMatrix_smooth :
    ContMDiffOn sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel Source =>
        actualBoundarySourceAngularMatrix G E nu ell B hB z.proj z.2)
      {z | z.proj ∈ puncturedSource} := by
  have hp : ContMDiff sourceModel.tangent sourceModel ∞
      (fun z : TangentBundle sourceModel Source => z.proj) := contMDiff_proj _
  have hw : ContMDiff sourceModel.tangent 𝓘(ℝ, N2) ∞
      (fun z : TangentBundle sourceModel Source => z.proj.2) := contMDiff_snd.comp hp
  intro z hz
  have hn := (contDiffAt_norm ℝ hz).contMDiffAt.comp z (hw z)
  have hc := (actualBoundaryAngularCutoff_properties G E nu ell B hB).1.contDiffAt.contMDiffAt.comp z hn
  have hH : ContMDiffWithinAt sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun _ : TangentBundle sourceModel Source => Hgen)
      {y | y.proj ∈ puncturedSource} z := contMDiffWithinAt_const
  have h := (hc.contMDiffWithinAt.mul (sourceAngularForm_contMDiffOn z hz)).smul hH
  apply h.congr
  · intro y hy
    exact actualBoundarySourceAngularMatrix_apply G E nu ell B hB y.proj y.2
  · exact actualBoundarySourceAngularMatrix_apply G E nu ell B hB z.proj z.2

def actualBoundaryTubeAngularMatrix (side : Bool) :
    TangentMatrixForm (𝓡 3) (M := KComp (endKnot (K := K) side)) :=
  manifoldPullback (𝓡 3) sourceModel (actualBoundarySourceAngularMatrix G E nu ell B hB)
    (tubeInverse (endKnot (K := K) side))

theorem actualBoundaryTubeAngularMatrix_smooth (side : Bool) :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) =>
        actualBoundaryTubeAngularMatrix G E nu ell B hB side z.proj z.2)
      {z | z.proj ∈ puncturedTube (endKnot (K := K) side)} :=
  manifoldPullback_contMDiffOn (𝓡 3) sourceModel
    (actualBoundarySourceAngularMatrix G E nu ell B hB)
    (tubeInverse (endKnot (K := K) side)) (puncturedTube_isOpen _)
    (tubeInverse_contMDiffOn _) (fun _ hp => tubeInverse_normal_ne_zero _ hp)
    (actualBoundarySourceAngularMatrix_smooth G E nu ell B hB)

def actualBoundaryEndAngularMatrix (side : Bool) :
    TangentMatrixForm (𝓡 3) (M := KComp (endKnot (K := K) side)) := by
  classical
  exact fun q => if q ∈ puncturedTube (endKnot (K := K) side) then
    actualBoundaryTubeAngularMatrix G E nu ell B hB side q else 0

theorem actualBoundaryEndAngularMatrix_eq_tube (side : Bool)
    (q : KComp (endKnot (K := K) side))
    (hq : q ∈ puncturedTube (endKnot (K := K) side)) :
    actualBoundaryEndAngularMatrix G E nu ell B hB side q =
      actualBoundaryTubeAngularMatrix G E nu ell B hB side q := by
  simp only [actualBoundaryEndAngularMatrix, if_pos hq]

theorem actualBoundaryEndAngularMatrix_zero_off_tube (side : Bool)
    (q : KComp (endKnot (K := K) side))
    (hq : q ∉ puncturedTube (endKnot (K := K) side)) :
    actualBoundaryEndAngularMatrix G E nu ell B hB side q = 0 := by
  simp only [actualBoundaryEndAngularMatrix, if_neg hq]

/-- A strictly smaller closed original cutoff region supplies the zero germ at
the edge of the whole tube. No compactness in the punctured complement is used. -/
theorem actualBoundaryEndAngularMatrix_zero_off_cutoff (side : Bool)
    (q : KComp (endKnot (K := K) side))
    (hq : q ∉ cutoffRegion (endKnot (K := K) side)) :
    actualBoundaryEndAngularMatrix G E nu ell B hB side q = 0 := by
  by_cases ht : q ∈ puncturedTube (endKnot (K := K) side)
  · rw [actualBoundaryEndAngularMatrix_eq_tube G E nu ell B hB side q ht]
    apply ContinuousLinearMap.ext
    intro v
    rw [actualBoundaryTubeAngularMatrix, manifoldPullback_apply,
      actualBoundarySourceAngularMatrix_apply]
    have hr : outerRadius (endKnot (K := K) side) ≤
        ‖(tubeInverse (endKnot (K := K) side) q).2‖ := by
      by_contra hn
      exact hq ⟨tubeInverse (endKnot (K := K) side) q,
        (lt_of_not_ge hn).le, tubeInverse_right_inv _ ht⟩
    have hR := (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).2.2.1 side
    have hBbound := (actualBoundaryModelData nu ell B hB side).2.1
    have hinner := innerRadius_lt_outerRadius (endKnot (K := K) side)
    have hpos := (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1
    rw [(actualBoundaryAngularCutoff_properties G E nu ell B hB).2.2 _
      (by linarith), zero_mul, zero_smul]
    rfl
  · exact actualBoundaryEndAngularMatrix_zero_off_tube G E nu ell B hB side q ht

theorem actualBoundaryEndAngularMatrix_smooth (side : Bool) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) =>
        actualBoundaryEndAngularMatrix G E nu ell B hB side z.proj z.2) := by
  have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) => z.proj) := contMDiff_proj _
  intro z
  by_cases ht : z.proj ∈ puncturedTube (endKnot (K := K) side)
  · have ho : IsOpen {y : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) |
        y.proj ∈ puncturedTube (endKnot (K := K) side)} :=
      (puncturedTube_isOpen _).preimage hp.continuous
    apply ((actualBoundaryTubeAngularMatrix_smooth G E nu ell B hB side z ht).contMDiffAt (ho.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with y hy
    rw [actualBoundaryEndAngularMatrix_eq_tube G E nu ell B hB side y.proj hy]
  · have hc : z.proj ∉ cutoffRegion (endKnot (K := K) side) :=
      fun h => ht (cutoffRegion_subset_puncturedTube _ h)
    have ho : IsOpen {y : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) |
        y.proj ∉ cutoffRegion (endKnot (K := K) side)} :=
      (cutoffRegion_isClosed _).isOpen_compl.preimage hp.continuous
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hc] with y hy
    rw [actualBoundaryEndAngularMatrix_zero_off_cutoff G E nu ell B hB side y.proj hy,
      ContinuousLinearMap.zero_apply]

theorem actualBoundaryEndAngularMatrix_su2 (side : Bool)
    (q : KComp (endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q) :
    actualBoundaryEndAngularMatrix G E nu ell B hB side q v ∈ su2 := by
  by_cases ht : q ∈ puncturedTube (endKnot (K := K) side)
  · rw [actualBoundaryEndAngularMatrix_eq_tube G E nu ell B hB side q ht]
    exact actualBoundarySourceAngularMatrix_su2 G E nu ell B hB _ _
  · rw [actualBoundaryEndAngularMatrix_zero_off_tube G E nu ell B hB side q ht,
      ContinuousLinearMap.zero_apply]
    exact su2.zero_mem

theorem actualBoundaryEndAngularMatrix_nativeTube (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (v : TangentSpace sourceModel x) :
    actualBoundaryEndAngularMatrix G E nu ell B hB side (nativeTubeParam (endKnot (K := K) side) x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeParam (endKnot (K := K) side)) x v) =
      (actualBoundaryAngularCutoff G E nu ell B hB ‖x.1.2‖ *
        sourceAngularForm (x : Source)
          (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v)) • Hgen := by
  rw [actualBoundaryEndAngularMatrix_eq_tube G E nu ell B hB side _
    (nativeTubeParam_mem_puncturedTube _ x), actualBoundaryTubeAngularMatrix,
    manifoldPullback_apply, actualBoundarySourceAngularMatrix_apply,
    nativeTubeInverse_param_differential, tubeInverse_nativeTubeParam]

/-- The actual complement matrix retains every component of the input B,
including outside its normal-form collar. Only the genuine angular term is added. -/
def actualBoundaryRegularizedComplementMatrix (omega : ℝ) (side : Bool) :
    TangentMatrixForm (𝓡 3) (M := KComp (endKnot (K := K) side)) :=
  (B side).val + omega • actualBoundaryEndAngularMatrix G E nu ell B hB side

theorem actualBoundaryRegularizedComplementMatrix_apply (omega : ℝ) (side : Bool)
    (q : KComp (endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q) :
    actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side q v =
      (B side).val q v + omega • actualBoundaryEndAngularMatrix G E nu ell B hB side q v := rfl

theorem actualBoundaryRegularizedComplementMatrix_smooth (omega : ℝ) (side : Bool) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) =>
        actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side z.proj z.2) := by
  have homega : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 3) (KComp (endKnot (K := K) side)) => omega) :=
    contMDiff_const
  exact (B side).property.2.add (homega.smul
    (actualBoundaryEndAngularMatrix_smooth G E nu ell B hB side))

theorem actualBoundaryRegularizedComplementMatrix_su2 (omega : ℝ) (side : Bool)
    (q : KComp (endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q) :
    actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side q v ∈ su2 :=
  su2.add_mem ((B side).property.1 q v)
    (su2.smul_mem omega (actualBoundaryEndAngularMatrix_su2 G E nu ell B hB side q v))

/-- Actual overlap equality with the same full-source smooth extension.
The original hB witness radius and nu*omega=ell relation are unchanged. -/
theorem actualBoundaryRegularizedComplementMatrix_source (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side))
    (hx : ‖x.1.2‖ < actualBoundaryModelRadius nu ell B hB side)
    (v : TangentSpace sourceModel x) :
    actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side
        (nativeTubeParam (endKnot (K := K) side) x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeParam (endKnot (K := K) side)) x v) =
      actualRegularizedSourceMatrix G E nu ell B hB omega side (x : Source)
        (nativeTubeSourceDerivativeEquiv (endKnot (K := K) side) x v) := by
  rw [actualBoundaryRegularizedComplementMatrix_apply,
    actualBoundaryEndAngularMatrix_nativeTube,
    actualRegularizedSourceMatrix_originalB G E nu ell B hB omega hnu hcompat side x hx v]
  change (B side).val _ _ + _ = nativeTubeMatrixPullback _ (B side).val x v + _
  rw [smul_smul]
  congr 1
  congr 1
  ring

/-- The same actual collar identity on every original complement tangent,
expressed in its genuine inverse-tube coordinates. No tangent preimage is an
input: the existing actual inverse differential supplies it. -/
theorem actualBoundaryRegularizedComplementMatrix_inverseTube (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (q : KComp (endKnot (K := K) side))
    (hq : q ∈ puncturedTube (endKnot (K := K) side))
    (hr : ‖(tubeInverse (endKnot (K := K) side) q).2‖ <
      actualBoundaryModelRadius nu ell B hB side)
    (v : TangentSpace (𝓡 3) q) :
    actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side q v =
      actualRegularizedSourceMatrix G E nu ell B hB omega side
        (tubeInverse (endKnot (K := K) side) q)
        (mfderiv (𝓡 3) sourceModel (tubeInverse (endKnot (K := K) side)) q v) := by
  let L := endKnot (K := K) side
  have hex : ∃ x : nativeTubeSourceOpen L,
      nativeTubeParam L x = q ∧ ‖x.val.2‖ < actualBoundaryModelRadius nu ell B hB side := by
    let x : nativeTubeSourceOpen L :=
      ⟨tubeInverse L q, tubeInverse_mem_domain L hq, tubeInverse_normal_ne_zero L hq⟩
    refine ⟨x, ?_, hr⟩
    exact Subtype.ext (tubeInverse_right_inv L hq)
  obtain ⟨x, rfl, hx⟩ := hex
  let a : TangentSpace sourceModel x := (nativeTubeSourceDerivativeEquiv L x).symm
    (mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x) v)
  have ha : mfderiv sourceModel (𝓡 3) (nativeTubeParam L) x a = v := by
    apply (nativeTubeInverseDerivativeEquiv L (nativeTubeParam_mem_puncturedTube L x)).injective
    change mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam L) x a) =
      mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x) v
    rw [nativeTubeInverse_param_differential]
    exact (nativeTubeSourceDerivativeEquiv L x).apply_symm_apply _
  have h := actualBoundaryRegularizedComplementMatrix_source G E nu ell B hB
    hnu omega hcompat side x hx a
  rw [ha] at h
  change actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side
      (nativeTubeParam L x) v =
    actualRegularizedSourceMatrix G E nu ell B hB omega side (x : Source)
      ((nativeTubeSourceDerivativeEquiv L x)
        ((nativeTubeSourceDerivativeEquiv L x).symm
          (mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x) v))) at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [tubeInverse_nativeTubeParam]
  exact h

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndComplementMatrix
end
end NormalEndThreeOwnerExactBody05

section NormalEndThreeOwnerExactBody06

/-!
The actual whole-S3 end matrix for the unchanged input B. The smooth source
matrix is pulled through the existing full (axis-including) tube inverse; the
actual B+omega*angular matrix is pulled through the actual complement inclusion
inverse. Their overlap equality is proved on the original hB witness radius.
The two actual forms then give one globally smooth su(2) matrix on the sphere.
No global end extension or overlap equality is an input assumption.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration ReferenceConnection ManifoldConnections SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalFormConverse
open NativeActualBoundarySmoothEndMatrix NativeActualBoundaryEndComplementMatrix


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndSphereMatrix

attribute [local instance] LieRing.ofAssociativeRing
universe u
local notation "KComp" => KnotHolonomy.Family.KnotComplement.Complement
local notation "KOpen" => KnotHolonomy.Family.KnotComplement.complementOpen

/-- The actual inclusion, with its inverse on the entire actual complement.
Existing sphere avoidance supplies its nonempty domain. -/
def actualComplementHomeomorph (L : Representative) : OpenPartialHomeomorph (KComp L) S3 :=
  (KOpen L).openPartialHomeomorphSubtypeCoe
    (KnotHolonomy.Family.KnotComplement.complement_nonempty L)

theorem actualComplementHomeomorph_right_inv (L : Representative)
    (q : S3) (hq : q ∈ KOpen L) :
    ((actualComplementHomeomorph L).symm q : S3) = q := by
  exact (actualComplementHomeomorph L).right_inv (by simpa [actualComplementHomeomorph] using hq)

theorem actualComplementHomeomorph_left_inv (L : Representative) (q : KComp L) :
    (actualComplementHomeomorph L).symm q.val = q :=
  (actualComplementHomeomorph L).left_inv (by trivial)

theorem actualComplementHomeomorph_inverse_smooth (L : Representative) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (actualComplementHomeomorph L).symm (KOpen L) := by
  intro q hq
  have he : (Subtype.val ∘ (actualComplementHomeomorph L).symm) =ᶠ[𝓝 q] id := by
    filter_upwards [(KOpen L).isOpen.mem_nhds hq] with y hy
    exact actualComplementHomeomorph_right_inv L y hy
  have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (Subtype.val ∘ (actualComplementHomeomorph L).symm) q :=
    contMDiffAt_id.congr_of_eventuallyEq he
  exact ((ContMDiffAt.subtypeVal_comp_iff (KOpen L) _ q).mp h).contMDiffWithinAt

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The unchanged original hB witness radius, as an actual sphere collar. -/
def actualBoundarySphereCollar (side : Bool) : Set S3 :=
  tubeMap (endKnot (K := K) side) '' radialDomain (actualBoundaryModelRadius nu ell B hB side)

theorem actualBoundarySphereCollar_isOpen (side : Bool) :
    IsOpen (actualBoundarySphereCollar nu ell B hB side) := by
  have hrad := (actualBoundaryModelData nu ell B hB side).2.1.trans
    ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _)).le
  have hs : radialDomain (actualBoundaryModelRadius nu ell B hB side) ⊆
      (tubularHomeomorph (endKnot (K := K) side)).source := by
    intro x hx
    exact hx.trans_le hrad
  exact (tubularHomeomorph (endKnot (K := K) side)).isOpen_image_of_subset_source
    (radialDomain_isOpen _) hs

theorem actualBoundarySphereCollar_subset_tube (side : Bool) :
    actualBoundarySphereCollar nu ell B hB side ⊆
      (tubularHomeomorph (endKnot (K := K) side)).target := by
  rintro q ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  exact hx.trans_le ((actualBoundaryModelData nu ell B hB side).2.1.trans
    ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _)).le)

theorem actualBoundarySphereCollar_contains_knot (side : Bool) :
    range (endKnot (K := K) side) ⊆ actualBoundarySphereCollar nu ell B hB side := by
  rintro q ⟨s, rfl⟩
  refine ⟨(s, 0), ?_, tubeMap_zero _ s⟩
  simpa only [radialDomain, Set.mem_setOf_eq, norm_zero] using
    (actualBoundaryModelData nu ell B hB side).1

theorem actualBoundarySphereCollar_inverse_radius (side : Bool) (q : S3)
    (hq : q ∈ actualBoundarySphereCollar nu ell B hB side) :
    ‖((tubularHomeomorph (endKnot (K := K) side)).symm q).2‖ <
      actualBoundaryModelRadius nu ell B hB side := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hs : x ∈ (tubularHomeomorph (endKnot (K := K) side)).source :=
    hx.trans_le ((actualBoundaryModelData nu ell B hB side).2.1.trans
      ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _)).le)
  rw [← tubularHomeomorph_apply, (tubularHomeomorph _).left_inv hs]
  exact hx

def actualBoundarySphereTubeMatrix (omega : ℝ) (side : Bool) :
    TangentMatrixForm (𝓡 3) (M := S3) :=
  manifoldPullback (𝓡 3) sourceModel
    (actualRegularizedSourceMatrix G E nu ell B hB omega side)
    (tubularHomeomorph (endKnot (K := K) side)).symm

theorem actualBoundarySphereTubeMatrix_smooth (omega : ℝ) (side : Bool) :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) S3 =>
        actualBoundarySphereTubeMatrix G E nu ell B hB omega side z.proj z.2)
      {z | z.proj ∈ (tubularHomeomorph (endKnot (K := K) side)).target} := by
  apply manifoldPullback_contMDiffOn (𝓡 3) sourceModel
    (actualRegularizedSourceMatrix G E nu ell B hB omega side)
    (tubularHomeomorph (endKnot (K := K) side)).symm
    (t := Set.univ) (tubularHomeomorph _).open_target
    (tubularHomeomorph_contMDiffOn_symm _) (fun _ _ => Set.mem_univ _)
  simpa only [Set.mem_univ, Set.setOf_true] using
    (actualRegularizedSourceMatrix_smooth G E nu ell B hB omega side).contMDiffOn

def actualBoundarySphereComplementMatrix (omega : ℝ) (side : Bool) :
    TangentMatrixForm (𝓡 3) (M := S3) :=
  manifoldPullback (𝓡 3) (𝓡 3)
    (actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side)
    (actualComplementHomeomorph (endKnot (K := K) side)).symm

theorem actualBoundarySphereComplementMatrix_smooth (omega : ℝ) (side : Bool) :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) S3 =>
        actualBoundarySphereComplementMatrix G E nu ell B hB omega side z.proj z.2)
      {z | z.proj ∈ KOpen (endKnot (K := K) side)} := by
  apply manifoldPullback_contMDiffOn (𝓡 3) (𝓡 3)
    (actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side)
    (actualComplementHomeomorph (endKnot (K := K) side)).symm
    (t := Set.univ) (KOpen _).isOpen
    (actualComplementHomeomorph_inverse_smooth _) (fun _ _ => Set.mem_univ _)
  simpa only [Set.mem_univ, Set.setOf_true] using
    (actualBoundaryRegularizedComplementMatrix_smooth G E nu ell B hB omega side).contMDiffOn

/-- Actual tensor equality on the genuine overlap. Both tangent maps are the
derivatives of the original inverse maps, with their chain rule proved here. -/
theorem actualBoundarySphereMatrix_overlap (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) (q : S3)
    (hq : q ∈ actualBoundarySphereCollar nu ell B hB side)
    (hc : q ∈ KOpen (endKnot (K := K) side)) :
    actualBoundarySphereComplementMatrix G E nu ell B hB omega side q =
      actualBoundarySphereTubeMatrix G E nu ell B hB omega side q := by
  let L := endKnot (K := K) side
  let c := (actualComplementHomeomorph L).symm q
  have hcv : c.val = q := actualComplementHomeomorph_right_inv L q hc
  have ht : c ∈ puncturedTube L := by
    change c.val ∈ (tubularHomeomorph L).target
    rw [hcv]
    exact actualBoundarySphereCollar_subset_tube nu ell B hB side hq
  have hr : ‖(tubeInverse L c).2‖ < actualBoundaryModelRadius nu ell B hB side := by
    change ‖((tubularHomeomorph L).symm c.val).2‖ < _
    rw [hcv]
    exact actualBoundarySphereCollar_inverse_radius nu ell B hB side q hq
  have hci := ((actualComplementHomeomorph_inverse_smooth L q hc).contMDiffAt
    ((KOpen L).isOpen.mem_nhds hc)).mdifferentiableAt (by simp)
  have hti := (tubeInverse_contMDiffAt L ht).mdifferentiableAt (by simp)
  have he : tubeInverse L ∘ (actualComplementHomeomorph L).symm =ᶠ[𝓝 q]
      (tubularHomeomorph L).symm := by
    filter_upwards [(KOpen L).isOpen.mem_nhds hc] with y hy
    change (tubularHomeomorph L).symm ((actualComplementHomeomorph L).symm y).val = _
    rw [actualComplementHomeomorph_right_inv L y hy]
  have hd := mfderiv_comp q hti hci
  rw [he.mfderiv_eq] at hd
  apply ContinuousLinearMap.ext
  intro v
  change actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side c
      (mfderiv (𝓡 3) (𝓡 3) (actualComplementHomeomorph L).symm q v) =
    actualRegularizedSourceMatrix G E nu ell B hB omega side ((tubularHomeomorph L).symm q)
      (mfderiv (𝓡 3) sourceModel (tubularHomeomorph L).symm q v)
  rw [actualBoundaryRegularizedComplementMatrix_inverseTube G E nu ell B hB
    hnu omega hcompat side c ht hr]
  have hpoint : tubeInverse L c = (tubularHomeomorph L).symm q := by
    change (tubularHomeomorph L).symm c.val = _
    rw [hcv]
  rw [hpoint]
  congr 1
  exact (congrArg (fun a => a v) hd).symm

/-- One actual matrix on the entire original S3. The smaller collar is used
only to select between the two already equal actual tensors. -/
def actualBoundarySphereMatrix (omega : ℝ) (side : Bool) :
    TangentMatrixForm (𝓡 3) (M := S3) := by
  classical
  exact fun q => if q ∈ actualBoundarySphereCollar nu ell B hB side then
    actualBoundarySphereTubeMatrix G E nu ell B hB omega side q else
    actualBoundarySphereComplementMatrix G E nu ell B hB omega side q

theorem actualBoundarySphereMatrix_eq_tube (omega : ℝ) (side : Bool) (q : S3)
    (hq : q ∈ actualBoundarySphereCollar nu ell B hB side) :
    actualBoundarySphereMatrix G E nu ell B hB omega side q =
      actualBoundarySphereTubeMatrix G E nu ell B hB omega side q := by
  simp only [actualBoundarySphereMatrix, if_pos hq]

theorem actualBoundarySphereMatrix_eq_complement (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) (q : S3)
    (hc : q ∈ KOpen (endKnot (K := K) side)) :
    actualBoundarySphereMatrix G E nu ell B hB omega side q =
      actualBoundarySphereComplementMatrix G E nu ell B hB omega side q := by
  by_cases hq : q ∈ actualBoundarySphereCollar nu ell B hB side
  · rw [actualBoundarySphereMatrix_eq_tube G E nu ell B hB omega side q hq]
    exact (actualBoundarySphereMatrix_overlap G E nu ell B hB hnu omega hcompat side q hq hc).symm
  · simp only [actualBoundarySphereMatrix, if_neg hq]

theorem actualBoundarySphereMatrix_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) S3 =>
        actualBoundarySphereMatrix G E nu ell B hB omega side z.proj z.2) := by
  have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) S3 => z.proj) := contMDiff_proj _
  intro z
  by_cases hq : z.proj ∈ actualBoundarySphereCollar nu ell B hB side
  · have ht := actualBoundarySphereCollar_subset_tube nu ell B hB side hq
    have hot : IsOpen {y : TangentBundle (𝓡 3) S3 |
        y.proj ∈ (tubularHomeomorph (endKnot (K := K) side)).target} :=
      (tubularHomeomorph _).open_target.preimage hp.continuous
    have hoc : IsOpen {y : TangentBundle (𝓡 3) S3 |
        y.proj ∈ actualBoundarySphereCollar nu ell B hB side} :=
      (actualBoundarySphereCollar_isOpen nu ell B hB side).preimage hp.continuous
    apply ((actualBoundarySphereTubeMatrix_smooth G E nu ell B hB omega side z ht).contMDiffAt
      (hot.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [hoc.mem_nhds hq] with y hy
    rw [actualBoundarySphereMatrix_eq_tube G E nu ell B hB omega side y.proj hy]
  · have hc : z.proj ∈ KOpen (endKnot (K := K) side) := by
      intro hk
      exact hq (actualBoundarySphereCollar_contains_knot nu ell B hB side hk)
    have hoc : IsOpen {y : TangentBundle (𝓡 3) S3 |
        y.proj ∈ KOpen (endKnot (K := K) side)} := (KOpen _).isOpen.preimage hp.continuous
    apply ((actualBoundarySphereComplementMatrix_smooth G E nu ell B hB omega side z hc).contMDiffAt
      (hoc.mem_nhds hc)).congr_of_eventuallyEq
    filter_upwards [hoc.mem_nhds hc] with y hy
    rw [actualBoundarySphereMatrix_eq_complement G E nu ell B hB hnu omega hcompat side y.proj hy]

theorem actualBoundarySphereMatrix_su2 (omega : ℝ) (side : Bool) (q : S3)
    (v : TangentSpace (𝓡 3) q) :
    actualBoundarySphereMatrix G E nu ell B hB omega side q v ∈ su2 := by
  classical
  unfold actualBoundarySphereMatrix
  split_ifs
  · exact actualRegularizedSourceMatrix_su2 G E nu ell B hB omega side _ _
  · exact actualBoundaryRegularizedComplementMatrix_su2 G E nu ell B hB omega side _ _

/-- Literal restriction to every tangent of the original complement. The
input B is unchanged even away from the collar. -/
theorem actualBoundarySphereMatrix_restrict (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (q : KComp (endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q) :
    actualBoundarySphereMatrix G E nu ell B hB omega side q.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KComp (endKnot (K := K) side) → S3) q v) =
      actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side q v := by
  let L := endKnot (K := K) side
  rw [actualBoundarySphereMatrix_eq_complement G E nu ell B hB hnu omega hcompat side
    q.val q.property, actualBoundarySphereComplementMatrix, manifoldPullback_apply]
  have hi := ((actualComplementHomeomorph_inverse_smooth L q.val q.property).contMDiffAt
    ((KOpen L).isOpen.mem_nhds q.property)).mdifferentiableAt (by simp)
  have hc := (contMDiff_subtype_val (I := 𝓡 3) (U := KOpen L) (n := ∞)).mdifferentiable (by simp)
  have he : (actualComplementHomeomorph L).symm ∘ (Subtype.val : KComp L → S3) = id :=
    funext (actualComplementHomeomorph_left_inv L)
  have hd := congrArg (fun f : KComp L → KComp L => mfderiv (𝓡 3) (𝓡 3) f q v) he
  rw [mfderiv_comp q hi (hc q), mfderiv_id] at hd
  change (mfderiv (𝓡 3) (𝓡 3) (actualComplementHomeomorph L).symm q.val)
      ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KComp L → S3) q) v) = v at hd
  rw [actualComplementHomeomorph_left_inv]
  exact congrArg (actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side q) hd

/-- The whole collar, INCLUDING its normal axis, commutes with the literal
first projection. This is the correction property used on the SAME N_B. -/
theorem actualBoundarySphereMatrix_firstProjection (omega : ℝ) (side : Bool) (q : S3)
    (hq : q ∈ actualBoundarySphereCollar nu ell B hB side)
    (v : TangentSpace (𝓡 3) q) (w : SU2Model) :
    ASDNormalConventions.matrixOnVector
        (actualBoundarySphereMatrix G E nu ell B hB omega side q v)
        (w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      (ASDNormalConventions.matrixOnVector
        (actualBoundarySphereMatrix G E nu ell B hB omega side q v) w) 0 •
          EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  rw [actualBoundarySphereMatrix_eq_tube G E nu ell B hB omega side q hq]
  exact actualRegularizedSourceMatrix_firstProjection G E nu ell B hB omega side _ _ w

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndSphereMatrix
end
end NormalEndThreeOwnerExactBody06

section NormalEndThreeOwnerExactBody07

/-!
Literal zero extension of sections of the original open complement, and actual
smooth ambient sections with the same local germ at every complement point.
The zero extension is only claimed smooth on the open complement. Its global
smooth replacement is constructed using an actual smooth bump. This supplies
the section quantifiers needed when restricting a genuine ambient connection.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors


namespace KnotHolonomy.ContractRevision20261026.NativeOpenSectionExtension

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (B : NativeSU2Bundle.{u} M)
variable (U : TopologicalSpace.Opens M)
local notation "V" => ((Subtype.val : U → M) *ᵖ B.Fiber)

local instance openFiberBundle : FiberBundle SU2Model V :=
  FiberBundle.pullback (F := SU2Model) (E := B.Fiber)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))

local instance openRealVectorBundle : VectorBundle ℝ SU2Model V :=
  VectorBundle.pullback (𝕜 := ℝ) (F := SU2Model) (E := B.Fiber)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))

local instance openSmoothVectorBundle : ContMDiffVectorBundle ∞ SU2Model V (𝓡 4) :=
  ContMDiffVectorBundle.pullback SU2Model B.Fiber (𝓡 4)
    (⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)⟩ :
      ContMDiffMap (𝓡 4) (𝓡 4) U M ∞)

def zeroExtension (s : (x : U) → B.Fiber x.val) (y : M) : B.Fiber y := by
  classical
  exact if hy : y ∈ U then s ⟨y, hy⟩ else 0

theorem zeroExtension_apply (s : (x : U) → B.Fiber x.val) (x : U) :
    zeroExtension B U s x.val = s x := by
  simp only [zeroExtension, dif_pos x.property]

theorem zeroExtension_add (s t : (x : U) → B.Fiber x.val) :
    zeroExtension B U (fun x => s x + t x) =
      zeroExtension B U s + zeroExtension B U t := by
  funext y
  by_cases hy : y ∈ U
  · simp only [zeroExtension, dif_pos hy, Pi.add_apply]
  · simp only [zeroExtension, dif_neg hy, Pi.add_apply, add_zero]

/-- Smoothness in the genuine pullback bundle supplies smoothness into the
original ambient total space, retaining the actual inclusion as base map. -/
theorem sectionLift_contMDiffAt (s : (x : U) → B.Fiber x.val) (x : U)
    (hs : ContMDiffAt (𝓡 4) IF ∞
      (fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V)) x) :
    ContMDiffAt (𝓡 4) IF ∞
      (fun y : U => (⟨y.val, s y⟩ : TotalSpace SU2Model B.Fiber)) x := by
  let e := trivializationAt SU2Model B.Fiber x.val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hx : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := ((ep.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V))
    (x₀ := x) (ep.mem_source.mpr hx)).mp hs).2
  apply (e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun y : U => (⟨y.val, s y⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := x) (e.mem_source.mpr hx)).mpr
  exact ⟨(contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).contMDiffAt, hc⟩

/-- The corresponding pointwise differentiability statement is needed by the
native CovariantDerivative axioms, which quantify over locally differentiable
sections rather than only globally smooth sections. -/
theorem sectionLift_mdifferentiableAt (s : (x : U) → B.Fiber x.val) (x : U)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V)) x) :
    MDifferentiableAt (𝓡 4) IF
      (fun y : U => (⟨y.val, s y⟩ : TotalSpace SU2Model B.Fiber)) x := by
  let e := trivializationAt SU2Model B.Fiber x.val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hx : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := (ep.mdifferentiableAt_section_iff (𝓡 4) s hx).mp hs
  apply (e.mdifferentiableAt_totalSpace_iff (𝓡 4)
    (fun y : U => (⟨y.val, s y⟩ : TotalSpace SU2Model B.Fiber))
    (e.mem_source.mpr hx)).mpr
  exact ⟨((contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).contMDiffAt.mdifferentiableAt
    (by simp)), hc⟩

theorem zeroExtension_contMDiffOn (s : (x : U) → B.Fiber x.val)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V))) :
    ContMDiffOn (𝓡 4) IF ∞
      (fun y : M => (⟨y, zeroExtension B U s y⟩ : TotalSpace SU2Model B.Fiber)) U := by
  intro y hy
  let x : U := ⟨y, hy⟩
  have h := sectionLift_contMDiffAt B U s x (hs x)
  have h' : ContMDiffAt (𝓡 4) IF ∞
      (fun z : U => (⟨z.val, zeroExtension B U s z.val⟩ : TotalSpace SU2Model B.Fiber)) x := by
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun z =>
      congrArg (fun w : B.Fiber z.val => (⟨z.val, w⟩ : TotalSpace SU2Model B.Fiber))
        (zeroExtension_apply B U s z))
  exact ((contMDiffAt_subtype_iff (U := U) (x := x)).mp h').contMDiffWithinAt

theorem zeroExtension_mdifferentiableAt (s : (x : U) → B.Fiber x.val) (x : U)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V)) x) :
    MDifferentiableAt (𝓡 4) IF
      (fun y : M => (⟨y, zeroExtension B U s y⟩ : TotalSpace SU2Model B.Fiber)) x.val := by
  have h := sectionLift_mdifferentiableAt B U s x hs
  have h' : MDifferentiableAt (𝓡 4) IF
      (fun z : U => (⟨z.val, zeroExtension B U s z.val⟩ : TotalSpace SU2Model B.Fiber)) x := by
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun z =>
      congrArg (fun w : B.Fiber z.val => (⟨z.val, w⟩ : TotalSpace SU2Model B.Fiber))
        (zeroExtension_apply B U s z))
  exact ((differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ _).symm).mp h'

/-- An actual globally smooth section with the same germ, for every local
section on the actual open U.  The only cutoff used here is a genuine smooth
bump in U, and its existence is proved from the actual ambient topology. -/
theorem exists_global_smooth_germ [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (s : (x : U) → B.Fiber x.val)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V))) (x : U) :
    ∃ t : (y : M) → B.Fiber y,
      ContMDiff (𝓡 4) IF ∞
        (fun y => (⟨y, t y⟩ : TotalSpace SU2Model B.Fiber)) ∧
      ∀ᶠ y in 𝓝 x.val, t y = zeroExtension B U s y := by
  have hd : Disjoint (U : Set M)ᶜ ({x.val} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    have heq : y = x.val := Set.mem_singleton_iff.mp hyx
    subst y
    exact hy x.property
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      U.isOpen.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  let t (y : M) : B.Fiber y := b y • zeroExtension B U s y
  have ht : ContMDiff (𝓡 4) IF ∞
      (fun y => (⟨y, t y⟩ : TotalSpace SU2Model B.Fiber)) :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn
      U.isOpen hbsupp (zeroExtension_contMDiffOn B U s hs)
  refine ⟨t, ht, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x.val, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x.val))
  filter_upwards [hone] with y hy
  dsimp only [t]
  rw [hy, one_smul]

end KnotHolonomy.ContractRevision20261026.NativeOpenSectionExtension

namespace KnotHolonomy.ContractRevision20261026.NativeActualComplementSectionExtension

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

def actualComplementZeroExtension (s : ASDConfiguration.Section E) :
    (y : Ambient d) → E.AmbientFiber y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact NativeOpenSectionExtension.zeroExtension E.bundle G.complementOpen s

theorem actualComplementZeroExtension_apply (s : ASDConfiguration.Section E)
    (q : Complement G) : actualComplementZeroExtension G E s q.val = s q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact NativeOpenSectionExtension.zeroExtension_apply E.bundle G.complementOpen s q

/-- The original arbitrary E and every original smooth complement section have
an actual smooth ambient germ at every original complement point. No extension
or matching-germ assumption is introduced. -/
theorem actualComplementSection_exists_smoothAmbient_germ
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : Complement G) :
    ∃ t : (y : Ambient d) → E.AmbientFiber y,
      ASDReference.SmoothAmbientSection E t ∧
      ∀ᶠ y in 𝓝 q.val, t y = actualComplementZeroExtension G E s y := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact NativeOpenSectionExtension.exists_global_smooth_germ E.bundle G.complementOpen s hs q

end KnotHolonomy.ContractRevision20261026.NativeActualComplementSectionExtension
end
end NormalEndThreeOwnerExactBody07

section NormalEndThreeOwnerExactBody08

/-!
Actual coefficient identities for the SAME eta_B and the SAME original input B.
They cover both entire positive ends, every spatial point and every original
end tangent. The whole normal-axis collar identity is separately retained to
preserve the same reduction after the ambient end correction.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration ReferenceConnection ManifoldConnections SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeCanonicalEndMetricTransport
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryAngularEnd
open NativeActualBoundaryEndSupport NativeActualBoundaryEndComplementMatrix
open NativeActualBoundaryEndSphereMatrix


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndCoefficient

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
local notation "Hgen" => KnotHolonomy.Analysis.SU2AngularConnection.H

/-- The actual original eta, on every original positive-end tangent, agrees
with the actual full-complement angular matrix. Tube membership is proved or
its actual zero-support theorem is used; no spatial domain is omitted. -/
theorem actualBoundaryEndAngularMatrix_eq_actualEta (side : Bool)
    (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    ∀ v : TangentSpace ambientEndModel p,
      actualBoundaryEndAngularMatrix G E nu ell B hB side
          (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v) =
        actualBoundaryCutoffAngularForm G E nu ell B hB (endPoint G side p hp)
          (endVector G side p hp v) • Hgen := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  by_cases ht : endBoundaryPoint G side p hp ∈ puncturedTube (endKnot (K := K) side)
  · have hex : ∃ x : nativeTubeSourceOpen (endKnot (K := K) side),
        tubeMap (endKnot (K := K) side) x.val = p.1 := by
      let q := endBoundaryPoint G side p hp
      exact ⟨⟨tubeInverse (endKnot (K := K) side) q,
        tubeInverse_mem_domain _ ht, tubeInverse_normal_ne_zero _ ht⟩,
          tubeInverse_right_inv _ ht⟩
    obtain ⟨x, hx⟩ := hex
    rcases p with ⟨p, t⟩
    dsimp only at hx
    subst p
    rw [actualBoundaryEndAngularMatrix_eq_tube G E nu ell B hB side _ ht,
      actualBoundaryTubeAngularMatrix, manifoldPullback_apply,
      actualBoundarySourceAngularMatrix_apply,
      actualBoundaryAngularForm_originalEndTube G E nu ell B hB side x t hp v]
    have hq : endBoundaryPoint G side (tubeMap (endKnot (K := K) side) x.val, t) hp =
        nativeTubeParam (endKnot (K := K) side) x := Subtype.ext rfl
    have hinv : tubeInverse (endKnot (K := K) side)
        (endBoundaryPoint G side (tubeMap (endKnot (K := K) side) x.val, t) hp) = x.val := by
      rw [hq, tubeInverse_nativeTubeParam]
    rw [hinv]
  · rw [actualBoundaryEndAngularMatrix_zero_off_tube G E nu ell B hB side _ ht,
      ContinuousLinearMap.zero_apply,
      actualBoundaryCutoffAngularForm_originalPositiveEnd_zero_off_tube
        G E nu ell B hB side p hp ht,
      ContinuousLinearMap.zero_apply, zero_smul]

theorem actualBoundaryRegularizedComplementMatrix_eq_actualEta (omega : ℝ) (side : Bool)
    (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    ∀ v : TangentSpace ambientEndModel p,
      actualBoundaryRegularizedComplementMatrix G E nu ell B hB omega side
          (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v) =
        (B side).val (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v) +
        (omega * actualBoundaryCutoffAngularForm G E nu ell B hB (endPoint G side p hp)
          (endVector G side p hp v)) • Hgen := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [actualBoundaryRegularizedComplementMatrix_apply,
    actualBoundaryEndAngularMatrix_eq_actualEta G E nu ell B hB side p hp v,
    smul_smul]

theorem actualBoundarySphereMatrix_eq_actualEta (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    ∀ v : TangentSpace ambientEndModel p,
      actualBoundarySphereMatrix G E nu ell B hB omega side p.1 v.1 =
        (B side).val (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v) +
        (omega * actualBoundaryCutoffAngularForm G E nu ell B hB (endPoint G side p hp)
          (endVector G side p hp v)) • Hgen := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  have h := actualBoundarySphereMatrix_restrict G E nu ell B hB hnu omega hcompat side
    (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)
  rw [actualBoundaryRegularizedComplementMatrix_eq_actualEta G E nu ell B hB omega side p hp v] at h
  have hi : mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) → S3)
      (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v) = v.1 := by
    have he : (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (endKnot (K := K) side) → UnitS3) (endBoundaryPoint G side p hp)).inverse v.1 =
        endSpatialVector G side p hp v := rfl
    exact ((knotInclusion_mfderiv_isInvertible (endKnot (K := K) side)
      (endBoundaryPoint G side p hp)).inverse_apply_eq.mp he).symm
  rw [hi] at h
  exact h

/-- Projection commutation on the SAME N_B over both ENTIRE closed ends,
including normal-axis points and time zero. -/
theorem actualBoundarySphereMatrix_wholeEnd_firstProjection (omega : ℝ) (side : Bool)
    (p : UnitS3) (t : EndTime)
    (hq : originalEndWithZero d side (p, t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB)
    (v : TangentSpace (𝓡 3) p) (w : SU2Model) :
    ASDNormalConventions.matrixOnVector
        (actualBoundarySphereMatrix G E nu ell B hB omega side p v)
        (w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      (ASDNormalConventions.matrixOnVector
        (actualBoundarySphereMatrix G E nu ell B hB omega side p v) w) 0 •
          EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  obtain ⟨z, hz, hzp⟩ :=
    actualBoundaryNormalNeighborhood_originalEnd_coordinates G E nu ell B hB side p t hq
  exact actualBoundarySphereMatrix_firstProjection G E nu ell B hB omega side p
    ⟨z, hz, hzp⟩ v w

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndCoefficient
end
end NormalEndThreeOwnerExactBody08

section NormalEndThreeOwnerExactBody09

/-!
Actual restriction of the original ambient connection to every section of the
original open complement. The derivative acts on the literal zero extension
and the actual inclusion tangent. Pointwise native connection laws are proved
for locally differentiable sections. Global smoothness is proved using actual
ambient smooth germs, rather than assuming global extensions of local sections.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261027


namespace KnotHolonomy.ContractRevision20261026.NativeOpenConnectionRestriction

open NativeOpenSectionExtension
attribute [local instance] NativeOpenSectionExtension.openFiberBundle
  NativeOpenSectionExtension.openRealVectorBundle NativeOpenSectionExtension.openSmoothVectorBundle

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "IH" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (B : NativeSU2Bundle.{u} M)
variable (U : TopologicalSpace.Opens M)
local notation "V" => ((Subtype.val : U → M) *ᵖ B.Fiber)

local instance (x : U) : NormedAddCommGroup (V x) := B.normedFiber x.val
local instance (x : U) : NormedSpace ℝ (V x) := B.realNormedFiber x.val

def scalarExtension (g : U → ℝ) (y : M) : ℝ := by
  classical
  exact if hy : y ∈ U then g ⟨y, hy⟩ else 0

theorem scalarExtension_apply (g : U → ℝ) (x : U) : scalarExtension U g x.val = g x := by
  simp only [scalarExtension, dif_pos x.property]

theorem scalarExtension_mdifferentiableAt (g : U → ℝ) (x : U)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g x) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (scalarExtension U g) x.val := by
  have h' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ)
      (fun z : U => scalarExtension U g z.val) x := by
    simpa only [scalarExtension_apply] using hg
  exact ((differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ _).symm).mp h'

theorem scalarExtension_derivative (g : U → ℝ) (x : U)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g x) (v : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (scalarExtension U g) x.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) x v) =
      mvfderiv (𝓡 4) g x v := by
  have he : scalarExtension U g ∘ (Subtype.val : U → M) = g :=
    funext (scalarExtension_apply U g)
  have hinc := (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).mdifferentiable (by simp)
  have hd := congrArg (fun f : U → ℝ => mvfderiv (𝓡 4) f x v) he
  rw [mvfderiv_comp x (scalarExtension_mdifferentiableAt U g x hg) (hinc x)] at hd
  exact hd

theorem zeroExtension_smul (g : U → ℝ) (s : (x : U) → B.Fiber x.val) :
    zeroExtension B U (g • s) = scalarExtension U g • zeroExtension B U s := by
  funext y
  change zeroExtension B U (fun x => g x • s x) y =
    scalarExtension U g y • zeroExtension B U s y
  by_cases hy : y ∈ U
  · simp only [zeroExtension, scalarExtension, dif_pos hy]
  · simp only [zeroExtension, scalarExtension, dif_neg hy, zero_smul]

/-- The actual restriction, on all sections and all actual inclusion tangents. -/
def connection (A : CovariantDerivative (𝓡 4) SU2Model B.Fiber) :
    CovariantDerivative (𝓡 4) SU2Model V where
  toFun s x := (A (zeroExtension B U s) x.val).comp
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro s t x hs ht hx
      change (A (zeroExtension B U (s + t)) x.val).comp _ = _
      erw [zeroExtension_add, A.isCovariantDerivativeOnUniv.add
        (zeroExtension_mdifferentiableAt B U s x hs)
        (zeroExtension_mdifferentiableAt B U t x ht)]
      ext v
      rfl
    leibniz := by
      intro s g x hs hg hx
      change (A (zeroExtension B U (g • s)) x.val).comp _ = _
      rw [zeroExtension_smul, A.isCovariantDerivativeOnUniv.leibniz
        (zeroExtension_mdifferentiableAt B U s x hs)
        (scalarExtension_mdifferentiableAt U g x hg)]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        scalarExtension_apply, zeroExtension_apply,
        scalarExtension_derivative U g x hg]
      rfl
  }

theorem connection_apply (A : CovariantDerivative (𝓡 4) SU2Model B.Fiber)
    (s : (x : U) → B.Fiber x.val) (x : U) (v : TangentSpace (𝓡 4) x) :
    connection B U A s x v =
      A (zeroExtension B U s) x.val (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) x v) := rfl

/-- A genuinely smooth ambient-fiber evaluation over the actual inclusion is
smooth in the actual pullback total space as well. -/
theorem pullbackEvaluation_contMDiffAt
    (a : (z : TangentBundle (𝓡 4) U) → B.Fiber z.proj.val)
    (z : TangentBundle (𝓡 4) U)
    (ha : ContMDiffAt (𝓡 4).tangent IF ∞
      (fun y : TangentBundle (𝓡 4) U => (⟨y.proj.val, a y⟩ : TotalSpace SU2Model B.Fiber)) z) :
    ContMDiffAt (𝓡 4).tangent IF ∞
      (fun y : TangentBundle (𝓡 4) U => (⟨y.proj, a y⟩ : TotalSpace SU2Model V)) z := by
  let e := trivializationAt SU2Model B.Fiber z.proj.val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hx : z.proj.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := ((e.contMDiffAt_iff (IM := (𝓡 4).tangent) (IB := 𝓡 4) (n := ∞)
    (f := fun y : TangentBundle (𝓡 4) U => (⟨y.proj.val, a y⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := z) (e.mem_source.mpr hx)).mp ha).2
  apply (ep.contMDiffAt_iff (IM := (𝓡 4).tangent) (IB := 𝓡 4) (n := ∞)
    (f := fun y : TangentBundle (𝓡 4) U => (⟨y.proj, a y⟩ : TotalSpace SU2Model V))
    (x₀ := z) (ep.mem_source.mpr hx)).mpr
  exact ⟨(contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt, hc⟩

/-- Smoothness uses the actual bump-produced global ambient germ at every
point. It covers every smooth section of U; no global extension is assumed. -/
theorem connection_smooth [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (A : CovariantDerivative (𝓡 4) SU2Model B.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) :
    CovariantDerivative.ContMDiffCovariantDerivative (connection B U A) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro s hs
  have hs' : ContMDiff (𝓡 4) IF ∞
      (fun y : U => (⟨y, s y⟩ : TotalSpace SU2Model V)) := by simpa [contMDiffOn_univ] using hs
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    Set.univ isOpen_univ (connection B U A s)
  intro z hz
  obtain ⟨t, ht, he⟩ := exists_global_smooth_germ B U s hs' z.proj
  have hAt : ContMDiff (𝓡 4) IH ∞
      (fun y => (⟨y, A t y⟩ : TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun y => TangentSpace (𝓡 4) y →L[ℝ] B.Fiber y))) := by
    simpa [contMDiffOn_univ] using hA.contMDiff.contMDiff ht.contMDiffOn
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun y : TangentBundle (𝓡 4) U => y.proj) := contMDiff_proj _
  have hi := contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)
  have hb := hi.comp hp
  have hev := (hAt.comp hb).clm_bundle_apply (hi.contMDiff_tangentMap (m := ∞) (by simp))
  have hpb := pullbackEvaluation_contMDiffAt B U
    (fun y => A t y.proj.val
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) y.proj y.2)) z (hev z)
  apply ContMDiffAt.contMDiffWithinAt
  apply hpb.congr_of_eventuallyEq
  filter_upwards [hb.continuous.continuousAt he.eventually_nhds] with y hy
  apply congrArg (fun w : V y.proj => TotalSpace.mk' (E := V) SU2Model y.proj w)
  change connection B U A s y.proj y.2 =
    A t y.proj.val (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) y.proj y.2)
  erw [connection_apply]
  have hy' : ∀ᶠ x in 𝓝 y.proj.val, t x = zeroExtension B U s x := hy
  have hcov := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (zeroExtension_mdifferentiableAt B U s y.proj
      ((hs' y.proj).mdifferentiableAt (by simp)))
    ((ht y.proj.val).mdifferentiableAt (by simp)) Filter.univ_mem (Filter.Eventually.mono hy' (fun _ h => h.symm))
  exact congrArg (fun f => f
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) y.proj y.2)) hcov

end KnotHolonomy.ContractRevision20261026.NativeOpenConnectionRestriction

namespace KnotHolonomy.ContractRevision20261026.NativeActualComplementConnectionRestriction

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

def actualComplementConnection (Abar : ASDReference.AmbientConnection E) : E.NativeConnection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact NativeOpenConnectionRestriction.connection E.bundle G.complementOpen Abar

theorem actualComplementConnection_apply (Abar : ASDReference.AmbientConnection E)
    (s : ASDConfiguration.Section E) (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualComplementConnection G E Abar s q v =
        Abar (NativeActualComplementSectionExtension.actualComplementZeroExtension G E s)
          q.val (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rfl

theorem actualComplementConnection_smooth (Abar : ASDReference.AmbientConnection E)
    (hAbar : letI := G.ambientCharts; letI := G.ambientManifold
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    CovariantDerivative.ContMDiffCovariantDerivative (actualComplementConnection G E Abar) ∞ := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact NativeOpenConnectionRestriction.connection_smooth E.bundle G.complementOpen Abar hAbar

end KnotHolonomy.ContractRevision20261026.NativeActualComplementConnectionRestriction
end
end NormalEndThreeOwnerExactBody09

section NormalEndThreeOwnerExactBody10

/-!
The literal defining matrix action on the original Euclidean SU2Model, in its
original norm. The real continuous bilinear map, complex linearity, actual
skew-Hermitian identity and actual determinant trace identity are proved from
matrix multiplication. These are the algebraic coefficients for the actual
ambient end correction and the actual singular complement correction.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors ASDNormalConventions
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility


namespace KnotHolonomy.ContractRevision20261026.NativeActualFundamentalMatrixAction

attribute [local instance] LieRing.ofAssociativeRing

def actualMatrixAction : Matrix2 →L[ℝ] SU2Model →L[ℝ] SU2Model :=
  LinearMap.toContinuousLinearMap {
    toFun M := LinearMap.toContinuousLinearMap {
      toFun v := matrixOnVector M v
      map_add' v w := by
        apply PiLp.ext
        intro i
        simp [matrixOnVector, mul_add, Finset.sum_add_distrib]
      map_smul' r v := by
        apply PiLp.ext
        intro i
        simp [matrixOnVector, Fin.sum_univ_two, Complex.real_smul]
        ring }
    map_add' M N := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      simp [matrixOnVector, add_mul, Finset.sum_add_distrib]
    map_smul' r M := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      simp [matrixOnVector, Fin.sum_univ_two, Complex.real_smul]
      ring }

theorem actualMatrixAction_apply (M : Matrix2) (v : SU2Model) :
    actualMatrixAction M v = matrixOnVector M v := rfl

theorem actualMatrixAction_complex_smul (M : Matrix2) (z : ℂ) (v : SU2Model) :
    actualMatrixAction M (z • v) = z • actualMatrixAction M v := by
  apply PiLp.ext
  intro i
  simp [actualMatrixAction_apply, matrixOnVector, Fin.sum_univ_two]
  ring

theorem actualMatrixAction_contDiff :
    ContDiff ℝ ∞ (fun p : Matrix2 × SU2Model => actualMatrixAction p.1 p.2) :=
  (actualMatrixAction.contDiff.comp contDiff_fst).clm_apply contDiff_snd

/-- The original diagonal generator is exactly i(2P-Id), with the original
first-coordinate projection. This fixes the singular correction convention. -/
theorem actualMatrixAction_generator (v : SU2Model) :
    actualMatrixAction H v =
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [actualMatrixAction_apply, matrixOnVector, H, Fin.sum_univ_two] <;> ring

/-- The exact infinitesimal Hermitian identity on the original model. -/
theorem actualMatrixAction_hermitian (M : Matrix2) (hM : M ∈ su2) (v w : SU2Model) :
    inner ℂ (actualMatrixAction M v) w + inner ℂ v (actualMatrixAction M w) = 0 := by
  have he := coordinateMatrix_matrixCoordinates (⟨M, hM⟩ : su2)
  change coordinateMatrix (matrixCoordinates M) = M at he
  rw [← he]
  simp [actualMatrixAction_apply, matrixOnVector, coordinateMatrix,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- The determinant derivative of the original defining matrix action is
exactly the original trace, with no sign or determinant convention change. -/
theorem actualMatrixAction_determinant_trace (M : Matrix2) (v w : SU2Model) :
    modelDeterminant (actualMatrixAction M v) w +
      modelDeterminant v (actualMatrixAction M w) =
        Matrix.trace M * modelDeterminant v w := by
  simp only [modelDeterminant_apply, actualMatrixAction_apply]
  simp [matrixOnVector, Matrix.trace, Fin.sum_univ_two]
  ring

theorem actualMatrixAction_determinant (M : Matrix2) (hM : M ∈ su2) (v w : SU2Model) :
    modelDeterminant (actualMatrixAction M v) w +
      modelDeterminant v (actualMatrixAction M w) = 0 := by
  rw [actualMatrixAction_determinant_trace, hM.2, zero_mul]

end KnotHolonomy.ContractRevision20261026.NativeActualFundamentalMatrixAction
end
end NormalEndThreeOwnerExactBody10

section NormalEndThreeOwnerExactBody11

/-!
Actual support for the ambient end correction. The genuine original closed
end lies in the intersection of its original seam and the actual relative
section's nonzero locus. A genuine smooth bump has closed support in that
intersection and is one on the whole closed end. The separate literal time
cutoff is zero for t <= 1/2 and one for t >= 1, without any time reparametrization.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport


namespace KnotHolonomy.ContractRevision20261026.NativeActualEndCorrectionCutoff

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

def actualEndCorrectionDomain (side : Bool) : TopologicalSpace.Opens (Ambient d) :=
  originalSeamOpen G side ⊓ actualSectionNonzeroDomain G E

theorem actualClosedEnd_subset_correctionDomain (side : Bool) :
    originalClosedEnd d side ⊆ (actualEndCorrectionDomain G E side : Set (Ambient d)) := by
  intro q hq
  exact ⟨originalClosedEnd_subset_seam G side hq,
    actualSectionNonzeroDomain_originalClosedEnd G E side hq⟩

def actualEndCorrectionCutoffData (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    {f : ContMDiffMap (𝓡 4) 𝓘(ℝ, ℝ) (Ambient d) ℝ ∞ //
      (∀ q, f q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ originalClosedEnd d side, f q = 1) ∧
      tsupport (f : Ambient d → ℝ) ⊆ actualEndCorrectionDomain G E side} := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  let U := actualEndCorrectionDomain G E side
  let C := originalClosedEnd d side
  have hd : Disjoint (U : Set (Ambient d))ᶜ C :=
    Set.disjoint_left.mpr (fun q hq hc => hq (actualClosedEnd_subset_correctionDomain G E side hc))
  have hex : ∃ f : ContMDiffMap (𝓡 4) 𝓘(ℝ, ℝ) (Ambient d) ℝ ∞,
      (∀ q, f q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ originalClosedEnd d side, f q = 1) ∧
      tsupport (f : Ambient d → ℝ) ⊆ actualEndCorrectionDomain G E side := by
    obtain ⟨f, hz, ho, hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      U.isOpen.isClosed_compl (originalClosedEnd_isClosed d side) hd (n := (⊤ : ℕ∞))
    refine ⟨f, hb, (fun q hq => ho.self_of_nhdsSet q hq), ?_⟩
    intro q hq
    by_contra hout
    have he : (f : Ambient d → ℝ) =ᶠ[𝓝 q] (0 : Ambient d → ℝ) :=
      hz.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hq
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

def actualEndCorrectionCutoff (side : Bool) : Ambient d → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => (actualEndCorrectionCutoffData G E side).val q

theorem actualEndCorrectionCutoff_properties (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualEndCorrectionCutoff G E side) ∧
      (∀ q, actualEndCorrectionCutoff G E side q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ originalClosedEnd d side, actualEndCorrectionCutoff G E side q = 1) ∧
      tsupport (actualEndCorrectionCutoff G E side) ⊆ actualEndCorrectionDomain G E side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨(actualEndCorrectionCutoffData G E side).val.contMDiff,
    (actualEndCorrectionCutoffData G E side).property⟩

def actualEndCorrectionTimeCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

theorem actualEndCorrectionTimeCutoff_smooth : ContDiff ℝ ∞ actualEndCorrectionTimeCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem actualEndCorrectionTimeCutoff_zero (t : ℝ) (ht : t ≤ 1 / 2) :
    actualEndCorrectionTimeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem actualEndCorrectionTimeCutoff_one (t : ℝ) (ht : 1 ≤ t) :
    actualEndCorrectionTimeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

end KnotHolonomy.ContractRevision20261026.NativeActualEndCorrectionCutoff
end
end NormalEndThreeOwnerExactBody11

section NormalEndThreeOwnerExactBody12

/-!
The actual ambient matrix of the prescribed whole-sphere end coefficient,
pulled through the original whole seam inverse. The original seam, its actual
derivative, both Boolean ends, the original hB collar and the same N_B are
retained. Smoothness is asserted on the genuine whole seam domain only; the
separate actual closed-support cutoff supplies the later global extension.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryEndSphereMatrix
open NativeActualBoundaryEndCoefficient


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAmbientEndMatrix

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)

def actualSeamBoundaryPoint (side : Bool) (q : Ambient d) : UnitS3 :=
  ((originalSeamHomeomorph G side).symm q).1

theorem actualSeamBoundaryPoint_smooth (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 3) ∞ (actualSeamBoundaryPoint G side)
      (originalSeamOpen G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have htarget : (originalSeamHomeomorph G side).target =
      (originalSeamOpen G side : Set (Ambient d)) := by
    rw [originalSeamHomeomorph_target]
    rfl
  have h := originalSeamHomeomorph_symm_contMDiffOn G side
  rw [htarget] at h
  intro q hq
  exact (h q hq).fst

theorem actualSeamBoundaryPoint_apply (side : Bool) (p : UnitS3 × SeamTime d) :
    actualSeamBoundaryPoint G side (originalSeamMap d side p) = p.1 := by
  have h := (originalSeamHomeomorph G side).left_inv
    (show p ∈ (originalSeamHomeomorph G side).source by
      rw [originalSeamHomeomorph_source]
      trivial)
  exact congrArg (fun z : UnitS3 × SeamTime d => z.1) h

theorem actualSeamBoundaryPoint_end (side : Bool) (p : UnitS3 × EndTime) :
    actualSeamBoundaryPoint G side (originalEndWithZero d side p) = p.1 := by
  rw [← originalSeamMap_nonnegative_time d side p, actualSeamBoundaryPoint_apply]

/-- The exact derivative of the original inverse spatial coordinate, including
the whole original seam and all original temporal/spatial tangent directions. -/
theorem actualSeamBoundaryPoint_differential (side : Bool)
    (p : UnitS3 × SeamTime d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace ambientEndModel p,
      mfderiv (𝓡 4) (𝓡 3) (actualSeamBoundaryPoint G side)
        (originalSeamMap d side p)
        (mfderiv ambientEndModel (𝓡 4) (originalSeamMap d side) p v) = v.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  have hq : originalSeamMap d side p ∈ originalSeamOpen G side := ⟨p, rfl⟩
  have hb := ((actualSeamBoundaryPoint_smooth G side _ hq).contMDiffAt
    ((originalSeamOpen G side).isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hs := (original_seam_immersion G side).contMDiff.mdifferentiable (by simp)
  have he : actualSeamBoundaryPoint G side ∘ originalSeamMap d side =
      (Prod.fst : UnitS3 × SeamTime d → UnitS3) :=
    funext (actualSeamBoundaryPoint_apply G side)
  have hd := congrArg (fun f : UnitS3 × SeamTime d → UnitS3 =>
    mfderiv ambientEndModel (𝓡 3) f p v) he
  rw [mfderiv_comp p hb (hs p), mfderiv_fst] at hd
  change (mfderiv (𝓡 4) (𝓡 3) (actualSeamBoundaryPoint G side)
      (originalSeamMap d side p))
    ((mfderiv ambientEndModel (𝓡 4) (originalSeamMap d side) p) v) = v.1 at hd
  exact hd

def actualSeamRealTime (side : Bool) (q : Ambient d) : ℝ :=
  (((originalSeamHomeomorph G side).symm q).2 : ℝ)

theorem actualSeamRealTime_smooth (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualSeamRealTime G side)
      (originalSeamOpen G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have htarget : (originalSeamHomeomorph G side).target =
      (originalSeamOpen G side : Set (Ambient d)) := by
    rw [originalSeamHomeomorph_target]
    rfl
  have h := originalSeamHomeomorph_symm_contMDiffOn G side
  rw [htarget] at h
  intro q hq
  have ht := contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := seamTimeOpen d) (n := ∞)
  exact ht.contMDiffAt.comp_contMDiffWithinAt q (h q hq).snd

theorem actualSeamRealTime_apply (side : Bool) (p : UnitS3 × SeamTime d) :
    actualSeamRealTime G side (originalSeamMap d side p) = (p.2 : ℝ) := by
  have h := (originalSeamHomeomorph G side).left_inv
    (show p ∈ (originalSeamHomeomorph G side).source by
      rw [originalSeamHomeomorph_source]
      trivial)
  exact congrArg (fun z : UnitS3 × SeamTime d => (z.2 : ℝ)) h

theorem actualSeamRealTime_end (side : Bool) (p : UnitS3 × EndTime) :
    actualSeamRealTime G side (originalEndWithZero d side p) = (p.2 : ℝ) := by
  rw [← originalSeamMap_nonnegative_time d side p, actualSeamRealTime_apply]
  rfl

variable (E : FramedSU2Bundle.{u} d G) (nu ell : ℕ)
variable (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

def actualAmbientEndMatrix (omega : ℝ) (side : Bool) :
    letI := G.ambientCharts
    TangentMatrixForm (𝓡 4) (M := Ambient d) := by
  letI := G.ambientCharts
  exact manifoldPullback (𝓡 4) (𝓡 3)
    (actualBoundarySphereMatrix G E nu ell B hB omega side)
    (actualSeamBoundaryPoint G side)

theorem actualAmbientEndMatrix_apply (omega : ℝ) (side : Bool) (q : Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualAmbientEndMatrix G E nu ell B hB omega side q v =
        actualBoundarySphereMatrix G E nu ell B hB omega side (actualSeamBoundaryPoint G side q)
          (mfderiv (𝓡 4) (𝓡 3) (actualSeamBoundaryPoint G side) q v) := by
  letI := G.ambientCharts
  intro v
  rfl

theorem actualAmbientEndMatrix_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (Ambient d) =>
        actualAmbientEndMatrix G E nu ell B hB omega side z.proj z.2)
      {z | z.proj ∈ originalSeamOpen G side} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply manifoldPullback_contMDiffOn (𝓡 4) (𝓡 3)
    (actualBoundarySphereMatrix G E nu ell B hB omega side)
    (actualSeamBoundaryPoint G side) (t := Set.univ)
    (originalSeamOpen G side).isOpen (actualSeamBoundaryPoint_smooth G side)
    (fun _ _ => Set.mem_univ _)
  simpa only [Set.mem_univ, Set.setOf_true] using
    (actualBoundarySphereMatrix_smooth G E nu ell B hB hnu omega hcompat side).contMDiffOn

theorem actualAmbientEndMatrix_su2 (omega : ℝ) (side : Bool) (q : Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualAmbientEndMatrix G E nu ell B hB omega side q v ∈ su2 := by
  letI := G.ambientCharts
  intro v
  exact actualBoundarySphereMatrix_su2 G E nu ell B hB omega side _ _

theorem actualAmbientEndMatrix_seamPullback (omega : ℝ) (side : Bool)
    (p : UnitS3 × SeamTime d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace ambientEndModel p,
      actualAmbientEndMatrix G E nu ell B hB omega side (originalSeamMap d side p)
        (mfderiv ambientEndModel (𝓡 4) (originalSeamMap d side) p v) =
          actualBoundarySphereMatrix G E nu ell B hB omega side p.1 v.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [actualAmbientEndMatrix_apply]
  erw [actualSeamBoundaryPoint_differential, actualSeamBoundaryPoint_apply]

/-- The same N_B commutes with the actual ambient matrix over both entire
original closed ends, including the axis and time zero. -/
theorem actualAmbientEndMatrix_wholeEnd_firstProjection (omega : ℝ) (side : Bool)
    (p : UnitS3) (t : EndTime)
    (hq : originalEndWithZero d side (p, t) ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB) :
    letI := G.ambientCharts
    ∀ (v : TangentSpace (𝓡 4) (originalEndWithZero d side (p, t))) (w : SU2Model),
      ASDNormalConventions.matrixOnVector
        (actualAmbientEndMatrix G E nu ell B hB omega side
          (originalEndWithZero d side (p, t)) v)
        (w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      (ASDNormalConventions.matrixOnVector
        (actualAmbientEndMatrix G E nu ell B hB omega side
          (originalEndWithZero d side (p, t)) v) w) 0 •
        EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  letI := G.ambientCharts
  intro v w
  rw [actualAmbientEndMatrix_apply, actualSeamBoundaryPoint_end]
  exact actualBoundarySphereMatrix_wholeEnd_firstProjection
    G E nu ell B hB omega side p t hq _ w

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAmbientEndMatrix
end
end NormalEndThreeOwnerExactBody12

