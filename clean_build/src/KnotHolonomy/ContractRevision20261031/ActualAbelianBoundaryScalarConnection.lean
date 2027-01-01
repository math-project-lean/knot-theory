import KnotHolonomy.ProofPlan.W03_06.Contract
import KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature

/-!
The scalar one-form read from the ORIGINAL globally diagonal boundary
connection in an ORIGINAL complement chart. Its full reconstruction,
smoothness and ordinary closedness follow from AbelianBoundary; none is
an additional physical or regularity hypothesis. The matrix coefficient
and its factor-one diagonal normalization remain explicit.

This is the input to a local scalar primitive construction, not a global
primitive, period representation, or replacement connection.
SOURCE_ONLY until matching kernel-on/recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def matrixDiagonalImag : Matrix2 →L[ℝ] ℝ :=
  (show Matrix2 →ₗ[ℝ] ℝ from
    { toFun := fun A => (A 0 0).im
      map_add' := by intro A B; simp
      map_smul' := by intro t A; simp [Complex.real_smul] }).toContinuousLinearMap

@[simp] theorem matrixDiagonalImag_apply (A : Matrix2) :
    matrixDiagonalImag A = (A 0 0).im := rfl

private theorem scalar_postcomposition_fderiv
    (A : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    (z u v : ComplementCoordinates) (hA : DifferentiableAt ℝ A z) :
    fderiv ℝ (fun x => matrixDiagonalImag.comp (A x)) z u v =
      matrixDiagonalImag (fderiv ℝ A z u v) := by
  let L : (ComplementCoordinates →L[ℝ] Matrix2) →L[ℝ]
      (ComplementCoordinates →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ ComplementCoordinates Matrix2 ℝ matrixDiagonalImag
  have hd := L.hasFDerivAt.comp z hA.hasFDerivAt
  have he := congrArg (fun D => D u v) hd.fderiv
  exact he

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

def actualBoundaryChartScalarConnection (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    (z : ComplementCoordinates) : ComplementCoordinates →L[ℝ] ℝ :=
  matrixDiagonalImag.comp
    (complementChartForm (ASDGeometry.endKnot (K := K) side) (S.boundary side).val a z)

/-- The same chart matrix is exactly the scalar coefficient times the
original generator H. In particular, the factor is not replaced by an
angular model or by a gauge-equivalent connection. -/
theorem actualBoundaryChartScalarConnection_reconstruct
    (hAb : AbelianBoundary S) (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (z v : ComplementCoordinates) :
    complementChartForm (ASDGeometry.endKnot (K := K) side) (S.boundary side).val a z v =
      actualBoundaryChartScalarConnection S side a z v • H := by
  obtain ⟨t,ht⟩ := (hAb side).2 ((extChartAt (𝓡 3) a).symm z)
    (mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
  change complementChartForm (ASDGeometry.endKnot (K := K) side)
    (S.boundary side).val a z v = t • H at ht
  have hb : actualBoundaryChartScalarConnection S side a z v = t := by
    change matrixDiagonalImag (complementChartForm (ASDGeometry.endKnot (K := K) side)
      (S.boundary side).val a z v) = t
    rw [ht]
    simp [matrixDiagonalImag_apply, H, Complex.real_smul]
  rw [hb]
  exact ht

/-- Smoothness belongs to the actual scalar connection, on the original
chart target. It is derived from the given native boundary connection. -/
theorem actualBoundaryChartScalarConnection_contDiffOn
    (side : Bool) (a : Complement (ASDGeometry.endKnot (K := K) side)) :
    ContDiffOn ℝ ∞ (actualBoundaryChartScalarConnection S side a)
      (extChartAt (𝓡 3) a).target := by
  let L : (ComplementCoordinates →L[ℝ] Matrix2) →L[ℝ]
      (ComplementCoordinates →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ ComplementCoordinates Matrix2 ℝ matrixDiagonalImag
  exact L.contDiff.comp_contDiffOn
    (complementChartForm_contDiffOn (ASDGeometry.endKnot (K := K) side)
      (S.boundary side).val (S.boundary side).property.2 a)

/-- The two actual derivative slots agree because the original curvature
vanishes and the two literal diagonal matrix values commute. -/
theorem actualBoundaryChartScalarConnection_closed
    (hAb : AbelianBoundary S) (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    (z : ComplementCoordinates) (hz : z ∈ (extChartAt (𝓡 3) a).target)
    (u v : ComplementCoordinates) :
    fderiv ℝ (actualBoundaryChartScalarConnection S side a) z u v =
      fderiv ℝ (actualBoundaryChartScalarConnection S side a) z v u := by
  let A := complementChartForm (ASDGeometry.endKnot (K := K) side) (S.boundary side).val a
  have hA : DifferentiableAt ℝ A z :=
    (complementChartForm_contDiffAt (ASDGeometry.endKnot (K := K) side)
      (S.boundary side).val (S.boundary side).property.2 a hz).differentiableAt (by simp)
  have hcomm : A z u * A z v - A z v * A z u = 0 := by
    rw [show A z u = actualBoundaryChartScalarConnection S side a z u • H from
      actualBoundaryChartScalarConnection_reconstruct S hAb side a z u,
      show A z v = actualBoundaryChartScalarConnection S side a z v • H from
      actualBoundaryChartScalarConnection_reconstruct S hAb side a z v]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (actualBoundaryChartScalarConnection S side a z u)
      (actualBoundaryChartScalarConnection S side a z v), sub_self]
  have hc := originalFlatBoundary_chart_curvature (S.boundary side) (hAb side).1 a z hz u v
  change (fderiv ℝ A z u) v - (fderiv ℝ A z v) u +
    (A z u * A z v - A z v * A z u) = 0 at hc
  rw [hcomm,add_zero] at hc
  have he := congrArg matrixDiagonalImag (sub_eq_zero.mp hc)
  change fderiv ℝ (fun x => matrixDiagonalImag.comp (A x)) z u v =
    fderiv ℝ (fun x => matrixDiagonalImag.comp (A x)) z v u
  rw [scalar_postcomposition_fderiv A z u v hA,
    scalar_postcomposition_fderiv A z v u hA]
  exact he

#print axioms scalar_postcomposition_fderiv
#print axioms actualBoundaryChartScalarConnection_reconstruct
#print axioms actualBoundaryChartScalarConnection_contDiffOn
#print axioms actualBoundaryChartScalarConnection_closed
end KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection
end
