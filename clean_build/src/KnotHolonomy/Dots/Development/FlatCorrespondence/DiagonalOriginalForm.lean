import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalPeriodRealization
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureLinearization

/-! Actual flatness of a native closed diagonal one-form, using the already
existing canonical matrix inclusion and exact global curvature expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Zero root coefficient is exactly the literal real H-line formula in the
existing matrix space. No complex structure is imposed on su2. -/
theorem diagonal_su2_coe (v : su2) (hv : SU2Coordinates.rootProjection v = 0) :
    (v : Matrix2) = SU2Coordinates.diagonalProjection v • H := by
  have he := SU2Coordinates.reconstruct v
  rw [hv, map_zero, add_zero] at he
  exact (congrArg (fun z : su2 => (z : Matrix2)) he).symm.trans
    (SU2Coordinates.diagonalInjection_coe _)

/-- The existing canonical inclusion has the literal real diagonal formula. -/
theorem su2FormToMatrix_diagonal (K : Representative) (B : ComplementOriginalSmoothOneForms K)
    (hB : ∀ x v, SU2Coordinates.rootProjection (B x v) = 0)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    su2FormToMatrix (𝓡 3) B x v = SU2Coordinates.diagonalProjection (B x v) • H :=
  diagonal_su2_coe (B x v) (hB x v)

/-- A genuine zero-connection closed diagonal form is an actual smooth flat
matrix connection. Native closedness kills the exact linear curvature term;
diagonal coefficients commute, so the exact quadratic term also vanishes. -/
theorem diagonalClosedForm_flat (K : Representative)
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0)
    (x : Complement K) : complementCurvature K (su2FormToMatrix (𝓡 3) B.val) x = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  have hd : nativeSmoothD1 (nativeAdjointConnection (𝓡 3) (zeroComplementForm K)
      (zeroComplementForm_su2 K)) B.val = 0 := B.property
  have hc : (B.val x u : Matrix2) * B.val x w - (B.val x w : Matrix2) * B.val x u = 0 := by
    rw [diagonal_su2_coe (B.val x u) (hB x u), diagonal_su2_coe (B.val x w) (hB x w)]
    change ⁅SU2Coordinates.diagonalProjection (B.val x u) • H,
      SU2Coordinates.diagonalProjection (B.val x w) • H⁆ = 0
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have he := complementCurvature_affine_expansion K (zeroComplementForm K)
    (zeroComplementForm_su2 K) (zeroComplementForm_contMDiff K) B.val 1 x u w
  rw [show zeroComplementForm K + (1 : ℝ) • su2FormToMatrix (𝓡 3) B.val =
      su2FormToMatrix (𝓡 3) B.val by simp [zeroComplementForm],
    zeroComplementForm_flat, hd, hc] at he
  simpa using he

end KnotHolonomy.Dots.Development.FlatCorrespondence
