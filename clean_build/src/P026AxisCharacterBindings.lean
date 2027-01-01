import P026AxisSlotAlgebra

/-! Auxiliary typed consumers for GG33. They derive isotropy fixedness from
curvature covariance; the final original GG33 constructor still has to supply
the actual curvature and actual base differential from its completed parents. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33AxisAlgebra
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261109
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter
open SourceActualDeckCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The literal original lower-root similarity for a fixed tangent pair,
with fixedness proved from both-slot covariance rather than supplied. -/
theorem tangent_pair_lower_root_similarity
    (h0 : 0 < omega) (hhalf : omega < 1 / 2)
    (B : T →L[ℝ] T →L[ℝ] AdjointModel) (D : T → T)
    (hcov : ∀ u v, C.isotropy 1 (B u v) = B (D u) (D v))
    (u v : T) (hu : D u = u) (hv : D v = v) :
    complexRootFrame * adjointComplex (B u v) * complexRootInverse =
      rootScaledCurvature (-modelMatrix (B u v) 0 0) :=
  actual_axis_curvature_similarity E C h0 hhalf (B u v)
    (tangent_pair_fixed B (C.isotropy 1) D hcov u v hu hv)

/-- The original PH03 lower-root character on a tangent pair with literal
positive `2 * C.ell` character and the same unaltered physical coefficient. -/
theorem tangent_pair_character
    (h0 : 0 < omega) (hhalf : omega < 1 / 2) (k : ℤ)
    (B : T →L[ℝ] T →L[ℝ] AdjointModel) (D : T → T)
    (hcov : ∀ u v, C.isotropy 1 (B u v) = B (D u) (D v))
    (u v : T) (hu : D u = u) (hv : D v = v) :
    Matrix.trace (nativeIsotropyComplex E C k * adjointComplex (B u v)) =
      virtualCurvatureCharacter (2 * C.ell) (angle nu k) (-modelMatrix (B u v) 0 0) :=
  actual_axis_curvature_character E C h0 hhalf k (B u v)
    (tangent_pair_fixed B (C.isotropy 1) D hcov u v hu hv)

/-- Oriented normal-pair version. Determinant one is sufficient; neither normal
vector is assumed fixed. All data will be supplied by the same GG32 chart. -/
theorem oriented_normal_pair_character
    (h0 : 0 < omega) (hhalf : omega < 1 / 2) (k : ℤ)
    (B : T →L[ℝ] T →L[ℝ] AdjointModel) (D : T → T)
    (hcov : ∀ u v, C.isotropy 1 (B u v) = B (D u) (D v))
    (u v : T) (hu : B u u = 0) (hv : B v v = 0) (hvu : B v u = -B u v)
    (a b c d : ℝ) (hDu : D u = a • u + b • v) (hDv : D v = c • u + d • v)
    (hdet : a * d - b * c = 1) :
    Matrix.trace (nativeIsotropyComplex E C k * adjointComplex (B u v)) =
      virtualCurvatureCharacter (2 * C.ell) (angle nu k) (-modelMatrix (B u v) 0 0) :=
  actual_axis_curvature_character E C h0 hhalf k (B u v)
    (oriented_normal_pair_fixed B (C.isotropy 1) D hcov u v hu hv hvu a b c d hDu hDv hdet)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33AxisAlgebra
