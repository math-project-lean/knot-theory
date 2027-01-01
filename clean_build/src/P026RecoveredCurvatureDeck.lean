import P026RecoveryBasis
import P026CurvatureDeck

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Deck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeAdjointCurvatureRecovery
open NativeAdjointModelIdentification NativeWeakCurvatureConstruction NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open GG13 GG17 GG17ConnectionDeck GG32Recovery

theorem modelMatrix_actualCommutator (a b : AdjointModel) :
    modelMatrix (actualCommutator SU2Model a b) =
      modelMatrix a * modelMatrix b - modelMatrix b * modelMatrix a := by
  rw [← toMatrix_nativeHilbertEquiv, nativeHilbert_commutator,
    SU2HilbertTrace.adjoint_eq_bracketCoordinates, SU2HilbertTrace.toMatrix_bracketCoordinates,
    toMatrix_nativeHilbertEquiv, toMatrix_nativeHilbertEquiv]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- The original isotropy preserves the literal matrix commutator because its
stored actual action is conjugation by the original deck gauge. -/
theorem actual_isotropy_commutator (k : ℤ) (a b : AdjointModel) :
    C.isotropy k (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (C.isotropy k a) (C.isotropy k b) := by
  apply nativeToActual_injective
  apply Subtype.ext
  change modelMatrix (C.isotropy k (actualCommutator SU2Model a b)) =
    modelMatrix (actualCommutator SU2Model (C.isotropy k a) (C.isotropy k b))
  rw [original_isotropy_modelMatrix, modelMatrix_actualCommutator,
    modelMatrix_actualCommutator, original_isotropy_modelMatrix, original_isotropy_modelMatrix]
  let g := CompatibleCover.deckGauge C.ell (deckCircle nu k)
  have hinv : (↑g⁻¹ : Matrix2) * (g : Matrix2) = 1 := by
    have h := congrArg (fun q : KnotHolonomy.Family.SU2Characters.SU2 => (q : Matrix2))
      (inv_mul_cancel g)
    change (↑g⁻¹ : Matrix2) * (g : Matrix2) = 1 at h
    exact h
  have hm (A B : Matrix2) :
      ((g : Matrix2) * A * (↑g⁻¹ : Matrix2)) * ((g : Matrix2) * B * (↑g⁻¹ : Matrix2)) =
      (g : Matrix2) * (A * B) * (↑g⁻¹ : Matrix2) := by
    calc
      _ = (g : Matrix2) * A * ((↑g⁻¹ : Matrix2) * (g : Matrix2)) * B * (↑g⁻¹ : Matrix2) := by
        noncomm_ring
      _ = _ := by rw [hinv]; simp only [mul_one, mul_assoc]
  change (g : Matrix2) * (modelMatrix a * modelMatrix b - modelMatrix b * modelMatrix a) *
      (↑g⁻¹ : Matrix2) =
      ((g : Matrix2) * modelMatrix a * (↑g⁻¹ : Matrix2)) *
        ((g : Matrix2) * modelMatrix b * (↑g⁻¹ : Matrix2)) -
      ((g : Matrix2) * modelMatrix b * (↑g⁻¹ : Matrix2)) *
        ((g : Matrix2) * modelMatrix a * (↑g⁻¹ : Matrix2))
  rw [hm, hm]
  noncomm_ring

variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The SAME recovered physical adjoint curvature has full-source deck
covariance, derived from its actual Cartan operator and original metric-Lie
isotropy. In particular both arguments retain the true deck differential. -/
theorem actual_recovered_curvature_deck (p : Completion.Surface d) (k : ℤ)
    (x : Model 4) (hx : x ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v w : Model 4) :
    recoveredCoverBilinear (referenceCoverCoefficients S hS p) (deckCoordinates nu k x)
      (deckCoordinateCLM nu k v) (deckCoordinateCLM nu k w) =
      (S.atlas.charts p).isotropy k
        (recoveredCoverBilinear (referenceCoverCoefficients S hS p) x v w) := by
  exact curvatureRecovery_natural ((S.atlas.charts p).isotropy k)
    (actual_isotropy_commutator S.bundle (S.atlas.charts p) k)
    (coverOperatorCurvature (referenceCoverCoefficients S hS p) x v w)
    (coverOperatorCurvature (referenceCoverCoefficients S hS p) (deckCoordinates nu k x)
      (deckCoordinateCLM nu k v) (deckCoordinateCLM nu k w))
    (actual_operator_curvature_deck S hS p k x hx v w)

#print axioms actual_isotropy_commutator
#print axioms actual_recovered_curvature_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Deck
