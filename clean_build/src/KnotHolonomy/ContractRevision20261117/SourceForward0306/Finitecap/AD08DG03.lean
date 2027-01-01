import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08
import KnotHolonomy.ContractRevision20261109.SourceActualCapTangentThomOfModel

/-!
# Actual DG03 use of the newly normalized original relative four-cocycle

The original tangent Thom class and its positive coordinate theorem are kept.
The new normalized class is identified at the old leaf using its actual cube
evaluation.  The same degree equality transports both the class and the cube.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

open Bundle CategoryTheory Set Module TauCeti Manifold AlgebraicTopology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD08DG03
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledPositiveOrientation SourceCapFilledCompact
open SourceRationalCompactOrientedThom SourceOrientedFiberModel
open SourceCapSmallConePair SourceOriginalCubeFourClass001
open SourceOriginalCubeModelClass001 SourceActualCapTangentThomOfModel

/-- Read the *new* actual-chain normalization theorem into the old Kronecker
pairing.  This is not a repetition of the old alpha-only input readback. -/
theorem newNormalizedClass_cube :
    (ambientFourPuncturedPair.singularKronecker (R := rationalCoefficient)
      (M := rationalCoefficient) ℚ 4 (AD08.normalizedClass AD08.retainedCocycle))
      originalAmbientCubeFourClassQ = ULift.up (1 : ℚ) := by
  have h := congrArg (fun f : AD08.C.cycles 4 ⟶ AD08.R => f AD08.OriginalCube.cycle)
    (TauCeti.ChainComplex.kronecker_homologyπ (k := ℚ) (X := AD08.C) (Y := AD08.R)
      4 (AD08.normalizedCocycle AD08.retainedCocycle))
  change (TauCeti.ChainComplex.kronecker ℚ AD08.C AD08.R 4
      (AD08.normalizedClass AD08.retainedCocycle))
      (AD08.C.homologyπ 4 AD08.OriginalCube.cycle) =
        AD08.underlying (AD08.normalizedCocycle AD08.retainedCocycle)
          (AD08.C.iCycles 4 AD08.OriginalCube.cycle) at h
  rw [AD08.OriginalCube.class_eq, AD08.normalizedCocycle_readback] at h
  exact h.trans AD08.actual_cube_value

/-- The actual +1 theorem is consumed to identify the class used at DG03's
original alpha leaf.  The proof term depends on the new normalization. -/
theorem newNormalizedClass_eq_original :
    AD08.normalizedClass AD08.retainedCocycle = originalCubeModelClass :=
  originalCubeModelClass_unique _ newNormalizedClass_cube

def normalizedModelClassAtRank :
    ambientFourPuncturedPair.singularCohomology rationalCoefficient ℚ rationalCoefficient
      (finrank ℝ E4) :=
  capModelDegree_eq_four.symm ▸ AD08.normalizedClass AD08.retainedCocycle

def originalModelClassAtRank :
    ambientFourPuncturedPair.singularCohomology rationalCoefficient ℚ rationalCoefficient
      (finrank ℝ E4) :=
  capModelDegree_eq_four.symm ▸ originalCubeModelClass

def originalCubeAtRank :
    ambientFourPuncturedPair.singularHomology (C := ModuleCat ℚ) rationalCoefficient
      (finrank ℝ E4) :=
  capModelDegree_eq_four.symm ▸ originalAmbientCubeFourClassQ

theorem normalizedModelClassAtRank_eq_original :
    normalizedModelClassAtRank = originalModelClassAtRank :=
  congrArg (fun g => capModelDegree_eq_four.symm ▸ g) newNormalizedClass_eq_original

/-- Both arguments use literally the same old rank cast. -/
theorem originalCubeAtRank_calibrated :
    (ambientFourPuncturedPair.singularKronecker (R := rationalCoefficient)
      (M := rationalCoefficient) ℚ (finrank ℝ E4) normalizedModelClassAtRank)
      originalCubeAtRank = ULift.up (1 : ℚ) := by
  have transport (k : ℕ) (h : 4 = k) :
      (ambientFourPuncturedPair.singularKronecker (R := rationalCoefficient)
        (M := rationalCoefficient) ℚ k (h ▸ AD08.normalizedClass AD08.retainedCocycle))
        (h ▸ originalAmbientCubeFourClassQ) = ULift.up (1 : ℚ) := by
    subst k
    exact newNormalizedClass_cube
  exact transport _ capModelDegree_eq_four.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The old actual Thom class is kept unchanged. -/
def originalCapThomAtRank :=
  capTangentClassOfModel x d n hn originalModelClassAtRank

def normalizedCapThomAtRank :=
  capTangentClassOfModel x d n hn normalizedModelClassAtRank

theorem normalizedCapThomAtRank_eq_original :
    normalizedCapThomAtRank x d n hn = originalCapThomAtRank x d n hn := by
  unfold normalizedCapThomAtRank originalCapThomAtRank
  rw [normalizedModelClassAtRank_eq_original]

/-- The original positive-coordinate call now reads the new normalized class
at its actual same-object leaf.  The rewrite depends on its actual cube +1. -/
theorem originalCapThom_positive_coordinates_normalized (b : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ a : TangentSpace (𝓡∂ 4) b ≃L[ℝ] E4,
      _root_.Orientation.map (Fin 4) a.toLinearEquiv
        ((capFilledPositiveOrientation x d n hn).toVectorBundleOrientation b) =
          capModelOrientation →
      TopPair.singularCohomologyMap
        (fiberThomPairMap E4 (TangentSpace (𝓡∂ 4) : CapFilledCarrier x d n → Type) b)
        (finrank ℝ E4) (originalCapThomAtRank x d n hn) =
        TopPair.singularCohomologyMap a.complZeroPairIso.hom (finrank ℝ E4)
          normalizedModelClassAtRank := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro a ha
  calc
    TopPair.singularCohomologyMap
        (fiberThomPairMap E4 (TangentSpace (𝓡∂ 4) : CapFilledCarrier x d n → Type) b)
        (finrank ℝ E4) (originalCapThomAtRank x d n hn) =
        TopPair.singularCohomologyMap a.complZeroPairIso.hom (finrank ℝ E4)
          originalModelClassAtRank :=
      capTangentClassOfModel_positive_coordinates x d n hn originalModelClassAtRank b a ha
    _ = TopPair.singularCohomologyMap a.complZeroPairIso.hom (finrank ℝ E4)
          normalizedModelClassAtRank :=
      congrArg (TopPair.singularCohomologyMap a.complZeroPairIso.hom (finrank ℝ E4))
        normalizedModelClassAtRank_eq_original.symm

/-- In those same positively oriented coordinates, the old actual Thom class
evaluates to +1 on the transported original cube in the actual tangent fiber. -/
theorem originalCapThom_positive_fiber_cube (b : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ a : TangentSpace (𝓡∂ 4) b ≃L[ℝ] E4,
      _root_.Orientation.map (Fin 4) a.toLinearEquiv
        ((capFilledPositiveOrientation x d n hn).toVectorBundleOrientation b) =
          capModelOrientation →
      ((TopPair.ofSubset (X := TopCat.of (TangentSpace (𝓡∂ 4) b))
          ({0}ᶜ : Set (TangentSpace (𝓡∂ 4) b))).singularKronecker
          (R := rationalCoefficient) (M := rationalCoefficient) ℚ (finrank ℝ E4)
        (TopPair.singularCohomologyMap
          (fiberThomPairMap E4 (TangentSpace (𝓡∂ 4) : CapFilledCarrier x d n → Type) b)
          (finrank ℝ E4) (originalCapThomAtRank x d n hn)))
        (TopPair.singularHomologyMap a.complZeroPairIso.inv rationalCoefficient
          (finrank ℝ E4) originalCubeAtRank) = ULift.up (1 : ℚ) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro a ha
  rw [originalCapThom_positive_coordinates_normalized x d n hn b a ha,
    TopPair.singularKronecker_naturality]
  change ((TopPair.singularHomologyMap a.complZeroPairIso.inv rationalCoefficient
      (finrank ℝ E4) ≫
    TopPair.singularHomologyMap a.complZeroPairIso.hom rationalCoefficient
      (finrank ℝ E4)) ≫
      ambientFourPuncturedPair.singularKronecker (R := rationalCoefficient)
        (M := rationalCoefficient) ℚ (finrank ℝ E4) normalizedModelClassAtRank)
      originalCubeAtRank = _
  rw [← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
    TopPair.singularHomologyMap_id, Category.id_comp]
  exact originalCubeAtRank_calibrated

#print axioms newNormalizedClass_cube
#print axioms newNormalizedClass_eq_original
#print axioms originalCubeAtRank_calibrated
#print axioms normalizedCapThomAtRank_eq_original
#print axioms originalCapThom_positive_coordinates_normalized
#print axioms originalCapThom_positive_fiber_cube

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD08DG03
