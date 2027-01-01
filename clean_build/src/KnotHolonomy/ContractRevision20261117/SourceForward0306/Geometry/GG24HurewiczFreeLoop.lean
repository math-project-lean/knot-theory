import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczBackward
open IntegralHurewiczLeftInverse IntegralHurewiczEquiv
open KnotHolonomy.Topology SingularLoopClass SingularPathOpcycles SingularTrianglePi1

/-- The original integer chain inverse evaluates a loop at ANY point.
Only its closing paths use the chosen basepoint. This is not a new H1 model. -/
theorem originalInverseH1_arbitraryLoop {X : Type} [TopologicalSpace X]
    {a b : X} (eta : (y : X) → Path a y) (gamma : Path b b) :
    inverseH1Z eta (loopClassZ gamma) =
      Additive.ofMul (Abelianization.of (closePathClass eta gamma)) := by
  have h : loopClassMapZ gamma ≫ inverseH1MapZ eta =
      edgeAbelianMapZ eta (pathSimplex gamma) := by
    rw [loopClassMapZ,Category.assoc,homologyπ_inverseH1MapZ,
      ←Category.assoc,loopCycleZ_iCycles,pathChainZ,inverseChainZ_ι]
  have hv := congrArg (fun f => f.hom (ULift.up (1:ℤ))) h
  change inverseH1Z eta (loopClassZ gamma) =
    (edgeAbelianMapZ eta (pathSimplex gamma)).hom (ULift.up (1:ℤ)) at hv
  rw [edgeAbelianMapZ_apply,decodedSimplex_pathSimplex] at hv
  simpa only [closedEdgeAbelian,closedEdgeClass_path,one_smul] using hv

#print endpointPathsZ
#print backwardAbelianZ
#print closePathClass
#check closedEdgeClass_path
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.originalInverseH1_arbitraryLoop
