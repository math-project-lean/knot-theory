import CT01OriginalSourceIntegralNormalizationBoundary
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceCanonicalIntegralAnnulus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceAnnulusPrism
open NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives

#print originalSourceAnnulusTwoChain
#print originalSourceAnnulusChainHomotopy
#print originalPositiveCircleChain
open Lean in
run_cmd do
  for (n,c) in (← getEnv).constants.toList do
    let k := (n.toString.splitOn ".").getLast!
    if !n.isInternal && ["originalSourceAnnulusSquareTwoChain_eq_map",
       "actualOriginalSourceAnnulusFundamentalCycle", "originalRotatedAnnulusSquare_source_homologousCube",
       "rotated_prism_square_homologous", "originalPositiveCircleChain_cycle",
       "originalSourceAnnulusTwoChain_boundary_literal", "square2ChainZ_boundary_literal"].contains k then
      logInfo m!"{n} : {c.type}"

open CT01OriginalSourceIntegralAnnulusStrip
variable {K : Representative} (d : ImmersedDisk K)

theorem canonical_original_integral_annulus_literal_strip :
    originalSourceAnnulusTwoChain d = originalIntegralAnnulusStrip d originalPositiveCircleChain := by
  rfl

#print axioms canonical_original_integral_annulus_literal_strip

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceCanonicalIntegralAnnulus
