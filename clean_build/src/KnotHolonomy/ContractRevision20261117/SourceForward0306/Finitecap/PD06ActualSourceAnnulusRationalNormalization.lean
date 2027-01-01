import KnotHolonomy.ContractRevision20261026.NativeActualSourceFundamentalCycleBundle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalIntegralCoordinateComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
  NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives NativeActualSourceAnnulusPrism
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap
variable {K : Representative}
/-- For the ACTUAL positive source annulus, not the eventual closed glued
surface: every true source interior coordinate reads back the original ordered
positive two-cube class in the native rational point-complement homology. -/
theorem original_annulus_integral_to_rational_normalization (d : ImmersedDisk K) (p : PuncturedSource d)
    (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ r : ℝ, ∃ g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3),PuncturedSource d),
      ∃ hr : 0 < r, ∃ hg : ∀ π t, (g π t).val = p.val + r • cubeSimplexValue 2 π t,
      (integerToRationalRelativeH ({p}ᶜ) 2).hom
        (originalRelativeTwoClass ({p}ᶜ) (originalSourceAnnulusTwoChain d)
          (originalSourceAnnulusTwoChain_localBoundary_supported d p hp)) =
      (integerToRationalRelativeH ({p}ᶜ) 2).hom
        (originalRelativeTwoClass ({p}ᶜ) (cubeChain 2 g)
          (originalSourceCubeChain_boundary_supported d p r hr g hg)) := by
  obtain ⟨r,g,hr,hg,hc⟩ := (actualOriginalSourceAnnulusFundamentalCycle d).2 p hp
  refine ⟨r,g,hr,hg,?_⟩
  exact congrArg (integerToRationalRelativeH ({p}ᶜ) 2).hom ((originalRelativeTwoClass_eq_iff _ _ _ _ _).2 hc)
#print axioms original_annulus_integral_to_rational_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
