import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalCappedCycleEqualsPositiveSigma
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSigmaCofinalSeparators
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD06 PD05 GC11
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The oriented CT08 signed integral capping of every actual original
source cycle represents the exact positive rational fundamental class
from the original physical Σ absolute normalization provider. -/
def OriginalSurfaceFamily
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) : Prop :=
    let G := S.completion
    let Y := OriginalSigma x d G
    letI := originalSigmaChartedSpace x d G
    letI := originalSigmaIsManifold x d G (actualGP01 x d n S)
    letI := originalSigmaHausdorff x d G
    ∃ O : SmoothOrientation (n:=2) Y,
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G (actualGP01 x d n S) q w) ∧
    ∃ w : AbsoluteH Y 2,
      (∀ p : Y, (absoluteRestriction Y 2 {p}).hom w =
        trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O) p) ∧
      PD06.CofinalSignedHulls 2 (Set.univ : Set Y) (trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O)) ∧
      OriginalCappingFamilyForSigmaClass x d G w
theorem actual_originalSurfaceFamily (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    OriginalSurfaceFamily x d n S := by
  let G := S.completion
  let Y := OriginalSigma x d G
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G (actualGP01 x d n S)
  letI := originalSigmaHausdorff x d G
  obtain ⟨O,ray,w,pts,ct⟩ := ct08_original_capped_cycle_represents_actual_normalized_Sigma x d n S
  refine ⟨O,ray,w,pts,?_,ct⟩
  refine PD06.cofinalFromActualPositive _ ((absoluteToUnivSupport Y 2).hom.hom w) ?_ (actualSigma_physicalSeparatingNeighborhoods x d n S)
  intro q;exact pts q.val
#print axioms actual_originalSurfaceFamily
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
