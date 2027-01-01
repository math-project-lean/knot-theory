import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08CappingFamilyForKnownSigmaClass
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
theorem ct08_original_capped_cycle_represents_actual_normalized_Sigma
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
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
      OriginalCappingFamilyForSigmaClass x d G w := by
  obtain ⟨O,ray,w,hw,_⟩ := actualSigma_absoluteSignedClassUnique x d n S
  exact ⟨O,ray,w,hw,ct08_original_capping_family_for_normalized_class x d n S O ray w hw⟩

#print axioms ct08_original_capped_cycle_represents_actual_normalized_Sigma
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
