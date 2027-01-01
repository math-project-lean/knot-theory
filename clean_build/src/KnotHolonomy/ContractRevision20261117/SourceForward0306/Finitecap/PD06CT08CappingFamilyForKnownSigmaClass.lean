import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08CappedCycleSeedNormalization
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
open Geometry.GP01 Geometry.GP02 PD06 PD05 PD04 GC11
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def OriginalCappingFamilyForSigmaClass (G : Geometry d.disk) (w : AbsoluteH (OriginalSigma x d G) 2) : Prop :=
  ∀ (z : Chain 2 (PuncturedSource d.disk)), SourceFundamentalCycle d.disk z →
  ∃ p₀ p₁ : Chain 2 (originalSurfacePortion x d G),
  ∃ i : Chain 2 physicalIncomingDisk, ∃ o : Chain 2 (outgoingParameterOpen x d),
    let z' : Chain 2 (originalSurfacePortion x d G) :=
      (integralSingularChainMap (ct08OriginalCoreLift x d G)).f 2 z + p₀ + p₁
    (∃ L : Set (originalSurfacePortion x d G), IsCompact L ∧ SupportedIn 2 L z') ∧
    ∃ h : (integralSingularChains (OriginalSigma x d G)).d 2 1 (sigmaCT08ClosedChain x d G z' i o) = 0,
      sigmaCT08AbsoluteClass x d G z' i o h = w

/-- The original signed capping certifies the given normalized physical
class directly. No choice of fundamental class occurs in this lemma. -/
theorem ct08_original_capping_family_for_normalized_class (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    let Y := OriginalSigma x d S.completion
    letI := originalSigmaChartedSpace x d S.completion
    letI := originalSigmaIsManifold x d S.completion (actualGP01 x d n S)
    letI := originalSigmaHausdorff x d S.completion
    ∀ (O : SmoothOrientation (n:=2) Y),
    (∀ q w, 0 < O.topForm q w ↔ actualSigmaRay x d S.completion (actualGP01 x d n S) q w) →
    ∀ w : AbsoluteH Y 2,
    (∀ p : Y, (absoluteRestriction Y 2 {p}).hom w =
        trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O) p) →
    OriginalCappingFamilyForSigmaClass x d S.completion w := by
  let G := S.completion
  let Y := OriginalSigma x d G
  let R := originalSurfacePortion x d G
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G (actualGP01 x d n S)
  letI := originalSigmaHausdorff x d G
  dsimp only
  intro O ray w hw
  unfold OriginalCappingFamilyForSigmaClass
  intro z orig
  obtain ⟨p₀,p₁,i,o,compact,closed,pointed⟩ :=
    ct08_actual_original_source_signed_cycle_pointed_chain x d n S z orig
  let z' : Chain 2 R := (integralSingularChainMap (ct08OriginalCoreLift x d G)).f 2 z + p₀ + p₁
  let p := ct08ParamCorePoint x d
  let q := actual_CT08_whole_original_source_to_Sigma x d G p
  have hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p :=
    ct08_incoming_polar_is_original_interior x d (ct08ActualIncomingPolarSeed x d)
  let a := sigmaCT08AbsoluteClass x d G z' i o closed
  let b := surfacePointChart O q
  let bs := surfacePointChart_source O q
  have apt : CappedPositiveSeedReadback 2 q b bs literalPlaneTwo a :=
    ct08_capped_chain_has_actual_positive_seed x d n S z orig z' i o closed (pointed p hp) O ray
  have wpt : CappedPositiveSeedReadback 2 q b bs literalPlaneTwo w := hw q
  have eqPoint : (absoluteRestriction Y 2 {q}).hom a = (absoluteRestriction Y 2 {q}).hom w :=
    capped_positive_seed_agreement 2 q b bs literalPlaneTwo a w apt wpt
  have same : a = w := ct08_absolute_eq_if_same_original_seed x d n S a w eqPoint
  exact ⟨p₀,p₁,i,o,compact,closed,same⟩

#print axioms OriginalCappingFamilyForSigmaClass
#print axioms ct08_original_capping_family_for_normalized_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
