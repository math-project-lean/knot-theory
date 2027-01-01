import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualTwoSidedOrdinaryDiffeomorph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing

universe u

/-- Both ordinary smooth transitions are real transitions between the literal
quotient piece inclusions of the original S.completion. The source bands
include the actual divisor: no punctured charts or lifted roots are used. -/
theorem originalRaw_ordinaryQuotientTransition (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let e := actualTwoCapOverlap x d G
    let out := physicalOutgoingOverlapDiffeomorph x d G
    let inn := physicalIncomingOverlapDiffeomorph x d G
    (∀ q : actualOutgoingCapBand x d, leftInclusion e (Sum.inl q.val) = rightInclusion e (out q).val) ∧
    (∀ q : actualIncomingCapBand x d, leftInclusion e (Sum.inr q.val) = rightInclusion e (inn q).val) ∧
    (∀ r : actualOriginalSideBand x d G true, e.symm r.val = Sum.inl (out.symm r).val) ∧
    (∀ r : actualOriginalSideBand x d G false, e.symm r.val = Sum.inr (inn.symm r).val) ∧
    ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ out ∧ ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ out.symm ∧
    ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ inn ∧ ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ inn.symm := by
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := actualTwoCapOverlap x d G
  let out := physicalOutgoingOverlapDiffeomorph x d G
  let inn := physicalIncomingOverlapDiffeomorph x d G
  refine ⟨?_,?_,fun r => (physicalOutgoingOverlap_inverse x d G r).symm,
    fun r => (physicalIncomingOverlap_inverse x d G r).symm,
    out.contMDiff,out.symm.contMDiff,inn.contMDiff,inn.symm.contMDiff⟩
  · intro q
    exact (left_right_eq_iff e _ _).mpr
      ⟨(physicalOutgoingOverlap_source_iff x d G q.val).mpr q.property,
        (physicalOutgoingOverlap_forward x d G q).symm⟩
  · intro q
    exact (left_right_eq_iff e _ _).mpr
      ⟨(physicalIncomingOverlap_source_iff x d G q.val).mpr q.property,
        (physicalIncomingOverlap_forward x d G q).symm⟩

#print axioms originalRaw_ordinaryQuotientTransition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
