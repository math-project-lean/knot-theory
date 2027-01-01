import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.ContractRevision20261117.SourceForward0306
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
theorem GP02_ordinaryQuotientTransition_from_GP01 (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (P : GP01Data x d S.completion) :
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let e := actualTwoCapOverlap x d G
    let out := P.outgoing
    let inn := P.incoming
    (∀ q : actualOutgoingCapBand x d, leftInclusion e (Sum.inl q.val) = rightInclusion e (out q).val) ∧
    (∀ q : actualIncomingCapBand x d, leftInclusion e (Sum.inr q.val) = rightInclusion e (inn q).val) ∧
    (∀ r : actualOriginalSideBand x d G true, e.symm r.val = Sum.inl (out.symm r).val) ∧
    (∀ r : actualOriginalSideBand x d G false, e.symm r.val = Sum.inr (inn.symm r).val) ∧
    ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ out ∧ ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ out.symm ∧
    ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ inn ∧ ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ inn.symm := by
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := actualTwoCapOverlap x d G
  let out := P.outgoing
  let inn := P.incoming
  refine ⟨?_,?_,fun r => (P.outgoing_inverse r).symm,
    fun r => (P.incoming_inverse r).symm,
    out.contMDiff,out.symm.contMDiff,inn.contMDiff,inn.symm.contMDiff⟩
  · intro q
    exact (left_right_eq_iff e _ _).mpr
      ⟨(P.outgoing_source q.val).mpr q.property,
        (P.outgoing_forward q).symm⟩
  · intro q
    exact (left_right_eq_iff e _ _).mpr
      ⟨(P.incoming_source q.val).mpr q.property,
        (P.incoming_forward q).symm⟩

/-- The GP02 chart gluing interface really consumes the constructor on the fixed
actual SOURCE setup and literal quotient, not on supplied replacement geometry. -/
def GP02_actual_ordinaryQuotientTransition (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :=
  GP02_ordinaryQuotientTransition_from_GP01 x d n S (actualGP01 x d n S)

#print axioms GP02_ordinaryQuotientTransition_from_GP01
#print axioms GP02_actual_ordinaryQuotientTransition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
