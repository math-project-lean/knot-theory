import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PushFullSeifertFillIntoTrim
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalChainTwoSeams
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open PD06
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "O" => outgoingParameterOpen x d

/-- At a genuine physical outgoing seam, any actual integral filling in the
full original Seifert surface already gives an exact filling in the original
trimmed Seifert carrier. No nullity is assumed for an unfilled chain. -/
theorem actual_CT08_outgoing_full_to_trim_exact_filling :
    ∃ t : capAttachmentTimeOpen x d, ∀ b : Chain 1 Circle,
      (∃ v : Chain 2 F, (integralSingularChains F).d 2 1 v =
        (integralSingularChainMap ((singularSubspaceInclusion (O : Set F)).comp
          (ct08OutgoingAttachingCircle x d G t))).f 1 b) →
      ∃ w : Chain 2 O, (integralSingularChains O).d 2 1 w =
        (integralSingularChainMap (ct08OutgoingAttachingCircle x d G t)).f 1 b := by
  obtain ⟨t,R,fix⟩ := exists_trim_push_fixing_actual_outgoing_circle x d G
  let q := ct08OutgoingAttachingCircle x d G t
  let j := singularSubspaceInclusion (O : Set F)
  have e : R.comp (j.comp q) = q := by
    apply ContinuousMap.ext
    intro θ
    exact fix θ
  refine ⟨t,?_⟩
  intro b hb
  obtain ⟨v,hv⟩ := hb
  refine ⟨(integralSingularChainMap R).f 2 v,?_⟩
  have h := ConcreteCategory.congr_hom ((integralSingularChainMap R).comm 2 1) v
  change (integralSingularChains O).d 2 1 ((integralSingularChainMap R).f 2 v) =
    (integralSingularChainMap R).f 1 ((integralSingularChains F).d 2 1 v) at h
  have hc := ConcreteCategory.congr_hom
    (congrArg (fun m => HomologicalComplex.Hom.f m 1)
      (integralSingularChainMap_comp (j.comp q) R)) b
  rw [e] at hc
  exact h.trans ((congrArg ((integralSingularChainMap R).f 1).hom hv).trans hc.symm)

#print axioms actual_CT08_outgoing_full_to_trim_exact_filling
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
