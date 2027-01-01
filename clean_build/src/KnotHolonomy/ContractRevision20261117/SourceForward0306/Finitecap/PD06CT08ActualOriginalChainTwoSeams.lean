import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ExactAngularSourceChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08LiteralBoundaryClockPrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PhysicalClockCapAgreement
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02 PD06
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "R" => originalSurfacePortion x d G
local notation "Y" => OriginalSigma x d G
local notation "P" => PuncturedSource d.disk
local notation "T" => capAttachmentTimeOpen x d

def ct08OriginalCoreLift : C(P,R) :=
  (sigmaCT08RetainedSourceContinuous x d G).comp
    ⟨fun p => ⟨p,actual_CT08_whole_original_core_retained x d G p⟩,
      continuous_id.subtype_mk (actual_CT08_whole_original_core_retained x d G)⟩

def ct08IncomingAttachingCircle (t : T) : C(Circle,physicalIncomingDisk) :=
  ⟨fun θ => ((actual_CT01_incoming_source_collar x d G) (θ,t)).val,
    continuous_subtype_val.comp ((actual_CT01_incoming_source_collar x d G).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

def ct08OutgoingAttachingCircle (t : T) : C(Circle,outgoingParameterOpen x d) :=
  ⟨fun θ => ((actual_CT01_outgoing_source_collar x d G) (θ,t)).val,
    continuous_subtype_val.comp ((actual_CT01_outgoing_source_collar x d G).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

private theorem ct08_start_agrees_with_lift (side : Bool) (t : T) :
    (actual_CT08_retained_clock_homotopy x d G side t).comp (ct08PrismEndpoint Circle 0) =
      (ct08OriginalCoreLift x d G).comp (ct08OriginalSourceCircleMap x d side) := by
  apply ContinuousMap.ext
  intro θ
  exact Subtype.ext (actual_CT08_retained_clock_starts_at_intrinsic_end x d G side t θ)

private theorem ct08_incoming_agrees_as_maps (t : T) :
    (sigmaCT08RetainedMap x d G).comp
      ((actual_CT08_retained_clock_homotopy x d G false t).comp (ct08PrismEndpoint Circle 1)) =
      (sigmaCT08IncomingMap x d G).comp (ct08IncomingAttachingCircle x d G t) := by
  apply ContinuousMap.ext
  exact fun θ => actual_CT08_retained_clock_incoming_attachment x d G θ t

private theorem ct08_outgoing_agrees_as_maps (t : T) :
    (sigmaCT08RetainedMap x d G).comp
      ((actual_CT08_retained_clock_homotopy x d G true t).comp (ct08PrismEndpoint Circle 1)) =
      (sigmaCT08OutgoingMap x d G).comp (ct08OutgoingAttachingCircle x d G t) := by
  apply ContinuousMap.ext
  exact fun θ => actual_CT08_retained_clock_outgoing_attachment x d G θ t

private theorem chain_apply_comp {L M N : Type} [TopologicalSpace L] [TopologicalSpace M]
    [TopologicalSpace N] (j : ℕ) (f : C(L,M)) (g : C(M,N)) (a : Chain j L) :
    (integralSingularChainMap (g.comp f)).f j a =
      (integralSingularChainMap g).f j ((integralSingularChainMap f).f j a) :=
  ConcreteCategory.congr_hom
    (congrArg (fun q => HomologicalComplex.Hom.f q j) (integralSingularChainMap_comp f g)) a

/-- The arbitrary GIVEN original chain, with the actual two clock prisms
added (not replaced by a canonical annular cycle), has literally the two
physical signed integral boundary chains in the same original Sigma. -/
theorem actual_CT08_exact_given_chain_at_both_physical_seams
    (z : Chain 2 P) (orig : SourceFundamentalCycle d.disk z) (ti tout : T) :
    ∃ a₀ a₁ : Chain 1 Circle,
      (integralSingularChains Circle).d 1 0 a₀ = 0 ∧ (integralSingularChains Circle).d 1 0 a₁ = 0 ∧
      ∃ p₀ p₁ : Chain 2 R,
      let b : Chain 2 R := (integralSingularChainMap (ct08OriginalCoreLift x d G)).f 2 z + p₀ + p₁
      (∃ L : Set R, IsCompact L ∧ SupportedIn 2 L b) ∧
      (integralSingularChains Y).d 2 1 ((integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 2 b) =
        (integralSingularChainMap ((sigmaCT08IncomingMap x d G).comp (ct08IncomingAttachingCircle x d G ti))).f 1 a₀ +
        (integralSingularChainMap ((sigmaCT08OutgoingMap x d G).comp (ct08OutgoingAttachingCircle x d G tout))).f 1 a₁ := by
  let i := ct08OriginalCoreLift x d G
  let f := sigmaCT08RetainedMap x d G
  let h₀ := actual_CT08_retained_clock_homotopy x d G false ti
  let h₁ := actual_CT08_retained_clock_homotopy x d G true tout
  obtain ⟨a₀,a₁,d₀,d₁,hz⟩ := original_CT08_boundary_exact_physical_angular_cycles x d z orig
  obtain ⟨p₀,hp₀⟩ := actual_CT08_prism_boundary_clock_transport h₀ a₀ d₀
  obtain ⟨p₁,hp₁⟩ := actual_CT08_prism_boundary_clock_transport h₁ a₁ d₁
  refine ⟨a₀,a₁,d₀,d₁,p₀,p₁,integral_chain_has_literal_compact_support 2 _,?_⟩
  dsimp only
  let k₀ := ct08OriginalSourceCircleMap x d false
  let k₁ := ct08OriginalSourceCircleMap x d true
  let v := (integralSingularChainMap i).f 2 z + p₀ + p₁
  have dInit : (integralSingularChains R).d 2 1 ((integralSingularChainMap i).f 2 z) =
      (integralSingularChainMap (i.comp k₀)).f 1 a₀ + (integralSingularChainMap (i.comp k₁)).f 1 a₁ := by
    have c := ConcreteCategory.congr_hom ((integralSingularChainMap i).comm 2 1) z
    change (integralSingularChains R).d 2 1 ((integralSingularChainMap i).f 2 z) =
      ((integralSingularChainMap i).f 1).hom ((integralSingularChains P).d 2 1 z) at c
    rw [hz,map_add] at c
    exact c.trans (congrArg₂ (· + ·) (chain_apply_comp 1 k₀ i a₀).symm (chain_apply_comp 1 k₁ i a₁).symm)
  have cut : (integralSingularChains R).d 2 1 v =
      (integralSingularChainMap (h₀.comp (ct08PrismEndpoint Circle 1))).f 1 a₀ +
      (integralSingularChainMap (h₁.comp (ct08PrismEndpoint Circle 1))).f 1 a₁ := by
    change ((integralSingularChains R).d 2 1).hom
      ((integralSingularChainMap i).f 2 z + p₀ + p₁) = _
    rw [map_add,map_add,dInit,hp₀,hp₁,
      ct08_start_agrees_with_lift x d G false ti,ct08_start_agrees_with_lift x d G true tout]
    abel
  have q := ConcreteCategory.congr_hom ((integralSingularChainMap f).comm 2 1) v
  change (integralSingularChains Y).d 2 1 ((integralSingularChainMap f).f 2 v) =
    ((integralSingularChainMap f).f 1).hom ((integralSingularChains R).d 2 1 v) at q
  rw [cut] at q
  have u₀ := chain_apply_comp 1 (h₀.comp (ct08PrismEndpoint Circle 1)) f a₀
  have u₁ := chain_apply_comp 1 (h₁.comp (ct08PrismEndpoint Circle 1)) f a₁
  rw [ct08_incoming_agrees_as_maps] at u₀
  rw [ct08_outgoing_agrees_as_maps] at u₁
  exact q.trans ((map_add ((integralSingularChainMap f).f 1).hom _ _).trans
    (congrArg₂ (· + ·) u₀.symm u₁.symm))

#print axioms actual_CT08_exact_given_chain_at_both_physical_seams
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
