import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IntegralToAbsolute
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02
open DG01.RationalCap PD04 PD05 PD06
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

local notation "Y" => OriginalSigma x d G
local notation "Z" => (integralSingularChains (originalSurfacePortion x d G)).X 2
local notation "A" => (integralSingularChains physicalIncomingDisk).X 2
local notation "B" => (integralSingularChains (outgoingParameterOpen x d)).X 2

def sigmaCT08IntCycle (z : Z) (i : A) (o : B)
    (cy : (integralSingularChains (Y)).d 2 1 (sigmaCT08ClosedChain x d G z i o) = 0) :
    IntTwoCycle (Y) := ⟨sigmaCT08ClosedChain x d G z i o, by
      change (integralSingularChains (Y)).d 2 ((ComplexShape.down ℕ).next 2) _ = 0
      rw [ChainComplex.next_nat_succ 1]
      exact cy⟩

def sigmaCT08PositiveRetainedSeed (z : Z) (q : Y)
    (target : supportH 2 ({q} : Set (Y))) : Prop :=
  (∀ y, sigmaCT08IncomingMap x d G y ≠ q) ∧
  (∀ y, sigmaCT08OutgoingMap x d G y ≠ q) ∧
  ∃ r : RelativeIntTwoCycle ({q}ᶜ),
    r.val = ((sigmaCT08IntegralProjection x d G ({q}ᶜ)).f 2).hom
      ((integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 2 z) ∧
    (integerToRationalRelativeH ({q}ᶜ) 2).hom
      (moduleHomologyClass ((integralRelativeChains ({q}ᶜ)).sc 2) r) = target

private theorem ct08ProjectedCycle_eq_retained (z : Z) (i : A) (o : B)
    (cy : (integralSingularChains (Y)).d 2 1 (sigmaCT08ClosedChain x d G z i o) = 0)
    (q : Y) (hi : ∀ y, sigmaCT08IncomingMap x d G y ≠ q)
    (ho : ∀ y, sigmaCT08OutgoingMap x d G y ≠ q)
    (r : RelativeIntTwoCycle ({q}ᶜ))
    (rr : r.val = ((sigmaCT08IntegralProjection x d G ({q}ᶜ)).f 2).hom
      ((integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 2 z)) :
    projectedIntTwoCycle ({q}ᶜ) (sigmaCT08IntCycle x d G z i o cy) = r := by
  apply Subtype.ext
  rw [nonnegIntTwoCycle_value,rr]
  exact sigmaCT08RetainedProjection x d G q hi ho z i o

private theorem intCycle_point_seed_to_rational {X : Type} [TopologicalSpace X]
    (q : X) (c : IntTwoCycle X) (r : RelativeIntTwoCycle ({q}ᶜ))
    (eq : projectedIntTwoCycle ({q}ᶜ) c = r) (target : supportH 2 ({q} : Set X))
    (positive : (integerToRationalRelativeH ({q}ᶜ) 2).hom
      (moduleHomologyClass ((integralRelativeChains ({q}ᶜ)).sc 2) r) = target) :
    (absoluteRestriction X 2 {q}).hom (rationalAbsoluteOfIntTwoCycle c) = target := by
  rw [rationalAbsoluteOfIntTwoCycle_point]
  change (integerToRationalRelativeH ({q}ᶜ) 2).hom
    (moduleHomologyClass ((integralRelativeChains ({q}ᶜ)).sc 2) (projectedIntTwoCycle ({q}ᶜ) c)) = target
  rw [eq]
  exact positive

def sigmaCT08AbsoluteClass (z : Z) (i : A) (o : B)
    (cy : (integralSingularChains (Y)).d 2 1 (sigmaCT08ClosedChain x d G z i o) = 0) :
    AbsoluteH (Y) 2 :=
  rationalAbsoluteOfIntTwoCycle (sigmaCT08IntCycle x d G z i o cy)

theorem sigmaCT08_point_readback (z : Z) (i : A) (o : B)
    (cy : (integralSingularChains (Y)).d 2 1 (sigmaCT08ClosedChain x d G z i o) = 0)
    (q : Y) (target : supportH 2 ({q} : Set (Y))) (h : sigmaCT08PositiveRetainedSeed x d G z q target) :
    (absoluteRestriction (Y) 2 {q}).hom (sigmaCT08AbsoluteClass x d G z i o cy) = target := by
  obtain ⟨hi,ho,r,rr,positive⟩ := h
  exact intCycle_point_seed_to_rational q _ r
    (ct08ProjectedCycle_eq_retained x d G z i o cy q hi ho r rr) target positive

#print axioms sigmaCT08_point_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
