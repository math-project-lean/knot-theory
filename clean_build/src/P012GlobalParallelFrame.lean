import P012IncomingFrame
import P012OutgoingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)

/-- The two original product-collar domains, retaining their literal points.
The tag distinguishes the original false/incoming and true/outgoing ends. -/
abbrev OriginalTwoCollarPoint :=
  P012IncomingFrame.IncomingPuncturedCollarParameters x d ⊕ ActualOutgoingFilledSeam x d n

/-- Every value is an original physical fibre: the incoming bundle fibre or
the outgoing two-stratum physical fibre. No cap-ball fibre is introduced. -/
def originalTwoCollarFibre (z : OriginalTwoCollarPoint x d (n:=n)) : Type _ :=
  match z with
  | .inl p => Fiber S.bundle
      (P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion p)
  | .inr q => actualFullPhysicalFibre x d S hS hAb anchor q

/-- One global frame on the two original enlarged product collars. The
initial physical fibre and anchor were fixed before the late reduction input.
The incoming coordinate identification is the original initialFrame. -/
def GG27GlobalFrame (hR : ReductionEndCondition S.bundle S.normalReduction)
    (z : OriginalTwoCollarPoint x d (n:=n)) :
    V S hS hAb anchor ≃ originalTwoCollarFibre x d S hS hAb anchor z :=
  match z with
  | .inl p => (initialFrame S hS hAb anchor).symm.toEquiv.trans
      (P012IncomingFrame.frame x d S hS anchor hR hAb p).toEquiv
  | .inr q => outgoingFrame x d S hS hAb hPositive anchor D20 q

theorem GG27GlobalFrame_incoming (hR : ReductionEndCondition S.bundle S.normalReduction)
    (p : P012IncomingFrame.IncomingPuncturedCollarParameters x d)
    (v : V S hS hAb anchor) :
    GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR (.inl p) v =
      P012IncomingFrame.frame x d S hS anchor hR hAb p
        ((initialFrame S hS hAb anchor).symm v) := rfl

theorem GG27GlobalFrame_outgoing (hR : ReductionEndCondition S.bundle S.normalReduction)
    (q : ActualOutgoingFilledSeam x d n) (v : V S hS hAb anchor) :
    GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR (.inr q) v =
      (GG25Data.ofActual x d S hS hAb hPositive anchor D20).frame q v := rfl

theorem GG27GlobalFrame_inverse (hR : ReductionEndCondition S.bundle S.normalReduction)
    (z : OriginalTwoCollarPoint x d (n:=n)) (v : V S hS hAb anchor) :
    (GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR z).symm
      (GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR z v)=v :=
  (GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR z).symm_apply_apply v

theorem GG27GlobalFrame_right_inverse (hR : ReductionEndCondition S.bundle S.normalReduction)
    (z : OriginalTwoCollarPoint x d (n:=n))
    (v : originalTwoCollarFibre x d S hS hAb anchor z) :
    GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR z
      ((GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR z).symm v)=v :=
  (GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR z).apply_symm_apply v

/-- Exact original strict-tail Cartan supplier, with the same S/hS/hAb. -/
def GG27OriginalStrictTailInput (p : Completion.Surface d.disk)
    (z : Model 4) (hz : z∈actualStrictTail S p) : GG15Data S hS p z :=
  GG15Data.ofActual S hS hAb p z hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27GlobalFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27OriginalStrictTailInput
