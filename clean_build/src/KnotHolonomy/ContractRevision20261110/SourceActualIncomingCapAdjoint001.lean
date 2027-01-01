import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryDeck001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRadialProjection001
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
The ordinary adjoint bundle on the SAME fixed incoming radial-ball
complement of the existing two-cap base. Its cocycle is the actual original
boundary associated cocycle pulled back by literal q / norm(q), with no
replacement cap, connection, or holonomy premise. Its transition maps are
locally constant, and its fibre metrics are the actual retained trace metric.

This supplies the ordinary cap piece and precise local coordinates used
by the physical seam. Filled-axis charts and the equality with the original
positive isotropy are still separate original-frame obligations.
DRAFT_UNCOMPILED: same-source build and recursive owner audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Bundle Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingCapAdjoint001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDCharacteristicNumbers EndpointIndexContracts
open SourceActualTwoCapComplement SourceActualCapAssociatedAdjointCore
open SourceActualIncomingBoundaryGauge001 SourceActualIncomingBoundaryDeck001
open SourceActualIncomingRadialProjection001

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hAb : AbelianBoundary S) (hR : ReductionEndCondition S.bundle S.normalReduction)

/-- The actual original boundary cocycle on the fixed radial cap complement. -/
def incomingCapAdjointCore :
    VectorBundleCore ℝ incomingComplementOpen AdjointModel (ActualIncomingBoundaryCover nu) where
  baseSet a := incomingRadialProjection ⁻¹'
    (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).baseSet a
  isOpen_baseSet a := ((actualIncomingBoundaryAdjointCore S hS anchor hAb hR).isOpen_baseSet a).preimage
    incomingRadialProjection.continuous
  indexAt q := (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).indexAt
    (incomingRadialProjection q)
  mem_baseSet_at q := (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).mem_baseSet_at
    (incomingRadialProjection q)
  coordChange a b q := (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).coordChange a b
    (incomingRadialProjection q)
  coordChange_self a q hq v :=
    (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).coordChange_self a _ hq v
  continuousOn_coordChange a b :=
    ((actualIncomingBoundaryAdjointCore S hS anchor hAb hR).continuousOn_coordChange a b).comp
      incomingRadialProjection.continuous.continuousOn (fun _ h => h)
  coordChange_comp a b c q hq v :=
    (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).coordChange_comp a b c _ hq v

abbrev IncomingCapAdjointFiber : incomingComplementOpen → Type :=
  (incomingCapAdjointCore S hS anchor hAb hR).Fiber

instance incomingCapAdjointFiber_normedAddCommGroup (q : incomingComplementOpen) :
    NormedAddCommGroup (IncomingCapAdjointFiber S hS anchor hAb hR q) :=
  inferInstanceAs (NormedAddCommGroup AdjointModel)

instance incomingCapAdjointFiber_normedSpace (q : incomingComplementOpen) :
    NormedSpace ℝ (IncomingCapAdjointFiber S hS anchor hAb hR q) :=
  inferInstanceAs (NormedSpace ℝ AdjointModel)

instance incomingCapAdjointFiber_innerProductSpace (q : incomingComplementOpen) :
    InnerProductSpace ℝ (IncomingCapAdjointFiber S hS anchor hAb hR q) :=
  inferInstanceAs (InnerProductSpace ℝ AdjointModel)

instance incomingCapAdjointFiber_completeSpace (q : incomingComplementOpen) :
    CompleteSpace (IncomingCapAdjointFiber S hS anchor hAb hR q) :=
  inferInstanceAs (CompleteSpace AdjointModel)

theorem incomingCapAdjointCore_coordChange (a b : ActualIncomingBoundaryCover nu)
    (q : incomingComplementOpen) :
    (incomingCapAdjointCore S hS anchor hAb hR).coordChange a b q =
      (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).coordChange a b
        (incomingRadialProjection q) := rfl

theorem incomingCapAdjointCore_coordChange_norm (a b : ActualIncomingBoundaryCover nu)
    (q : incomingComplementOpen) (v : AdjointModel) :
    ‖(incomingCapAdjointCore S hS anchor hAb hR).coordChange a b q v‖=‖v‖ :=
  actualIncomingBoundaryAdjointCore_coordChange_norm S hS anchor hAb hR a b _ v

theorem incomingCapAdjointCore_coordChange_germ (a b : ActualIncomingBoundaryCover nu)
    (q : incomingComplementOpen)
    (hq : q ∈ (incomingCapAdjointCore S hS anchor hAb hR).baseSet a ∩
      (incomingCapAdjointCore S hS anchor hAb hR).baseSet b) :
    ∀ᶠ r in 𝓝 q, (incomingCapAdjointCore S hS anchor hAb hR).coordChange a b r =
      (incomingCapAdjointCore S hS anchor hAb hR).coordChange a b q := by
  have he := eventually_associatedCore_coordChange_eq (actualIncomingDeck_isQuotientCovering nu)
    (actualIncomingDeckRepresentation S hS anchor hAb hR) hq
  exact incomingRadialProjection.continuous.continuousAt.eventually he

/-- Genuine smooth bundle transitions on the actual incoming cap piece. -/
instance incomingCapAdjointCore_smooth :
    (incomingCapAdjointCore S hS anchor hAb hR).IsContMDiff (𝓡 4) ∞ where
  contMDiffOn_coordChange a b q hq :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (incomingCapAdjointCore_coordChange_germ S hS anchor hAb hR a b q hq)).contMDiffWithinAt

def actualIncomingCapPreferredBoundaryLift (q : incomingComplementOpen) : ActualIncomingBoundaryCover nu :=
  (incomingCapAdjointCore S hS anchor hAb hR).indexAt q

theorem actualIncomingCapPreferredBoundaryLift_projection (q : incomingComplementOpen) :
    actualIncomingBoundaryProjection nu (actualIncomingCapPreferredBoundaryLift S hS anchor hAb hR q) =
      incomingRadialProjection q :=
  Function.surjInv_eq (actualIncomingBoundaryProjection_surjective nu) (incomingRadialProjection q)

theorem incomingCapAdjointCore_localTriv_boundary (a : ActualIncomingBoundaryCover nu)
    (q : incomingComplementOpen) (v : IncomingCapAdjointFiber S hS anchor hAb hR q) :
    (((incomingCapAdjointCore S hS anchor hAb hR).localTriv a) ⟨q,v⟩).2 =
      (((actualIncomingBoundaryAdjointCore S hS anchor hAb hR).localTriv a)
        ⟨incomingRadialProjection q,v⟩).2 := rfl

#print axioms incomingCapAdjointCore
#print axioms incomingCapAdjointCore_coordChange_germ
#print axioms incomingCapAdjointCore_smooth
#print axioms actualIncomingCapPreferredBoundaryLift_projection
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingCapAdjoint001
