import KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
The actual SOURCE representative and its literal reflected complement remain
different objects.  This file constructs the genuine complement map at the
explicitly transported basepoint and proves only the direction needed to
transport a cocycle coboundary back to the SAME SOURCE representation/fibre.
No metric, closed operator, signed index, preferred peripheral marking or
old WorkingDisk/Raw is transported or manufactured here.  A vanishing
supplier for the transported cocycle is still a separate obligation.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceBoundaryCocycleTransport

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts

theorem actualSource_endpoint_knot_eq (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    mk d.representative = mk (sourceEndpointRepresentative x.m) :=
  d.knot_eq.trans (actualKnot_eq_sourceEndpoint x.m x.hm)

/-- Endpoint of an actual identity-start ambient isotopy of the SOURCE class. -/
def actualSourceEndpointAmbient (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
  (Classical.choose ((mk_eq_mk_iff d.representative (sourceEndpointRepresentative x.m)).mp
    (actualSource_endpoint_knot_eq x d))).final

theorem actualSourceEndpointAmbient_range (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    actualSourceEndpointAmbient x d '' range d.representative =
      range (sourceEndpointRepresentative x.m) :=
  Classical.choose_spec ((mk_eq_mk_iff d.representative (sourceEndpointRepresentative x.m)).mp
    (actualSource_endpoint_knot_eq x d))

def actualSourceEndpointComplement (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Complement d.representative ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement (sourceEndpointRepresentative x.m) :=
  complementDiffeomorph (actualSourceEndpointAmbient x d) (actualSourceEndpointAmbient_range x d)

/-- A genuine diffeomorphism to the literal mirror, used solely for unsigned topology. -/
def actualSourceMirrorComplement (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Complement d.representative ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement (targetRepresentative x.m) :=
  (actualSourceEndpointComplement x d).trans (sourceEndpointTargetComplementDiffeomorph x.m)

theorem actualSourceMirrorComplement_point (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : Complement d.representative) :
    (actualSourceMirrorComplement x d p : S3) =
      KnotHolonomy.Family.TwoTermRationalNumerator.spherePlaneMirror
        (actualSourceEndpointAmbient x d (p : S3)) := rfl

/-- The target basepoint is the image of the actual SOURCE basepoint. -/
def actualSourceMirrorBasedEquiv (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : Complement d.representative) :
    FundamentalGroup (Complement d.representative) p ≃*
      FundamentalGroup (Complement (targetRepresentative x.m)) (actualSourceMirrorComplement x d p) :=
  groupEquivOfHomeomorph (actualSourceMirrorComplement x d).toHomeomorph p

theorem actualSourceMirrorBasedEquiv_map (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : Complement d.representative) (g : FundamentalGroup (Complement d.representative) p) :
    actualSourceMirrorBasedEquiv x d p g =
      FundamentalGroup.map
        ⟨actualSourceMirrorComplement x d, (actualSourceMirrorComplement x d).continuous⟩ p g := rfl

section Cocycles
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℝ V]

/-- The same fibre action is precomposed with the inverse genuine group equivalence. -/
def transportedRepresentation (e : G ≃* H) (rho : Representation ℝ G V) :
    Representation ℝ H V := rho.comp e.symm.toMonoidHom

/-- Literal evaluation of the SAME original cocycle at the inverse image loop. -/
def transportedCocycle (e : G ≃* H) (rho : Representation ℝ G V)
    (tau : groupCohomology.cocycles₁ (Rep.of rho)) :
    groupCohomology.cocycles₁ (Rep.of (transportedRepresentation e rho)) := by
  refine ⟨fun h => tau (e.symm h), ?_⟩
  apply (groupCohomology.mem_cocycles₁_iff
    (A := Rep.of (transportedRepresentation e rho)) (fun h => tau (e.symm h))).mpr
  intro h k
  change tau (e.symm (h * k)) = rho (e.symm h) (tau (e.symm k)) + tau (e.symm h)
  have ht := (groupCohomology.mem_cocycles₁_iff (A := Rep.of rho)
    (tau : G → Rep.of rho)).mp tau.property
    (e.symm h) (e.symm k)
  simpa only [map_mul] using ht

theorem transportedCocycle_apply (e : G ≃* H) (rho : Representation ℝ G V)
    (tau : groupCohomology.cocycles₁ (Rep.of rho)) (h : H) :
    transportedCocycle e rho tau h = tau (e.symm h) := rfl

/-- Coboundary witnesses transfer unchanged; no new field or new cocycle is chosen. -/
theorem transported_class_zero_iff (e : G ≃* H) (rho : Representation ℝ G V)
    (tau : groupCohomology.cocycles₁ (Rep.of rho)) :
    groupCohomology.H1π (Rep.of (transportedRepresentation e rho))
        (transportedCocycle e rho tau) = 0 ↔
      groupCohomology.H1π (Rep.of rho) tau = 0 := by
  rw [groupCohomology.H1π_eq_zero_iff, groupCohomology.H1π_eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    funext g
    change rho g v - v = tau g
    have h := congrFun hv (e g)
    change rho (e.symm (e g)) v - v = tau (e.symm (e g)) at h
    simpa only [e.symm_apply_apply] using h
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    funext h
    exact congrFun hv (e.symm h)

/-- The affine endpoint action fixes v exactly when -v is a coboundary witness. -/
theorem class_zero_iff_affine_fixed (rho : Representation ℝ G V)
    (tau : groupCohomology.cocycles₁ (Rep.of rho)) :
    groupCohomology.H1π (Rep.of rho) tau = 0 ↔
      ∃ v : V, ∀ g : G, rho g v + tau g = v := by
  rw [groupCohomology.H1π_eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    intro g
    have h := congrFun hv g
    change rho g v - v = tau g at h
    rw [map_neg, ←h]
    abel
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    funext g
    change rho g (-v) - (-v) = tau g
    rw [map_neg]
    have h := hv g
    calc
      -(rho g v) - (-v) = v - rho g v := by abel
      _ = (rho g v + tau g) - rho g v := congrArg (fun z => z - rho g v) h.symm
      _ = tau g := by abel

end Cocycles

/-- The actual based SOURCE class is the final conclusion of this transport.
The vanishing premise is an output still to be proved, never a new task Input. -/
theorem actualSource_class_zero_of_transported
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : Complement d.representative)
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (rho : Representation ℝ (FundamentalGroup (Complement d.representative) p) V)
    (tau : groupCohomology.cocycles₁ (Rep.of rho))
    (hzero : groupCohomology.H1π
      (Rep.of (transportedRepresentation (actualSourceMirrorBasedEquiv x d p) rho))
      (transportedCocycle (actualSourceMirrorBasedEquiv x d p) rho tau) = 0) :
    groupCohomology.H1π (Rep.of rho) tau = 0 :=
  (transported_class_zero_iff (actualSourceMirrorBasedEquiv x d p) rho tau).mp hzero

#print axioms actualSource_endpoint_knot_eq
#print axioms actualSourceEndpointAmbient_range
#print axioms actualSourceMirrorComplement_point
#print axioms actualSourceMirrorBasedEquiv_map
#print axioms transportedCocycle
#print axioms transported_class_zero_iff
#print axioms class_zero_iff_affine_fixed
#print axioms actualSource_class_zero_of_transported

end KnotHolonomy.ContractRevision20261109.SourceBoundaryCocycleTransport
