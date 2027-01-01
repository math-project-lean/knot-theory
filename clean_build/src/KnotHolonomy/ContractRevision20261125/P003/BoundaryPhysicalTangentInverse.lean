import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreMatching

/-! The inverse of the actual physical-cover tangent map on the punctured
part of each full chart. It is constructed from genuine retained coordinate
maps and the actual outward arrow, with exact two-sided inverse identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalTangentInverse
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualMixedColour
open BoundaryActualCoreRecovery BoundaryActualCoreMatching
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def centerForward (Y : Representative) (p : Complement Y) : TangentSpace (𝓡 3) p ≃L[ℝ] E3 :=
  ((PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ,E3) ∞
      (regularChartPartial Y p) (mem_chart_source E3 p)).mfderivToContinuousLinearEquiv
      (by simp)).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart Y p p))

theorem centerForward_apply (Y : Representative) (p : Complement Y) (v : TangentSpace (𝓡 3) p) :
    centerForward Y p v = chartForward Y p (⟨p,v⟩ : TangentBundle (𝓡 3) (Complement Y)) := rfl

def rhoEquiv (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) :
    TangentSpace (𝓡 3) (physicalPoint S side c x) ≃L[ℝ] E3 :=
  (centerForward _ (physicalPoint S side c x)).trans
    (arrowDerivative (outward S hS side c (physicalPoint S side c x)) x).symm

def rho (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) :
    TangentSpace (𝓡 3) (physicalPoint S side c x) →L[ℝ] E3 :=
  (rhoEquiv S hS side c x).toContinuousLinearMap

theorem rho_physicalTangent (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x v : E3) (hx : x ∈ regularDomain S hS side c) :
    rho S hS side c x (physicalTangent S side c x v) = v := by
  let p := physicalPoint S side c x
  let a := outward S hS side c p
  have ha : x ∈ a.domain := outward_center S hS side c x hx
  have ht := congrArg (chartForward (ASDGeometry.endKnot (K := K) side) p)
    (outward_tangentMap S hS side c p x v hx ha)
  rw [chartForward_inverse _ p _ _ (a.mapsTo ha)] at ht
  change arrowDerivative a x v = centerForward _ p (physicalTangent S side c x v) at ht
  change (arrowDerivative a x).symm (centerForward _ p (physicalTangent S side c x v)) = v
  rw [← ht,ContinuousLinearEquiv.symm_apply_apply]

theorem physicalTangent_rho (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c)
    (v : TangentSpace (𝓡 3) (physicalPoint S side c x)) :
    physicalTangent S side c x (rho S hS side c x v) = v := by
  apply (rhoEquiv S hS side c x).injective
  exact rho_physicalTangent S hS side c x (rho S hS side c x v) hx

theorem rho_fixed_chart (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain)
    (v : TangentSpace (𝓡 3) (physicalPoint S side c x)) :
    rho S hS side c x v = (arrowDerivative (outward S hS side c p) x).symm
      (chartForward _ p (⟨physicalPoint S side c x,v⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))) := by
  apply (arrowDerivative (outward S hS side c p) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have ht := congrArg (chartForward (ASDGeometry.endKnot (K := K) side) p)
    (outward_tangentMap S hS side c p x (rho S hS side c x v) hx ha)
  rw [chartForward_inverse _ p _ _ ((outward S hS side c p).mapsTo ha)] at ht
  change arrowDerivative (outward S hS side c p) x (rho S hS side c x v) =
    chartForward _ p (⟨physicalPoint S side c x,
      physicalTangent S side c x (rho S hS side c x v)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side))) at ht
  rwa [physicalTangent_rho S hS side c x hx v] at ht

#print axioms rho_physicalTangent
#print axioms physicalTangent_rho
#print axioms rho_fixed_chart
end KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalTangentInverse
