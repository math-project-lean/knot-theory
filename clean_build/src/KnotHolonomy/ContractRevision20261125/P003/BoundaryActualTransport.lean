import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualAtlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMixedColour

/-! Literal colour and cotangent transport on the actual S-dependent atlas.
The scalar is first and the tangential covector is second. Every covector
slot transforms by the inverse of the actual native chart derivative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualTransport
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SU2HilbertTrace CompatibleCover
open BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualAtlas BoundaryActualColourTransition

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3
abbrev Fiber := HilbertSU2 × (E3 →L[ℝ] HilbertSU2)

def charge (S : ASDSetup.Raw.{u} d n omega) (side : Bool) : ℕ := (originalChart S side 1).ell

theorem charge_integrality (S : ASDSetup.Raw.{u} d n omega) (side : Bool) :
    (n : ℝ)*omega = charge S side := (originalChart S side 1).original_cover_integrality

theorem chart_charge (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (c : Circle) :
    (originalChart S side c).ell = charge S side := by
  apply Nat.cast_injective (R := ℝ)
  exact (originalChart S side c).original_cover_integrality.symm.trans (charge_integrality S side)

def pairTransportLinear (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) (D : E3 ≃L[ℝ] E3) :
    Fiber →ₗ[ℝ] Fiber where
  toFun u := (G u.1, G.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (u.2.comp D.symm.toContinuousLinearMap))
  map_add' u v := by
    apply Prod.ext
    · exact G.map_add _ _
    · apply ContinuousLinearMap.ext
      intro w
      change G (u.2 (D.symm w)+v.2 (D.symm w)) = _
      exact G.map_add _ _
  map_smul' r u := by
    apply Prod.ext
    · exact G.map_smul _ _
    · apply ContinuousLinearMap.ext
      intro w
      change G (r • u.2 (D.symm w)) = _
      exact G.map_smul _ _

def pairTransport (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) (D : E3 ≃L[ℝ] E3) :
    Fiber →L[ℝ] Fiber := (pairTransportLinear G D).toContinuousLinearMap

theorem pairTransport_scalar (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (u : Fiber) : (pairTransport G D u).1 = G u.1 := rfl

theorem pairTransport_covector (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (u : Fiber) (v : E3) :
    (pairTransport G D u).2 v = G (u.2 (D.symm v)) := rfl

theorem pairTransport_covector_pullback (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (u : Fiber) (v : E3) :
    (pairTransport G D u).2 (D v) = G (u.2 v) := by
  rw [pairTransport_covector,D.symm_apply_apply]

theorem pairTransport_inverse (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    pairTransport G.symm D.symm (pairTransport G D u) = u := by
  apply Prod.ext
  · exact G.symm_apply_apply u.1
  · apply ContinuousLinearMap.ext
    intro v
    change G.symm (G (u.2 (D.symm (D v)))) = u.2 v
    rw [D.symm_apply_apply,G.symm_apply_apply]

def overlapColour (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    BoundaryActualAtlas.Transition S hS side → E3 → HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2
  | .regular _ _, _ => LinearIsometryEquiv.refl ℝ HilbertSU2
  | .full c c' F, x => actualTransition S.bundle F
      (fullLift S hS side c).reverse (fullLift S hS side c').reverse (lift S hS side c x)
  | .outward c _, x => (BoundaryActualMixedColour.colour S hS side c x).symm
  | .inward c p y hy, x => BoundaryActualMixedColour.colour S hS side c
      ((inverseArrowAt (outward S hS side c p) y hy).toFun x)

def transport (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    NativeLinearTransport (atlas S hS side) (fun _ => Fiber) where
  deck := fun i => match i with
    | .inl _ => fun g _ => pairTransport (gaugeIsometry (deckGauge (charge S side)
        (deckRoot n hS.metric.1.ne' g))) (fullDeck n hS.metric.1.ne' g)
    | .inr _ => fun _ _ => ContinuousLinearMap.id ℝ Fiber
  overlap := fun a x => pairTransport (overlapColour S hS side a x)
    (arrowDerivative (arrow S hS side a) x)

theorem overlap_scalar (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : (atlas S hS side).Arrow) (x : E3) (u : Fiber) :
    ((transport S hS side).overlap a x u).1 = overlapColour S hS side a x u.1 := rfl

theorem overlap_covector (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : (atlas S hS side).Arrow) (x : E3) (u : Fiber) (v : E3) :
    ((transport S hS side).overlap a x u).2 ((atlas S hS side).derivative a x v) =
      overlapColour S hS side a x (u.2 v) :=
  pairTransport_covector_pullback _ _ _ _

#print axioms chart_charge
#print axioms transport
#print axioms overlap_covector

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualTransport
