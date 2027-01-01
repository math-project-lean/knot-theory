import P046CompositionBoundaryPhysical

/-! The fixed original Cartan/LOWER orthogonal projection in InitialFibre.
This fibre algebra is independent of the RD02 boundary-chart representation.
A chartwise bundle projector still needs its original transport readback. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RootFibre
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open P037OriginalFlat P046RD02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
local notation "F0" => InitialFibre x d S hS hAb anchor

def rootCoordinatesLinear : NativeE 3 →ₗ[ℝ] NativeE 3 where
  toFun v := WithLp.toLp 2 (fun j => if j = 0 then 0 else v j)
  map_add' v w := by
    apply PiLp.ext
    intro j
    by_cases h : j = 0 <;> simp [h]
  map_smul' r v := by
    apply PiLp.ext
    intro j
    by_cases h : j = 0 <;> simp [h]

def rootCoordinates : NativeE 3 →L[ℝ] NativeE 3 :=
  rootCoordinatesLinear.toContinuousLinearMap

theorem rootCoordinates_apply (v : NativeE 3) (j : Fin 3) :
    rootCoordinates v j = if j = 0 then 0 else v j := rfl

theorem rootCoordinates_idempotent (v : NativeE 3) :
    rootCoordinates (rootCoordinates v) = rootCoordinates v := by
  apply PiLp.ext
  intro j
  by_cases h : j = 0 <;> simp [rootCoordinates_apply,h]

theorem rootCoordinates_selfAdjoint (v w : NativeE 3) :
    inner ℝ (rootCoordinates v) w = inner ℝ v (rootCoordinates w) := by
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = 0 <;> simp [rootCoordinates_apply,h]

def originalRootFibre : F0 →L[ℝ] F0 :=
  (originalColour x d S hS hAb anchor).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
    (rootCoordinates.comp
      (originalColour x d S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap)

theorem originalRootFibre_coordinates (v : F0) :
    originalColour x d S hS hAb anchor (originalRootFibre x d S hS hAb anchor v) =
      rootCoordinates (originalColour x d S hS hAb anchor v) := by
  exact (originalColour x d S hS hAb anchor).apply_symm_apply _

theorem originalRootFibre_idempotent (v : F0) :
    originalRootFibre x d S hS hAb anchor (originalRootFibre x d S hS hAb anchor v) =
      originalRootFibre x d S hS hAb anchor v := by
  apply (originalColour x d S hS hAb anchor).injective
  simp only [originalRootFibre_coordinates,rootCoordinates_idempotent]

theorem originalRootFibre_selfAdjoint (v w : F0) :
    inner ℝ (originalRootFibre x d S hS hAb anchor v) w =
      inner ℝ v (originalRootFibre x d S hS hAb anchor w) := by
  calc
    _ = inner ℝ (originalColour x d S hS hAb anchor
        (originalRootFibre x d S hS hAb anchor v))
        (originalColour x d S hS hAb anchor w) :=
      ((originalColour x d S hS hAb anchor).inner_map_map _ _).symm
    _ = inner ℝ (originalColour x d S hS hAb anchor v)
        (originalColour x d S hS hAb anchor
          (originalRootFibre x d S hS hAb anchor w)) := by
      rw [originalRootFibre_coordinates,originalRootFibre_coordinates]
      exact rootCoordinates_selfAdjoint _ _
    _ = _ := (originalColour x d S hS hAb anchor).inner_map_map _ _

theorem originalRootFibre_Cartan_zero (v : F0) :
    originalColour x d S hS hAb anchor (originalRootFibre x d S hS hAb anchor v) 0 = 0 := by
  rw [originalRootFibre_coordinates,rootCoordinates_apply,if_pos rfl]

theorem originalRootFibre_LOWER_readback (v : F0) (j : Fin 3) (hj : j ≠ 0) :
    originalColour x d S hS hAb anchor (originalRootFibre x d S hS hAb anchor v) j =
      originalColour x d S hS hAb anchor v j := by
  rw [originalRootFibre_coordinates,rootCoordinates_apply,if_neg hj]

theorem originalRootFibre_fixes (v : F0)
    (hv : originalColour x d S hS hAb anchor v 0 = 0) :
    originalRootFibre x d S hS hAb anchor v = v := by
  apply (originalColour x d S hS hAb anchor).injective
  rw [originalRootFibre_coordinates]
  apply PiLp.ext
  intro j
  by_cases hj : j = 0
  · subst j
    rw [rootCoordinates_apply,if_pos rfl,hv]
  · rw [rootCoordinates_apply,if_neg hj]

#print axioms rootCoordinates_idempotent
#print axioms rootCoordinates_selfAdjoint
#print axioms originalRootFibre_coordinates
#print axioms originalRootFibre_idempotent
#print axioms originalRootFibre_selfAdjoint
#print axioms originalRootFibre_Cartan_zero
#print axioms originalRootFibre_LOWER_readback
#print axioms originalRootFibre_fixes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RootFibre
