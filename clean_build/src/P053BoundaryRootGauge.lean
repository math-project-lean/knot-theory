import P053BoundaryPacketOriginal
import P053RootFibreSigned
import P053RD02ActualTransport

/-! The original physical root projection in the actual end-to-chart
gauge.  The overlap statements here are on the original punctured chart
domains.  Extension over the full native axis remains a separate producer. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function
open scoped Topology ContDiff InnerProductSpace

namespace P053.RootGaugeAlgebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def conjugate (e : V ≃ₗᵢ[ℝ] V) (P : V →L[ℝ] V) : V →L[ℝ] V :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugate_apply (e : V ≃ₗᵢ[ℝ] V) (P : V →L[ℝ] V) (v : V) :
    conjugate e P v = e (P (e.symm v)) := rfl

theorem conjugate_idempotent (e : V ≃ₗᵢ[ℝ] V) (P : V →L[ℝ] V)
    (hP : ∀ v, P (P v) = P v) (v : V) :
    conjugate e P (conjugate e P v) = conjugate e P v := by
  simp only [conjugate_apply,LinearIsometryEquiv.symm_apply_apply,hP]

theorem conjugate_selfAdjoint (e : V ≃ₗᵢ[ℝ] V) (P : V →L[ℝ] V)
    (hP : ∀ v w, inner ℝ (P v) w = inner ℝ v (P w)) (v w : V) :
    inner ℝ (conjugate e P v) w = inner ℝ v (conjugate e P w) := by
  rw [conjugate_apply,conjugate_apply]
  calc
    _ = inner ℝ (P (e.symm v)) (e.symm w) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        e.inner_map_map (P (e.symm v)) (e.symm w)
    _ = inner ℝ (e.symm v) (P (e.symm w)) := hP _ _
    _ = _ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (e.inner_map_map (e.symm v) (P (e.symm w))).symm

theorem conjugate_norm_le (e : V ≃ₗᵢ[ℝ] V) (P : V →L[ℝ] V)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (v : V) : ‖conjugate e P v‖ ≤ ‖v‖ := by
  rw [conjugate_apply,e.norm_map]
  exact (hP (e.symm v)).trans_eq (e.symm.norm_map v)

theorem conjugate_natural (e f : V ≃ₗᵢ[ℝ] V) (P T : V →L[ℝ] V)
    (hT : ∀ v, T (e v) = f v) (v : V) :
    conjugate f P (T v) = T (conjugate e P v) := by
  obtain ⟨w,rfl⟩ := e.surjective v
  simp only [hT,conjugate_apply,LinearIsometryEquiv.symm_apply_apply]
end P053.RootGaugeAlgebra

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053BoundaryRootGauge
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open P037OriginalFlat P046RD02 P053RD02Actual P053RootFibre
open P053.BoundaryPacketOriginal P053.RootGaugeAlgebra
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor
local notation "α" => nativeColour x d S hS hAb anchor

/-- The same original endColour inverse followed by correctedAtlasColour. -/
def colourGauge (i : (A).Chart) (z : (A).Model) : F0 ≃ₗᵢ[ℝ] F0 :=
  ((α).trans (bodyColor S hS side i z)).trans (α).symm

theorem colourGauge_read (i : (A).Chart) (z : (A).Model) (v : F0) :
    α (colourGauge x d S hS hAb anchor side i z v) = bodyColor S hS side i z (α v) := by
  change α ((α).symm _) = _
  exact (α).apply_symm_apply _

/-- Literal chartwise physical projector. Its all-axis smoothness is not
asserted merely by this pointwise definition. -/
def chartProjection (i : (A).Chart) (z : (A).Model) : F0 →L[ℝ] F0 :=
  conjugate (colourGauge x d S hS hAb anchor side i z)
    (originalRootFibre x d S hS hAb anchor)

theorem chartProjection_idempotent (i : (A).Chart) (z : (A).Model) (v : F0) :
    chartProjection x d S hS hAb anchor side i z
      (chartProjection x d S hS hAb anchor side i z v) =
      chartProjection x d S hS hAb anchor side i z v :=
  conjugate_idempotent _ _ (originalRootFibre_idempotent x d S hS hAb anchor) v

theorem chartProjection_selfAdjoint (i : (A).Chart) (z : (A).Model) (v w : F0) :
    inner ℝ (chartProjection x d S hS hAb anchor side i z v) w =
      inner ℝ v (chartProjection x d S hS hAb anchor side i z w) :=
  conjugate_selfAdjoint _ _ (originalRootFibre_selfAdjoint x d S hS hAb anchor) v w

theorem chartProjection_norm_le (i : (A).Chart) (z : (A).Model) (v : F0) :
    ‖chartProjection x d S hS hAb anchor side i z v‖ ≤ ‖v‖ :=
  conjugate_norm_le _ _ (originalRootFibre_norm_le x d S hS hAb anchor) v

theorem colourGauge_arrow (a : (A).Arrow) (z : (A).Model)
    (hz : z ∈ (A).arrowDomain a)
    (hp : z ∈ punctured S hS side ((A).sourceChart a)) (v : F0) :
    actualColourArrow x d S hS hAb anchor side a z
      (colourGauge x d S hS hAb anchor side ((A).sourceChart a) z v) =
      colourGauge x d S hS hAb anchor side ((A).targetChart a) ((A).arrow a z) v := by
  apply (α).injective
  rw [actualColourArrow_original,colourGauge_read,colourGauge_read]
  exact bodyColor_arrow S hS side a hz hp (α v)

theorem chartProjection_arrow (a : (A).Arrow) (z : (A).Model)
    (hz : z ∈ (A).arrowDomain a)
    (hp : z ∈ punctured S hS side ((A).sourceChart a)) (v : F0) :
    chartProjection x d S hS hAb anchor side ((A).targetChart a) ((A).arrow a z)
      (actualColourArrow x d S hS hAb anchor side a z v) =
      actualColourArrow x d S hS hAb anchor side a z
        (chartProjection x d S hS hAb anchor side ((A).sourceChart a) z v) :=
  conjugate_natural _ _ _ _ (colourGauge_arrow x d S hS hAb anchor side a z hz hp) v

#print axioms chartProjection_idempotent
#print axioms chartProjection_selfAdjoint
#print axioms chartProjection_norm_le
#print axioms colourGauge_arrow
#print axioms chartProjection_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053BoundaryRootGauge
