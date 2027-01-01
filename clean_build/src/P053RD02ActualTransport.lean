import P053RD02ActualCoefficients
import NativePacketStage

/-! Full degree-0..3 transport over the unchanged original boundary atlas.
Its colour maps are extracted from the existing actual boundary transport;
all alternating tangent slots use the original inverse derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxErrors 100
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RD02Actual
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open P038Geometry P037OriginalFlat P046.ExteriorSymbol P046.BoundaryExteriorCoordinates
open P046RD02 NativeEuclideanL2 NativeCompactTestStages

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor
local notation "α" => nativeColour x d S hS hAb anchor
local notation "F" => fixedCoordinates x d S hS hAb anchor side
local notation "T" => BoundaryActualTransport.transport S hS side

def colourInjection : HilbertSU2 →L[ℝ] BoundaryActualTransport.Fiber :=
  ContinuousLinearMap.inl ℝ HilbertSU2 (BoundaryI01Atlas.E3 →L[ℝ] HilbertSU2)
def colourProjection : BoundaryActualTransport.Fiber →L[ℝ] HilbertSU2 :=
  ContinuousLinearMap.fst ℝ HilbertSU2 (BoundaryI01Atlas.E3 →L[ℝ] HilbertSU2)

def actualColourDeck (i : (A).Chart) (k : ZMod ((A).order i)) (z : (A).Model) : F0 →L[ℝ] F0 :=
  ((α).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (colourProjection.comp (((T).deck i k z).comp
      (colourInjection.comp (α).toContinuousLinearEquiv.toContinuousLinearMap)))

def actualColourArrow (a : (A).Arrow) (z : (A).Model) : F0 →L[ℝ] F0 :=
  ((α).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (colourProjection.comp (((T).overlap a z).comp
      (colourInjection.comp (α).toContinuousLinearEquiv.toContinuousLinearMap)))

theorem actualColourDeck_scalar (i : (A).Chart) (k : ZMod ((A).order i))
    (z : (A).Model) (v : F0) :
    α (actualColourDeck x d S hS hAb anchor side i k z v) =
      ((T).deck i k z (α v,0)).1 := (α).apply_symm_apply _

theorem actualColourArrow_scalar (a : (A).Arrow) (z : (A).Model) (v : F0) :
    α (actualColourArrow x d S hS hAb anchor side a z v) =
      ((T).overlap a z (α v,0)).1 := (α).apply_symm_apply _

/-- The literal original full-chart 056 deck action. Its charge is the
ell of the original chart, and its root of unity is the original native
deck root. The ordinary charts have their original trivial deck action. -/
def originalDeckColour : (i : (A).Chart) → ZMod ((A).order i) →
    HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2
  | .inl _, k => gaugeIsometry (CompatibleCover.deckGauge
      (BoundaryActualFullChart.originalChart S side 1).ell
      (BoundaryI01Atlas.deckRoot n hS.metric.1.ne' k))
  | .inr _, _ => LinearIsometryEquiv.refl ℝ HilbertSU2

/-- The actual scalar part is read through that same original charge and
deck root, rather than through a freely supplied character. -/
theorem actualColourDeck_original (i : (A).Chart) (k : ZMod ((A).order i))
    (z : (A).Model) (v : F0) :
    α (actualColourDeck x d S hS hAb anchor side i k z v) =
      originalDeckColour x d S hS side i k (α v) := by
  rw [actualColourDeck_scalar]
  cases i with
  | inl c =>
    change (BoundaryActualTransport.pairTransport
      (gaugeIsometry (CompatibleCover.deckGauge
        (BoundaryActualFullChart.originalChart S side 1).ell
        (BoundaryI01Atlas.deckRoot n hS.metric.1.ne' k)))
      (BoundaryI01Atlas.fullDeck n hS.metric.1.ne' k) (α v,0)).1 = _
    exact BoundaryActualTransport.pairTransport_scalar _ _ _
  | inr p => rfl

/-- The overlap colour is also the literal original chart/mixed-chart
transition, before extending it to all alternating tangent slots. -/
theorem actualColourArrow_original (a : (A).Arrow) (z : (A).Model) (v : F0) :
    α (actualColourArrow x d S hS hAb anchor side a z v) =
      BoundaryActualTransport.overlapColour S hS side a z (α v) := by
  rw [actualColourArrow_scalar]
  exact BoundaryActualTransport.pairTransport_scalar
    (BoundaryActualTransport.overlapColour S hS side a z)
    (BoundaryI01Atlas.arrowDerivative (BoundaryActualAtlas.arrow S hS side a) z) (α v,0)

def gradedPull (G : F0 →L[ℝ] F0) (D : (A).Model ≃L[ℝ] (A).Model) :
    ActualGraded x d S hS hAb anchor side →ₗ[ℝ] ActualGraded x d S hS hAb anchor side where
  toFun form q := G.compContinuousAlternatingMap
    ((form q).compContinuousLinearMap D.symm.toContinuousLinearMap)
  map_add' a b := by
    funext q
    ext v
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe,Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,Pi.add_apply,
      ContinuousAlternatingMap.add_apply,map_add]
  map_smul' r a := by
    funext q
    ext v
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe,Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply,map_smul,RingHom.id_apply]

def fullTensorPull (G : F0 →L[ℝ] F0) (D : (A).Model ≃L[ℝ] (A).Model) :
    NativeE 24 →L[ℝ] NativeE 24 :=
  (((F).toLinearMap.comp (gradedPull x d S hS hAb anchor side G D)).comp
    (F).symm.toLinearMap).toContinuousLinearMap

theorem fullTensorPull_all_degrees (G : F0 →L[ℝ] F0)
    (D : (A).Model ≃L[ℝ] (A).Model) (v : NativeE 24) (q : ℕ)
    (w : Fin q → (A).Model) :
    (F).symm (fullTensorPull x d S hS hAb anchor side G D v) q w =
      G ((F).symm v q (fun j => D.symm (w j))) := by
  change (F).symm (F (gradedPull x d S hS hAb anchor side G D ((F).symm v))) q w = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

def actualFullTransport : NativeLinearTransport A (fun _ => NativeE 24) where
  deck i k z := fullTensorPull x d S hS hAb anchor side
    (actualColourDeck x d S hS hAb anchor side i k z) ((A).deckDerivative i k z)
  overlap a z := fullTensorPull x d S hS hAb anchor side
    (actualColourArrow x d S hS hAb anchor side a z) ((A).derivative a z)

theorem actualFullTransport_deck (i : (A).Chart) (k : ZMod ((A).order i))
    (z : (A).Model) (v : NativeE 24) (q : ℕ) (w : Fin q → (A).Model) :
    (F).symm ((actualFullTransport x d S hS hAb anchor side).deck i k z v) q w =
      actualColourDeck x d S hS hAb anchor side i k z
        ((F).symm v q (fun j => ((A).deckDerivative i k z).symm (w j))) :=
  fullTensorPull_all_degrees x d S hS hAb anchor side _ _ v q w

theorem actualFullTransport_arrow (a : (A).Arrow) (z : (A).Model)
    (v : NativeE 24) (q : ℕ) (w : Fin q → (A).Model) :
    (F).symm ((actualFullTransport x d S hS hAb anchor side).overlap a z v) q w =
      actualColourArrow x d S hS hAb anchor side a z
        ((F).symm v q (fun j => ((A).derivative a z).symm (w j))) :=
  fullTensorPull_all_degrees x d S hS hAb anchor side _ _ v q w

theorem actualFullTransport_deck_original (i : (A).Chart) (k : ZMod ((A).order i))
    (z : (A).Model) (v : NativeE 24) (q : ℕ) (w : Fin q → (A).Model) :
    α ((F).symm ((actualFullTransport x d S hS hAb anchor side).deck i k z v) q w) =
      originalDeckColour x d S hS side i k
        (α ((F).symm v q (fun j => ((A).deckDerivative i k z).symm (w j)))) := by
  rw [actualFullTransport_deck]
  exact actualColourDeck_original x d S hS hAb anchor side i k z _

theorem actualFullTransport_arrow_original (a : (A).Arrow) (z : (A).Model)
    (v : NativeE 24) (q : ℕ) (w : Fin q → (A).Model) :
    α ((F).symm ((actualFullTransport x d S hS hAb anchor side).overlap a z v) q w) =
      BoundaryActualTransport.overlapColour S hS side a z
        (α ((F).symm v q (fun j => ((A).derivative a z).symm (w j)))) := by
  rw [actualFullTransport_arrow]
  exact actualColourArrow_original x d S hS hAb anchor side a z _

#print axioms actualColourDeck_scalar
#print axioms actualColourArrow_scalar
#print axioms actualColourDeck_original
#print axioms actualColourArrow_original
#print axioms actualFullTransport_deck
#print axioms actualFullTransport_arrow
#print axioms actualFullTransport_deck_original
#print axioms actualFullTransport_arrow_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RD02Actual
