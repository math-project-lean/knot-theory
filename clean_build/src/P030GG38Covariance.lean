import P030GG38MeridianConnection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance gg38CovTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance gg38CovMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance gg38CovBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn Q.D7
local notation "A" => actualLowerCoordinates x d n S hS hAb anchor hn Q
local notation "AC" => actualLowerCoefficients x d n S hS hAb anchor hn Q

def arrowCoordinateChange (a : Q.D7.native.Arrow) :
    (F (Q.D7.native.sourceChart a) →L[ℝ] F (Q.D7.native.targetChart a)) →L[ℝ]
      (HilbertSU2 →L[ℝ] HilbertSU2) :=
  ((ContinuousLinearMap.compL ℝ HilbertSU2 (F (Q.D7.native.sourceChart a)) HilbertSU2).flip
      (A (Q.D7.native.sourceChart a)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ (F (Q.D7.native.sourceChart a)) (F (Q.D7.native.targetChart a)) HilbertSU2
      (A (Q.D7.native.targetChart a)).toContinuousLinearEquiv.toContinuousLinearMap)

def actualLowerArrow (a : Q.D7.native.Arrow) (z : E4) : HilbertSU2 →L[ℝ] HilbertSU2 :=
  arrowCoordinateChange x d n S hS hAb anchor hn Q a
    (((P).D28.model.native hS hAb).transition a z).toContinuousLinearMap

theorem actualLowerArrow_apply (a : Q.D7.native.Arrow) (z : E4)
    (b : F (Q.D7.native.sourceChart a)) :
    actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
      (A (Q.D7.native.sourceChart a) b) =
      A (Q.D7.native.targetChart a) (((P).D28.model.native hS hAb).transition a z b) := by
  change A (Q.D7.native.targetChart a)
    (((P).D28.model.native hS hAb).transition a z
      ((A (Q.D7.native.sourceChart a)).symm (A (Q.D7.native.sourceChart a) b))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem actualLowerArrow_derivative (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a) (v : E4) (b : F (Q.D7.native.sourceChart a)) :
    fderiv ℝ (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a) z v
      (A (Q.D7.native.sourceChart a) b) =
    A (Q.D7.native.targetChart a)
      (fderiv ℝ (fun y => (((P).D28.model.native hS hAb).transition a y).toContinuousLinearMap) z v b) := by
  let G := fun y => (((P).D28.model.native hS hAb).transition a y).toContinuousLinearMap
  have hG : DifferentiableAt ℝ G z :=
    ((((P).D28.model.native hS hAb).transition_smooth a).contDiffAt
      ((Q.D7.native.arrowDomain_open a).mem_nhds hz)).differentiableAt (by simp)
  have hd := ((arrowCoordinateChange x d n S hS hAb anchor hn Q a).hasFDerivAt.comp z
    hG.hasFDerivAt).fderiv
  change fderiv ℝ (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a) z =
    (arrowCoordinateChange x d n S hS hAb anchor hn Q a).comp (fderiv ℝ G z) at hd
  rw [hd]
  change A (Q.D7.native.targetChart a)
    (fderiv ℝ G z v ((A (Q.D7.native.sourceChart a)).symm
      (A (Q.D7.native.sourceChart a) b))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- On an actual variable arrow the inhomogeneous derivative term is
transported as well. This is valid on the full original arrow domain. -/
theorem actual_lower_connection_arrow (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a) (v : E4) (b : F (Q.D7.native.sourceChart a)) :
    AC (Q.D7.native.targetChart a) (Q.D7.native.arrow a z) (Q.D7.native.derivative a z v)
      (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
        (A (Q.D7.native.sourceChart a) b)) =
    actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
      (AC (Q.D7.native.sourceChart a) z v (A (Q.D7.native.sourceChart a) b)) -
    fderiv ℝ (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a) z v
      (A (Q.D7.native.sourceChart a) b) := by
  rw [actualLowerArrow_apply, actual_lower_connection, actual_lower_connection,
    actualLowerArrow_apply, actualLowerArrow_derivative x d n S hS hAb pos anchor hn Q hReduction a z hz v b]
  rw [← map_sub]
  apply congrArg (A (Q.D7.native.targetChart a))
  have h := (P).D30.arrow a z hz v b
  rw [(P).D30.prescribed] at h
  exact h

theorem actual_lower_curvature_arrow (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a) (v w : E4) :
    A (Q.D7.native.targetChart a)
      ((P).D32.curvature (Q.D7.native.targetChart a) (Q.D7.native.arrow a z)
        ![fderiv ℝ (Q.D7.native.arrow a) z v, fderiv ℝ (Q.D7.native.arrow a) z w]) =
    actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
      (A (Q.D7.native.sourceChart a) ((P).D32.curvature (Q.D7.native.sourceChart a) z ![v,w])) := by
  rw [actualLowerArrow_apply]
  exact congrArg (A (Q.D7.native.targetChart a)) ((P).D32.arrow a z hz v w)

def actualLowerDeck (i : Q.D7.native.Chart) (g : ZMod (Q.D7.native.order i)) :
    HilbertSU2 ≃L[ℝ] HilbertSU2 :=
  ((A i).symm.toContinuousLinearEquiv.trans (((P).D28.model.native hS hAb).deck i g)).trans
    (A i).toContinuousLinearEquiv

theorem actualLowerDeck_apply (i : Q.D7.native.Chart) (g : ZMod (Q.D7.native.order i)) (a : F i) :
    actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g (A i a) =
      A i (((P).D28.model.native hS hAb).deck i g a) := by
  simp only [actualLowerDeck, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]

theorem actual_lower_curvature_deck (i : Q.D7.native.Chart) (g : ZMod (Q.D7.native.order i))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (v : Fin 2 → E4) :
    A i ((P).D32.curvature i (Q.D7.native.deck i g z)
      (fun j => Q.D7.native.deckDerivative i g z (v j))) =
    actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g
      (A i ((P).D32.curvature i z v)) := by
  rw [actualLowerDeck_apply]
  exact congrArg (A i) ((P).D32.deck i g z hz v)

theorem actual_lower_connection_deck (i : Q.D7.native.Chart) (g : ZMod (Q.D7.native.order i))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (v : E4) (a : F i) :
    AC i (Q.D7.native.deck i g z) (Q.D7.native.deckDerivative i g z v)
      (actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g (A i a)) =
    actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g
      (AC i z v (A i a)) := by
  rw [actualLowerDeck_apply, actual_lower_connection, actual_lower_connection, actualLowerDeck_apply]
  apply congrArg (A i)
  have h := (P).D30.deck i g z hz v a
  rw [(P).D30.prescribed] at h
  exact h

#print axioms actual_lower_connection_arrow
#print axioms actual_lower_connection_deck
#print axioms actual_lower_curvature_arrow
#print axioms actual_lower_curvature_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38
