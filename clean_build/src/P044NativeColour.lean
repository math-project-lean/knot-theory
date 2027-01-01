import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH01
import P044ColourAlgebra

/-! The literal Cartan coefficient of the already constructed original
GG28/GG30/GG31/GG32/GG33/GG38 theta data, on every native chart. Global
fixed-surface descent is supplied separately; no selected-chart statement
in this file is a replacement for that obligation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeColour
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCliffordTrace
open SourceActualDeckCharacter SourceActualDeckCurvature SourceIdentityHeatCurvature
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection P030Original
open Geometry.GG33Coordinates P026Curvature P030GG38
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "A" => actualLowerCoordinates x d n S hS hAb anchor hn Q

/-- Half of the colour-root curvature, with the fixed original lower-root
sign. This uses GG38's actual colour map and the same GG32 curvature. -/
def colourOmega (i : Q.D7.native.Chart) (z : E4) (v : Fin 2 → E4) : ℂ :=
  -(toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i ((P).D32.curvature i z v))) 0 0

theorem colourOmega_negative_native (i : Q.D7.native.Chart) (z : E4) (v : Fin 2 → E4) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z v =
      -modelMatrix (E i ((P).D32.curvature i z v)) 0 0 := by
  unfold colourOmega GG38Data.colour
  rw [D38.sameMatrix]

/-- Every retained chart and both actual tangent slots, with no axis or
single-selected-chart restriction. -/
theorem colourOmega_retained (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (v : Fin 2 → E4) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z v =
      -modelMatrix (P026Curvature.retained809Curvature x d S hS p a z v) 0 0 := by
  rw [colourOmega_negative_native, (P).D32.retained i p a hi]

theorem colourOmega_flat_cap (i : Q.D7.native.Chart)
    (hi : isCapIndex x d S (Q.D7.charts.finite.index i)) (z : E4) (v : Fin 2 → E4) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z v = 0 := by
  rw [colourOmega_negative_native, (P).D32.capZero i hi z]
  change -modelMatrix (E i (0 : selectedFibre x d n S hS hAb anchor hn Q.D7 i)) 0 0 = 0
  rw [map_zero]
  change -(0 : ℂ) = 0
  exact neg_zero

/-- Actual GG38 frame covariance, before taking any fixed-surface
Cartan-reduction consequence. -/
theorem colourOmega_actual_frame (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a) (v w : E4) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38
      (Q.D7.native.targetChart a) (Q.D7.native.arrow a z)
      ![fderiv ℝ (Q.D7.native.arrow a) z v, fderiv ℝ (Q.D7.native.arrow a) z w] =
      -(toMatrixLower (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
        ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) (Q.D7.native.sourceChart a)
          ((P).D32.curvature (Q.D7.native.sourceChart a) z ![v,w])))) 0 0 := by
  exact congrArg (fun T => -(toMatrixLower T) 0 0) (D38.curvatureArrow a z hz v w)

theorem colourOmega_actual_deck (i : Q.D7.native.Chart)
    (k : ZMod (Q.D7.native.order i)) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (v : Fin 2 → E4) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i (Q.D7.native.deck i k z)
      (fun j => Q.D7.native.deckDerivative i k z (v j)) =
      -(toMatrixLower (actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i k
        ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i ((P).D32.curvature i z v)))) 0 0 := by
  exact congrArg (fun T => -(toMatrixLower T) 0 0) (D38.curvatureDeck i k z hz v)

/-- Every original deck element preserves the Cartan coefficient. This
uses the actual original root action and no distinct-eigenvalue argument. -/
theorem original_isotropy_Cartan_coefficient (p : Completion.Surface d.disk)
    (k : ℤ) (T : AdjointModel) :
    modelMatrix ((S.atlas.charts p).isotropy k T) 0 0 = modelMatrix T 0 0 := by
  have h := congrFun (actual_isotropy_root_action S.bundle (S.atlas.charts p) k T) (0 : Fin 3)
  simpa [nativeRootCoordinates, rootCoordinates, rootDeck, Matrix.mulVec,
    Fin.sum_univ_succ] using h

/-- Full two-slot deck compatibility on every retained chart. -/
theorem colourOmega_retained_deck (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (k : ℤ) (z : E4) (hz : z ∈ Q.D7.native.domain i) (v : Fin 2 → E4) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i
      (Q.D7.native.deck i (k : ZMod (Q.D7.native.order i)) z)
      (fun j => Q.D7.native.deckDerivative i (k : ZMod (Q.D7.native.order i)) z (v j)) =
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z v := by
  rw [colourOmega_negative_native, colourOmega_negative_native, (P).D32.deck i _ z hz v,
    P030GG38.retained_D28_integer_deck x d n S hS hAb pos anchor hn Q hReduction i p a hi,
    original_isotropy_Cartan_coefficient]

/-- The actual tangential or oriented normal pair of the same curvature. -/
def axisOmega (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) (normal : Bool) : ℂ :=
  colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z
    ![retained950NativeGauge (retained984Weight x d n S p a.val)
        (coordinateBasis (if normal then 2 else 0)),
      retained950NativeGauge (retained984Weight x d n S p a.val)
        (coordinateBasis (if normal then 3 else 1))]

theorem axisOmega_eq (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) (normal : Bool) :
    axisOmega x d n S hS hAb pos anchor hn Q hReduction D38 i p a z normal =
      -modelMatrix (E i ((P).D32.axisPair i p a z normal)) 0 0 :=
  colourOmega_negative_native x d n S hS hAb pos anchor hn Q hReduction D38 i z _

theorem actual_axis_root_similarity (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (normal : Bool) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    complexRootFrame * adjointComplex (E i ((P).D32.axisPair i p a z normal)) * complexRootInverse =
      rootScaledCurvature (axisOmega x d n S hS hAb pos anchor hn Q hReduction D38 i p a z normal) := by
  rw [axisOmega_eq]
  exact (P).D33.rootSimilarity i p a hi normal z hz haxis

/-- This is the actual original HP28 b-coefficient at either original
axis pair; the global PH03 consumer later supplies the TT surface readback. -/
theorem actual_axis_normalized_character (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (normal : Bool) (k : ℤ) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    (Complex.I / (2 * (Real.pi : ℂ))) *
      Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k *
        adjointComplex (E i ((P).D32.axisPair i p a z normal))) =
      4 * Complex.I * (Real.sin ((2 * (S.atlas.charts p).ell : ℕ) * angle n k) : ℂ) *
        P044ColourAlgebra.cFormScalar
          (axisOmega x d n S hS hAb pos anchor hn Q hReduction D38 i p a z normal) := by
  rw [(P).D33.axisCharacter i p a hi normal k z hz haxis, axisOmega_eq]
  exact P044ColourAlgebra.normalized_virtual_curvature_character _ _ _

/-- Every original retained chart in the true two-slot normalization. This
is the exact native tensor that PH04's all-axis recovery identifies. -/
theorem colourOmega_original_two_slots (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (v : Fin 2 → E4)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z ∈ Q.D7.native.domain i) :
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i
      (retained950NativeGauge (retained984Weight x d n S p a.val) z)
      (fun j => retained950NativeGauge (retained984Weight x d n S p a.val) (v j)) =
    -modelMatrix (Geometry.GG32Original.retainedBilinear S hS p z (v 0) (v 1)) 0 0 := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  rw [colourOmega_negative_native]
  have hv : (fun j : Fin 2 => L (v j)) = ![L (v 0), L (v 1)] := by
    funext j
    fin_cases j <;> rfl
  have h := (P).D32.retained_true_slots i p a hi (L z) hz (L (v 0)) (L (v 1))
  have hcurv : retainedCurvature x d S hS p (L.symm (L z))
      ![L.symm (L (v 0)), L.symm (L (v 1))] =
      Geometry.GG32Original.retainedBilinear S hS p z (v 0) (v 1) := by
    rw [L.symm_apply_apply, L.symm_apply_apply, L.symm_apply_apply]
    rfl
  rw [hv]
  exact congrArg (fun T => -modelMatrix T 0 0) (h.trans hcurv)

#print axioms colourOmega_original_two_slots

#print axioms colourOmega_negative_native
#print axioms colourOmega_flat_cap
#print axioms colourOmega_retained
#print axioms colourOmega_retained_deck
#print axioms actual_axis_root_similarity
#print axioms actual_axis_normalized_character
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeColour
