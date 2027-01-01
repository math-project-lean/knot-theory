import P026SelectedCurvaturePieces
import P026CurvatureTransportCLM
import P026TensorLaws

/-! Internal whole-family assembly. The only connection hypothesis here is
the actual GG30 arrow law for its fixed selected coefficients. The final
original constructor supplies it; both curvature slots and all deck laws
are derived below. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG28Construction P026Connection GG29Construction

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (B : NativeAdjointData D7.native (selectedFibre x d n S hS hAb anchor hn D7))

/-- The literal all-slot coefficient equation for the one fixed family.
This is an internal dependency supplied by GG30's actual constructor. -/
def SelectedCoefficientArrowLaw : Prop :=
  ∀ (a : D7.native.Arrow) (z : Model 4), z ∈ D7.native.arrowDomain a →
    ∀ (v : Model 4) (b : selectedFibre x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)),
    selectedCoefficients x d S hS hAb anchor hn D7 (D7.native.targetChart a)
      (D7.native.arrow a z) (fderiv ℝ (D7.native.arrow a) z v) (B.transition a z b) =
    B.transition a z (selectedCoefficients x d S hS hAb anchor hn D7
      (D7.native.sourceChart a) z v b) -
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z v b

variable (hbracket : B.bracket = selectedBracket x d n S hS hAb anchor hn D7)
  (hC : SelectedCoefficientArrowLaw x d S hS hAb anchor hn D7 B)
include hbracket hC

/-- Curvature covariance on the entire actual arrow source, including axis
points, with the true base differential in both independent slots. -/
theorem selectedCurvature_arrow_fderiv (a : D7.native.Arrow)
    (z : Model 4) (hz : z ∈ D7.native.arrowDomain a) (v w : Model 4) :
    selectedCurvature x d S hS hAb anchor hn D7 (D7.native.targetChart a)
      (D7.native.arrow a z) ![fderiv ℝ (D7.native.arrow a) z v, fderiv ℝ (D7.native.arrow a) z w] =
    B.transition a z (selectedCurvature x d S hS hAb anchor hn D7
      (D7.native.sourceChart a) z ![v,w]) := by
  let es := selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)
  let et := selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.targetChart a)
  let e := (B.transition a z).toLinearEquiv.isometryOfInner (B.transition_inner a z hz)
  have hc : ∀ᶠ y in 𝓝 z, ∀ v b,
      conjugateCoefficients et (selectedModelCoefficients x d S hS hn D7 (D7.native.targetChart a))
        (D7.native.arrow a y) (fderiv ℝ (D7.native.arrow a) y v) (B.transition a y b) =
      B.transition a y (conjugateCoefficients es
        (selectedModelCoefficients x d S hS hn D7 (D7.native.sourceChart a)) y v b) -
      fderiv ℝ (fun t => (B.transition a t).toContinuousLinearMap) y v b := by
    filter_upwards [(D7.native.arrowDomain_open a).mem_nhds hz] with y hy
    exact hC a y hy
  have hb (v w : AdjointModel) :
      et (B.transition a z (es.symm (actualCommutator SU2Model v w))) =
      actualCommutator SU2Model (et (B.transition a z (es.symm v)))
        (et (B.transition a z (es.symm w))) := by
    have hs : es.symm (actualCommutator SU2Model v w) =
        selectedBracket x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)
          (es.symm v) (es.symm w) := by
      apply es.injective
      change es (es.symm (nativeBracket v w)) =
        selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.sourceChart a) _
      rw [es.apply_symm_apply, selected_bracket_read, es.apply_symm_apply, es.apply_symm_apply]
    rw [hs]
    have h := B.transition_bracket a z hz (es.symm v) (es.symm w)
    rw [hbracket] at h
    rw [h]
    exact selected_bracket_read x d n S hS hAb anchor hn D7 _ _ _
  exact coordinateCurvature_change_clm es et
    (selectedModelCoefficients x d S hS hn D7 (D7.native.sourceChart a))
    (selectedModelCoefficients x d S hS hn D7 (D7.native.targetChart a))
    (D7.native.arrow a) (fun y => (B.transition a y).toContinuousLinearMap) z e rfl
    (((selectedModelCoefficients_smooth x d S hS hn D7 _).contDiffAt
      ((D7.native.domain_open _).mem_nhds (D7.native.arrowDomain_subset a hz))).differentiableAt (by simp))
    (((selectedModelCoefficients_smooth x d S hS hn D7 _).contDiffAt
      ((D7.native.domain_open _).mem_nhds (D7.native.arrow_mem a z hz))).differentiableAt (by simp))
    ((D7.native.arrow_smooth a).contDiffAt ((D7.native.arrowDomain_open a).mem_nhds hz))
    ((B.transition_smooth a).contDiffAt ((D7.native.arrowDomain_open a).mem_nhds hz)) hc hb v w

theorem selectedCurvature_arrow (a : D7.native.Arrow)
    (z : Model 4) (hz : z ∈ D7.native.arrowDomain a) (v : Fin 2 → Model 4) :
    selectedCurvature x d S hS hAb anchor hn D7 (D7.native.targetChart a)
      (D7.native.arrow a z) (fun j => D7.native.derivative a z (v j)) =
    B.transition a z (selectedCurvature x d S hS hAb anchor hn D7
      (D7.native.sourceChart a) z v) := by
  have h := selectedCurvature_arrow_fderiv x d S hS hAb anchor hn D7 B hbracket hC a z hz (v 0) (v 1)
  have hd : fderiv ℝ (D7.native.arrow a) z = (D7.native.derivative a z).toContinuousLinearMap :=
    ((D7.native.derivative_eq a z hz).trans (fderivWithin_of_isOpen (D7.native.arrowDomain_open a) hz)).symm
  have hv : ![v 0, v 1] = v := by funext j; fin_cases j <;> rfl
  have hfv : ![D7.native.derivative a z (v 0), D7.native.derivative a z (v 1)] =
      (fun j => D7.native.derivative a z (v j)) := by funext j; fin_cases j <;> rfl
  simpa only [hd, ContinuousLinearEquiv.coe_coe, hv, hfv] using h

theorem selectedCurvature_arrow_transport (a : D7.native.Arrow)
    (z : Model 4) (hz : z ∈ D7.native.arrowDomain a) :
    selectedCurvature x d S hS hAb anchor hn D7 (D7.native.targetChart a) (D7.native.arrow a z) =
    (alternatingData D7.native (selectedFibre x d n S hS hAb anchor hn D7) B 2).overlap a z
      (selectedCurvature x d S hS hAb anchor hn D7 (D7.native.sourceChart a) z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := selectedCurvature_arrow x d S hS hAb anchor hn D7 B hbracket hC a z hz
    (fun j => (D7.native.derivative a z).symm (v j))
  change selectedCurvature x d S hS hAb anchor hn D7 (D7.native.targetChart a)
    (D7.native.arrow a z) v =
      B.transition a z (selectedCurvature x d S hS hAb anchor hn D7
        (D7.native.sourceChart a) z (fun j => (D7.native.derivative a z).symm (v j)))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

omit hbracket hC

theorem selectedCurvature_cast {i j : D7.native.Chart} (h : i = j) (z : Model 4) :
    nativeFibreCast (fun k => NativeAlternating D7.native.dimension 2 (selectedFibre x d n S hS hAb anchor hn D7 k)) h
      (selectedCurvature x d S hS hAb anchor hn D7 i z) =
      selectedCurvature x d S hS hAb anchor hn D7 j z := by
  cases h
  rfl

private theorem fibreCast_injective {I : Type v} (F : I → Type u) {i j : I} (h : i = j) :
    Function.Injective (nativeFibreCast F h) := by
  cases h
  exact fun _ _ h => h

variable (BL : NativeAdjointLaws D7.native D7.laws
  (selectedFibre x d n S hS hAb anchor hn D7) B)
include hbracket hC BL

/-- The finite deck equation is obtained from the actual same GG28 deck
arrow, not supplied as a second curvature assumption. -/
theorem selectedCurvature_deck_transport (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (z : Model 4) (hz : z ∈ D7.native.domain i) :
    selectedCurvature x d S hS hAb anchor hn D7 i (D7.native.deck i g z) =
    (alternatingData D7.native (selectedFibre x d n S hS hAb anchor hn D7) B 2).deck i g z
      (selectedCurvature x d S hS hAb anchor hn D7 i z) := by
  have hd := alternating_deckArrow D7.native D7.laws
    (selectedFibre x d n S hS hAb anchor hn D7) B BL 2 i g z hz
    (selectedCurvature x d S hS hAb anchor hn D7 i z)
  rw [selectedCurvature_cast] at hd
  have hdom : D7.native.arrowDomain (D7.laws.deckArrow i g) = D7.native.domain i :=
    D7.laws.deckArrow_domain i g
  have hz' : z ∈ D7.native.arrowDomain (D7.laws.deckArrow i g) :=
    (congrArg (fun U : Set (Model 4) => z ∈ U) hdom).mpr hz
  rw [← selectedCurvature_arrow_transport x d S hS hAb anchor hn D7 B hbracket hC
      (D7.laws.deckArrow i g) z hz'] at hd
  have hap : D7.native.arrow (D7.laws.deckArrow i g) z = D7.native.deck i g z :=
    D7.laws.deckArrow_apply i g z hz
  have hd' := (congrArg
    (selectedCurvature x d S hS hAb anchor hn D7 (D7.native.targetChart (D7.laws.deckArrow i g)))
    hap).symm.trans hd
  apply fibreCast_injective _ (D7.laws.deckArrow_target i g).symm
  exact (selectedCurvature_cast x d S hS hAb anchor hn D7
    (D7.laws.deckArrow_target i g).symm (D7.native.deck i g z)).trans hd' 

theorem selectedCurvature_deck (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (z : Model 4) (hz : z ∈ D7.native.domain i) (v : Fin 2 → Model 4) :
    selectedCurvature x d S hS hAb anchor hn D7 i (D7.native.deck i g z)
      (fun j => D7.native.deckDerivative i g z (v j)) =
    B.deck i g (selectedCurvature x d S hS hAb anchor hn D7 i z v) := by
  rw [selectedCurvature_deck_transport x d S hS hAb anchor hn D7 B hbracket hC BL i g z hz]
  change B.deck i g (selectedCurvature x d S hS hAb anchor hn D7 i z
    (fun j => (D7.native.deckDerivative i g z).symm (D7.native.deckDerivative i g z (v j)))) = _
  simp only [ContinuousLinearEquiv.symm_apply_apply]

#print axioms selectedCurvature_arrow_transport
#print axioms selectedCurvature_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
