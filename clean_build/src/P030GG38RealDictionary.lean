import P030GG38ActualQuarter
import P026GG31RetainedReadback

/-! The real 056 coordinate change on the original P026 fibre, connection,
and curvature. Every chart uses the same D28/D31/D32 output. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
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

theorem colourFlip_involutive (a : HilbertSU2) : colourFlip (colourFlip a) = a := by
  rcases a with ⟨t,c⟩
  simp [colourFlip, rootFlip]

theorem colourFlip_inner (a b : HilbertSU2) :
    inner ℝ (colourFlip a) (colourFlip b) = inner ℝ a b := by
  rcases a with ⟨t,c⟩
  rcases b with ⟨s,d⟩
  simp [colourFlip, rootFlip, WithLp.prod_inner_apply, real_inner_eq_re_inner,
    Complex.mul_re]

/-- Real, rather than complex, simultaneous change of fibre coordinates. -/
def colourFlipIsometry : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 where
  toFun := colourFlip
  invFun := colourFlip
  left_inv := colourFlip_involutive
  right_inv := colourFlip_involutive
  map_add' a b := by
    rcases a with ⟨t,c⟩
    rcases b with ⟨s,d⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [colourFlip, rootFlip, add_comm]
  map_smul' r a := by
    rcases a with ⟨t,c⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [colourFlip, rootFlip, Complex.real_smul]
  norm_map' a := colourFlip_norm a

theorem lower_real_pairing (c d : ℂ) :
    inner ℝ c d = (star c * d).re := by
  simp [real_inner_eq_re_inner, Complex.mul_re]
  <;> ring

theorem rootFlip_pairing (c d : ℂ) :
    (star (rootFlip c) * rootFlip d).re = (star c * d).re := by
  simp [rootFlip, Complex.mul_re]

theorem rootFlip_character (q c : ℂ) : rootFlip (q*c) = star q * rootFlip c := by
  simp [rootFlip, mul_neg]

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
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn Q.D7

def actualLowerCoordinates (i : Q.D7.native.Chart) : F i ≃ₗᵢ[ℝ] HilbertSU2 :=
  ((E i).trans nativeHilbertIsometry).trans colourFlipIsometry

local notation "A" => actualLowerCoordinates x d n S hS hAb anchor hn Q

theorem actualLowerCoordinates_apply (i : Q.D7.native.Chart) (a : F i) :
    A i a = colourFlip (nativeHilbertEquiv (E i a)) := rfl

theorem actual_lower_matrix (i : Q.D7.native.Chart) (a : F i) :
    toMatrixLower (A i a) = modelMatrix (E i a) :=
  (same_physical_matrix_after_coordinate_change _).trans (toMatrix_nativeHilbertEquiv _)

theorem actual_lower_metric (i : Q.D7.native.Chart) (a b : F i) :
    inner ℝ (A i a) (A i b) = inner ℝ a b := (A i).inner_map_map a b

theorem actual_lower_bracket_matrix (i : Q.D7.native.Chart) (a b : F i) :
    toMatrixLower (A i (((P).D28.model.native hS hAb).bracket i a b)) =
      toMatrixLower (A i a) * toMatrixLower (A i b) -
      toMatrixLower (A i b) * toMatrixLower (A i a) := by
  rw [actual_lower_matrix, actual_lower_matrix, actual_lower_matrix]
  rw [(P).D28.model.native_bracket hS hAb]
  rw [selected_bracket_read]
  exact Geometry.GG32Deck.modelMatrix_actualCommutator _ _

/-- The connection is the conjugate of the original selected connection. -/
def actualLowerCoefficients (i : Q.D7.native.Chart) : LocalCoefficients HilbertSU2 :=
  conjugateCoefficients (A i).symm (C i)

local notation "AC" => actualLowerCoefficients x d n S hS hAb anchor hn Q

theorem actual_lower_connection (i : Q.D7.native.Chart) (z v : E4) (a : F i) :
    AC i z v (A i a) = A i (C i z v a) := by
  change A i (C i z v ((A i).symm (A i a))) = _
  rw [(A i).symm_apply_apply]

theorem actual_lower_connection_smooth (i : Q.D7.native.Chart) :
    ContDiffOn ℝ ∞ (AC i) (Q.D7.native.domain i) :=
  conjugateCoefficients_smooth (A i).symm (C i) _
    (selectedCoefficients_smooth x d S hS hAb anchor hn Q.D7 i)

theorem actual_lower_D31_rankZero (i : Q.D7.native.Chart) (s : E4 → F i)
    (z v : E4) (hs : DifferentiableAt ℝ s z) :
    localDerivative (AC i) (A i ∘ s) z v =
      A i ((P).D31.ordered i (P026SelectedDerivative.rankZero
        x d S hS hAb anchor hn Q.D7 i s) z ![v]) := by
  rw [(P).D31.ordered_rankZero i s z v hs]
  apply (A i).symm.injective
  have h := localDerivative_conjugate (A i).symm (C i) (A i ∘ s) z v
    ((A i).differentiableAt.comp z hs)
  simpa only [actualLowerCoefficients, LinearIsometryEquiv.symm_apply_apply, Function.comp_def] using h

theorem actual_lower_curvature_operator (i : Q.D7.native.Chart)
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (v w : E4) :
    P026ArrowCurvature.operatorCurvature (AC i) z v w =
      conjugateEndomorphism (A i).symm (P026ArrowCurvature.operatorCurvature (C i) z v w) := by
  apply P026Curvature.conjugateCurvature_operator
  exact ((selectedCoefficients_smooth x d S hS hAb anchor hn Q.D7 i).contDiffAt
    ((Q.D7.native.domain_open i).mem_nhds hz)).differentiableAt (by simp)

theorem actual_lower_curvature_cartan (i : Q.D7.native.Chart)
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (v w : E4) (a : F i) :
    P026ArrowCurvature.operatorCurvature (AC i) z v w (A i a) =
      A i (((P).D28.model.native hS hAb).bracket i ((P).D32.curvature i z ![v,w]) a) := by
  rw [actual_lower_curvature_operator x d n S hS hAb anchor hn Q i z hz v w]
  change A i (P026ArrowCurvature.operatorCurvature (C i) z v w ((A i).symm (A i a))) = _
  rw [(A i).symm_apply_apply]
  exact congrArg (A i) ((P).D32.cartan i z hz v w a)

theorem actual_lower_D32 (i : Q.D7.native.Chart) (z v w : E4) :
    A i ((P).D32.curvature i z ![v,w]) = GG32Data.signed056 (P).D32 i z v w := rfl

#print axioms colourFlipIsometry
#print axioms actual_lower_bracket_matrix
#print axioms actual_lower_D31_rankZero
#print axioms actual_lower_curvature_cartan
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38

#check KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.originalPulledBoundary_lower_covariant
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.original_boundary_lower_action
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.originalPulledBoundaryLie
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.rootFlip_antilinear
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.lower_root_basis_rotation
