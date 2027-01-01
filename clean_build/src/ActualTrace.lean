import ActualSix

/-! Read the six coefficients in the order used by the actual PH01.
The arbitrary basis need not diagonalize any of the colour matrices. -/
noncomputable section
namespace Knot036.Gaussian
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P030Original P026OriginalContext
open scoped Matrix BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u

variable {I : Type*} [Fintype I] [DecidableEq I]


open KnotHolonomy.ContractRevision20261109 SourceAdjointTrace SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261020 NativeAdjointModelIdentification NativeWeakCurvatureConstruction
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem native_trace_adjoint (a : ASDAdjoint.AdjointModel) :
    LinearMap.trace ℝ _ (commutatorContinuous ASDSectors.SU2Model a).toLinearMap = 0 := by
  rw [← LinearMap.trace_conj' _ nativeHilbertEquiv,
    nativeHilbert_conj_commutator,← LinearMap.trace_conj' _ coordinates,
    conjugate_actual_adjoint, Matrix.trace_toLin'_eq]
  simp [Matrix.trace,adjointMatrix,Fin.sum_univ_succ]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0 < n)
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (i : Q.D7.native.Chart)
  (z : E4) (w : Fin 4 → E4)

variable (b : Module.Basis I ℝ (GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 i))


theorem selected_trace_zero
    (a : GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 i) :
    LinearMap.trace ℝ _ (selectedAdjoint x d n S hS hAb pos anchor hn Q hR i a) = 0 := by
  rw [← LinearMap.trace_conj' _ (GG28Construction.selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).toLinearEquiv,
    selected_adjoint_native, native_trace_adjoint]

theorem actualSix_trace (j : Fin 6) :
    Matrix.trace (actualSix x d n S hS hAb pos anchor hn Q hR i z w b j) = 0 := by
  unfold actualSix
  rw [← LinearMap.trace_eq_matrix_trace ℝ b, selected_trace_zero]

#print axioms native_trace_adjoint
#print axioms selected_trace_zero
#print axioms actualSix_trace
end Knot036.Gaussian
end
