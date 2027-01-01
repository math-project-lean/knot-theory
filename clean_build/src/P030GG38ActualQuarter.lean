import P026WholeOriginal
import P026GG32WholePorts

/-! A literal two-evaluation quarter adjoint trace on the same original D28
and D32. This is not the global represented density or the whole PH01. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 20000
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function MeasureTheory Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P026Connection P026Hodge
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 Geometry.GG13Physical
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7

/-- The true ad map of D28's native metric/Lie bracket. -/
def selectedAdjoint (i : Q.D7.native.Chart) (a : F i) : F i →ₗ[ℝ] F i :=
  ((((P).D28.model.native hS hAb).bracket i) a).toLinearMap

/-- PH01's finite bilinear quarter factor, before wedge/integration. -/
def quarterAdjointPair (i : Q.D7.native.Chart) (a b : F i) : ℝ :=
  (1 / 4 : ℝ) * LinearMap.trace ℝ (F i)
    ((selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction i a).comp
     (selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction i b))

/-- The same D28 bracket is transported to the original native commutator,
not to an independent isometric model. -/
theorem selected_adjoint_native (i : Q.D7.native.Chart) (a : F i) :
    (E i).toLinearEquiv.conj (selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction i a) =
    (commutatorContinuous SU2Model (E i a)).toLinearMap := by
  apply LinearMap.ext
  intro b
  change E i ((((P).D28.model.native hS hAb).bracket i) a ((E i).symm b)) =
    commutatorContinuous SU2Model (E i a) b
  rw [(P).D28.model.native_bracket hS hAb]
  have h := selected_bracket_read x d n S hS hAb anchor hn Q.D7 i a ((E i).symm b)
  rw [(E i).apply_symm_apply b] at h
  exact h

/-- The exact degree-two trace calibration on D28. -/
theorem quarterAdjointPair_eq_native_matrix (i : Q.D7.native.Chart) (a b : F i) :
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i a b =
      (Matrix.trace (modelMatrix (E i a) * modelMatrix (E i b))).re := by
  unfold quarterAdjointPair
  rw [← LinearMap.trace_conj' _ (E i).toLinearEquiv, (E i).toLinearEquiv.conj_comp,
    selected_adjoint_native x d n S hS hAb pos anchor hn Q hReduction i a,
    selected_adjoint_native x d n S hS hAb pos anchor hn Q hReduction i b]
  change (1 / 4 : ℝ) * LinearMap.trace ℝ AdjointModel
      ((commutatorContinuous SU2Model (E i a)).comp
       (commutatorContinuous SU2Model (E i b))).toLinearMap =
    (Matrix.trace (modelMatrix (E i a) * modelMatrix (E i b))).re
  have h : LinearMap.trace ℝ AdjointModel
      ((commutatorContinuous SU2Model (E i a)).comp
       (commutatorContinuous SU2Model (E i b))).toLinearMap =
      4 * (Matrix.trace (modelMatrix (E i a) * modelMatrix (E i b))).re := by
    have ht := congrArg Complex.re (native_trace_commutator_product_complex (E i a) (E i b))
    simpa [Complex.mul_re] using ht
  rw [h]
  ring

/-- Both sides use the SAME original D32 on the SAME chart and point.
The two signed lower matrix readbacks really occur in the proof. -/
theorem actual_GG38_quarterAdjoint_pair (i : Q.D7.native.Chart) (z v w s t : E4) :
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i
        ((P).D32.curvature i z ![v,w]) ((P).D32.curvature i z ![s,t]) =
      (Matrix.trace (toMatrixLower (GG32Data.signed056 (P).D32 i z v w) *
        toMatrixLower (GG32Data.signed056 (P).D32 i z s t))).re := by
  rw [quarterAdjointPair_eq_native_matrix x d n S hS hAb pos anchor hn Q hReduction,
    GG32Data.actual_GG38_matrix (P).D32 i z v w, GG32Data.actual_GG38_matrix (P).D32 i z s t]

/-- At every genuine flat cap the exact same D32 contributes zero. -/
theorem actual_GG38_quarterAdjoint_pair_cap_zero (i : Q.D7.native.Chart)
    (hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i))
    (z v w s t : E4) :
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i
        ((P).D32.curvature i z ![v,w]) ((P).D32.curvature i z ![s,t]) = 0 := by
  rw [(P).D32.capZero i hi z]
  simp [quarterAdjointPair, selectedAdjoint]

#print axioms selectedAdjoint
#print axioms quarterAdjointPair
#print axioms selected_adjoint_native
#print axioms quarterAdjointPair_eq_native_matrix
#print axioms actual_GG38_quarterAdjoint_pair
#print axioms actual_GG38_quarterAdjoint_pair_cap_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030Original
