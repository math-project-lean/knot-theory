import P030ActualGG38RetainedReturn
import P030GG38RealDictionary

/-! The original GG17 meridian and the same actual D31 connection,
read through the literal retained 950 gauge in its tangent slot. -/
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
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG17
open Geometry.GG13CoverLift Geometry.GG17PhysicalEndpoint Geometry.GG17PhysicalConnection
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P026SelectedDerivative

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
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn Q.D7
local notation "A" => actualLowerCoordinates x d n S hS hAb anchor hn Q

variable (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
  (bp : retained949Domain x d n S p)
  (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
local notation "L" => retained950NativeGauge (retained984Weight x d n S p bp.val)

include hi in
/-- Equality of the actual coefficient functions, including every tangent
and colour slot, to the original reference coefficient under its real gauge. -/
theorem retained_same_coefficient :
    C i = conjugateCoefficients (E i)
      (pullbackCoefficients (retainedCoefficients x d S hS p) (L).symm) := by
  funext y
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro a
  apply (E i).injective
  rw [retained_coefficient_read x d S hS hAb anchor hn Q.D7 i p bp hi]
  rw [conjugateCoefficients_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

def retainedSectionRead (f : E4 → AdjointModel) (y : E4) : F i :=
  (E i).symm (f ((L).symm y))

include hi in
theorem retained_D31_same_original (f : E4 → AdjointModel) (z v : E4)
    (hf : DifferentiableAt ℝ f z) :
    E i ((P).D31.ordered i
      (rankZero x d S hS hAb anchor hn Q.D7 i
        (retainedSectionRead x d n S hS hAb anchor hn Q i p bp f))
        ((L) z) ![(L) v]) =
      localDerivative (retainedCoefficients x d S hS p) f z v := by
  let s := retainedSectionRead x d n S hS hAb anchor hn Q i p bp f
  have hf' : DifferentiableAt ℝ f ((L).symm ((L) z)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
  have hs : DifferentiableAt ℝ s ((L) z) :=
    (E i).symm.differentiableAt.comp ((L) z)
      (hf'.comp ((L) z) (L).symm.differentiableAt)
  rw [(P).D31.ordered_rankZero i s ((L) z) ((L) v) hs]
  rw [retained_same_coefficient x d n S hS hAb anchor hn Q i p bp hi]
  rw [localDerivative_conjugate (E i) _ s ((L) z) ((L) v) hs]
  have he : (E i) ∘ s = f ∘ (L).symm := by
    funext y
    exact (E i).apply_symm_apply _
  rw [he, localDerivative_pullback _ (L).symm f ((L) z) ((L) v) hf']
  simp only [ContinuousLinearEquiv.symm_apply_apply]

variable (z₀ : E4) (hz₀ : z₀ ∈ actualStrictTail S p)
  (haxis : normalProjection z₀ = 0) (D : GG17Data S hS hAb p z₀ hz₀ haxis)

include hi in
/-- The tangent is the true derivative of the SAME GG17 lift; this is an
equality of the actual selected D31 operator and the original native connection. -/
theorem retained_D31_GG17_connection (t : ℝ) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) :
    E i ((P).D31.ordered i
      (rankZero x d S hS hAb anchor hn Q.D7 i
        (retainedSectionRead x d n S hS hAb anchor hn Q i p bp
          (localLift S.bundle (S.atlas.charts p) T)))
      ((L) (D.lift t)) ![(L) (deriv D.lift t)]) =
      (S.atlas.charts p).fiberIsometry ⟨D.lift t,D.lift_offAxis t⟩
        (S.nativeAdjoint.val T (D.physicalPath t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) D.physicalPath t
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))) := by
  have hf : DifferentiableAt ℝ (localLift S.bundle (S.atlas.charts p) T) (D.lift t) :=
    (actual_localLift_smoothAt S p T hT ⟨D.lift t,D.lift_offAxis t⟩).differentiableAt (by simp)
  rw [retained_D31_same_original x d n S hS hAb pos anchor hn Q hReduction
    i p bp hi _ _ _ hf]
  have hd := (hf.hasFDerivAt.comp_hasDerivAt t (D.lift_derivative t)).deriv
  change deriv (fun s => localLift S.bundle (S.atlas.charts p) T (D.lift s)) t =
    fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) (D.lift t) (deriv D.lift t) at hd
  rw [D.original_connection_along t T hT]
  unfold localDerivative
  rw [hd]
  rfl

/-- Both signs come from GG17's actual original transport and generator,
and use the same raw Cartan and lower root before the 056 change. -/
theorem original_meridian_characters (c : ℂ) :
    (S.atlas.charts p).isotropy 1 (originalNativeLowerRoot c) =
      originalNativeLowerRoot (lowerGeneratorCharacter x.omega * c) ∧
    P030GG38RetainedReturn.selectedPhysicalReturn x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D
      (P030GG38RetainedReturn.actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c) =
      P030GG38RetainedReturn.actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D
        ((lowerGeneratorCharacter x.omega)⁻¹*c) :=
  ⟨D.original_generator_lower c,
    P030GG38RetainedReturn.actual_return_lower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c⟩

/-- The same physical return and its lower line are simultaneously sent
to the signed real 056 coordinates. No raw-eigenline hypothesis is used. -/
theorem signed_meridian_return (c : ℂ) :
    A i (P030GG38RetainedReturn.selectedPhysicalReturn x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D
      (P030GG38RetainedReturn.actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c)) =
    A i (P030GG38RetainedReturn.actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D
      ((lowerGeneratorCharacter x.omega)⁻¹*c)) :=
  congrArg (A i)
    (P030GG38RetainedReturn.actual_return_lower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c)

#print axioms retained_same_coefficient
#print axioms retained_D31_same_original
#print axioms retained_D31_GG17_connection
#print axioms original_meridian_characters
#print axioms signed_meridian_return
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38
