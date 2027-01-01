import GeometryTargetRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG35

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

/-- Derivative slot first, section slot second, exactly as original D31. -/
def pureTensor (i : (A).Chart) (ξ : E4 →L[ℝ] ℝ) :
    NativeOrdered 4 1 (F i) →L[ℝ] NativeOrdered 4 2 (F i) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E4) (F i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.smulRightL ℝ E4 (NativeOrdered 4 1 (F i)) ξ)

@[simp] theorem pureTensor_apply (i : (A).Chart) (ξ : E4 →L[ℝ] ℝ)
    (a : NativeOrdered 4 1 (F i)) (b : Fin 2 → E4) :
    pureTensor x d n S hS hAb anchor hn Q i ξ a b = ξ (b 0) • a (Fin.tail b) := rfl

/-- Literal metric trace in the original GG37 orthonormal tangent frame. -/
def originalTrace (i : (A).Chart) (z : E4) :
    NativeOrdered 4 2 (F i) →L[ℝ] F i :=
  ∑ a : Fin 4, orderedEvaluation
    ![Geometry.GG37.nativeMetricFrame A Q.D8.metric i z a,
      Geometry.GG37.nativeMetricFrame A Q.D8.metric i z a]

def originalAlternation (i : (A).Chart) :
    NativeOrdered 4 2 (F i) →L[ℝ] NativeAlternating 4 2 (F i) := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap
    (Geometry.GG37.nativeColour A F B i).injective
  letI : FiniteDimensional ℝ (NativeOrdered 4 2 (F i)) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact P026ArrowCurvature.alternatizationLinear.toContinuousLinearMap

def originalProjectedAlternation (i : (A).Chart) (z : E4) :
    NativeOrdered 4 2 (F i) →L[ℝ] NativeAlternating 4 2 (F i) :=
  (I06956.positiveProjection H i z).comp
    (originalAlternation x d n S hS hAb pos anchor hn Q hReduction i)

theorem originalProjectedAlternation_GG35 (i : (A).Chart) (z : E4)
    (T : NativeOrdered 4 2 (F i)) :
    originalProjectedAlternation x d n S hS hAb pos anchor hn Q hReduction i z T =
      NativeInvariantSmoothing.nativeSelfDualProjection A F
        (P030Original.originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction).1.hodge
        i z (ContinuousMultilinearMap.alternatization T) := rfl

/-- The original GG37 normalization is applied once, to trace and the actual
GG35 projected alternation of the SAME tensor. -/
def originalOutput (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (T : NativeOrdered 4 2 (F i)) :
    P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz :=
  (Geometry.GG37.originalBuild x d n S hS hAb pos anchor hn Q hReduction).U i z hz
    (WithLp.toLp 2
      (originalTrace x d n S hS hAb anchor hn Q i z T,
        (⟨originalProjectedAlternation x d n S hS hAb pos anchor hn Q hReduction i z T,
          I06956.positiveProjection_fixed H i z hz _⟩ :
            P030PointwiseTarget.SD A F H Q.D8.metric B i z hz)))

theorem originalOutput_add (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (T V : NativeOrdered 4 2 (F i)) :
    originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz (T+V) =
      originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz T +
      originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz V := by
  unfold originalOutput
  rw [← map_add]
  congr 1
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact map_add _ _ _
  · apply Subtype.ext
    exact map_add _ _ _

theorem originalOutput_smul (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (c : ℝ) (T : NativeOrdered 4 2 (F i)) :
    originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz (c • T) =
      c • originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz T := by
  unfold originalOutput
  rw [← map_smul]
  congr 1
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact map_smul _ _ _
  · apply Subtype.ext
    exact map_smul _ _ _

def originalPrimal (i : (A).Chart) (s : E4 → NativeOrdered 4 1 (F i))
    (z : E4) (hz : z ∈ (A).domain i) :
    P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz :=
  originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz ((P).D31.ordered i s z)

def originalSymbol (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (a : NativeOrdered 4 1 (F i)) :
    P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz :=
  originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz
    (pureTensor x d n S hS hAb anchor hn Q i ξ a)

/-- Same original rank-one connection, all native points, no new operator. -/
theorem originalPrimal_covariant (i : (A).Chart) (s : E4 → NativeOrdered 4 1 (F i))
    (z : E4) (hz : z ∈ (A).domain i) :
    originalPrimal x d n S hS hAb pos anchor hn Q hReduction i s z hz =
      originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz
        (orderedCovariantTensor
          (Analytic.W04.originalConnection x d n S hS hAb anchor hn Q) i s z) := by
  rw [Analytic.W04.original_covariant_is_D31 x d n S hS hAb pos anchor hn Q hReduction]
  rfl

/-- E26's literal smooth commutator. This uses D31's actual derivative and
actual metric trace/GG35/GG37 on this same Q, including scalar minus. -/
theorem originalPrimal_scalar_leibniz (i : (A).Chart) (χ : E4 → ℝ)
    (s : E4 → NativeOrdered 4 1 (F i)) (z : E4) (hz : z ∈ (A).domain i)
    (hχ : DifferentiableAt ℝ χ z) (hs : DifferentiableAt ℝ s z) :
    originalPrimal x d n S hS hAb pos anchor hn Q hReduction i (fun y => χ y • s y) z hz =
      originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz (fderiv ℝ χ z) (s z) +
      χ z • originalPrimal x d n S hS hAb pos anchor hn Q hReduction i s z hz := by
  have hD : (show NativeOrdered 4 2 (F i) from (P).D31.ordered i (fun y => χ y • s y) z) =
      pureTensor x d n S hS hAb anchor hn Q i (fderiv ℝ χ z) (s z) +
      χ z • (show NativeOrdered 4 2 (F i) from (P).D31.ordered i s z) := by
    ext b
    exact (P).D31.ordered_scalar_leibniz i χ s z hχ hs b
  calc
    _ = originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz
        (pureTensor x d n S hS hAb anchor hn Q i (fderiv ℝ χ z) (s z) +
          χ z • (show NativeOrdered 4 2 (F i) from (P).D31.ordered i s z)) :=
      congrArg (originalOutput x d n S hS hAb pos anchor hn Q hReduction i z hz) hD
    _ = _ := by
      rw [originalOutput_add,originalOutput_smul]
      rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
