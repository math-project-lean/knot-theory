import GeometryRetainedPhysical
import GeometryAdjointSlots

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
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

local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q

open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita

/-- Pointwise version of the proved all-slot transport in the exact old
physical colour coordinates and the exact retained tangent gauge. -/
theorem retainedOriginal_covariant_readback {q : ℕ}
    (i : (A).Chart) (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (s : E4 → NativeOrdered 4 q (F i)) (v : E4) (hv : v ∈ (A).domain i)
    (hs : DifferentiableAt ℝ s v) (a : Fin (q+1) → E4) :
    selectedCoordinates x d n S hS hAb anchor hn Q.D7 i ((P).D31.ordered i s v a) =
      P026Connection.tensorDerivative (actualAtlasCoverSmoothMetric S hS p)
        (P026Connection.retainedCoefficients x d S hS p)
        (retainedOldField x d n S hS hAb pos anchor hn Q hReduction q i p bp s)
        (P026SelectedDerivative.retainedOriginalGauge x d S p bp v)
        (fun j => P026SelectedDerivative.retainedOriginalGauge x d S p bp (a j)) := by
  let R := P026SelectedDerivative.retainedOriginalGauge x d S p bp
  let e := (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).toContinuousLinearEquiv
  letI : FiniteDimensional ℝ (F i) := (B).finiteDimensional i
  have h := congrArg (fun T : NativeOrdered 4 (q+1) AdjointModel => T (fun j => R (a j)))
    (retainedOriginal_covariant_transport x d n S hS hAb pos anchor hn Q hReduction i p bp hi s v hv hs)
  change fixedTensorTransport (q+1) R e ((P).D31.ordered i s v) (fun j => R (a j)) = _ at h
  rw [fixedTensorTransport_coherent] at h
  exact h

/-- The exact normalized native adjoint contracts the SAME original physical
reference derivative. The scalar minus and sqrt(2) enter through the literal
J(U^{-1}) lifts, exactly once, before differentiating. -/
theorem retainedNormalizedAdjoint_readback
    (i : (A).Chart) (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (t : E4 → F i × NativeAlternating 4 2 (F i)) (v : E4) (hv : v ∈ (A).domain i)
    (ht : DifferentiableAt ℝ t v) (a : Fin 1 → E4) :
    selectedCoordinates x d n S hS hAb anchor hn Q.D7 i
      (nativeNormalizedAdjoint Q.D8.metric C i t v a) =
      -P026Connection.tensorDerivative (actualAtlasCoverSmoothMetric S hS p)
        (P026Connection.retainedCoefficients x d S hS p)
        (retainedOldField x d n S hS hAb pos anchor hn Q hReduction 0 i p bp
          (fun y => normalizedScalarLift («A» := A) (V:=F) i (t y)))
        (P026SelectedDerivative.retainedOriginalGauge x d S p bp v)
        (fun j => P026SelectedDerivative.retainedOriginalGauge x d S p bp (a j)) -
      ∑ j : Fin 4,
        P026Connection.tensorDerivative (actualAtlasCoverSmoothMetric S hS p)
          (P026Connection.retainedCoefficients x d S hS p)
          (retainedOldField x d n S hS hAb pos anchor hn Q hReduction 2 i p bp
            (fun y => normalizedFormLift («A» := A) (V:=F) i (t y)))
          (P026SelectedDerivative.retainedOriginalGauge x d S p bp v)
          ![P026SelectedDerivative.retainedOriginalGauge x d S p bp
              (actualTangentFrame Q.D8.metric i v j),
            P026SelectedDerivative.retainedOriginalGauge x d S p bp
              (actualTangentFrame Q.D8.metric i v j),
            P026SelectedDerivative.retainedOriginalGauge x d S p bp (a 0)] := by
  have h0 := (normalizedScalarLift («A» := A) (V:=F) i).differentiableAt.comp v ht
  have h2 := (normalizedFormLift («A» := A) (V:=F) i).differentiableAt.comp v ht
  unfold nativeNormalizedAdjoint
  rw [ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.neg_apply,
    map_sub,map_neg,nativeDivergenceContraction_apply,map_sum]
  simp_rw [Analytic.W04.original_covariant_is_D31 x d n S hS hAb pos anchor hn Q hReduction]
  apply congrArg₂ HSub.hSub
  · exact congrArg Neg.neg
      (retainedOriginal_covariant_readback x d n S hS hAb pos anchor hn Q hReduction
        i p bp hi _ v hv h0 a)
  · apply Finset.sum_congr rfl
    intro j _
    have h := retainedOriginal_covariant_readback x d n S hS hAb pos anchor hn Q hReduction
      i p bp hi _ v hv h2 ![actualTangentFrame Q.D8.metric i v j,
        actualTangentFrame Q.D8.metric i v j,a 0]
    exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
