import GeometryLocalizationFrames
import P026GG31RetainedReadback
import P030RetainedFullNativeHodge

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

section TensorTransport
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

def fixedTensorTransport (q : ℕ) (R : E4 ≃L[ℝ] E4) (e : V ≃L[ℝ] W) :
    NativeOrdered 4 q V ≃L[ℝ] NativeOrdered 4 q W := by
  letI : FiniteDimensional ℝ (NativeOrdered 4 q V) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  letI : FiniteDimensional ℝ (NativeOrdered 4 q W) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  let L : NativeOrdered 4 q V ≃ₗ[ℝ] NativeOrdered 4 q W :=
    { toFun := fun T => e.toContinuousLinearMap.compContinuousMultilinearMap
        (T.compContinuousLinearMap (fun _ => R.symm.toContinuousLinearMap))
      invFun := fun T => e.symm.toContinuousLinearMap.compContinuousMultilinearMap
        (T.compContinuousLinearMap (fun _ => R.toContinuousLinearMap))
      left_inv := by
        intro T
        ext v
        change e.symm (e (T (fun j => R.symm (R (v j))))) = T v
        rw [e.symm_apply_apply]
        congr 1
        funext j
        exact R.symm_apply_apply (v j)
      right_inv := by
        intro T
        ext v
        change e (e.symm (T (fun j => R (R.symm (v j))))) = T v
        rw [e.apply_symm_apply]
        congr 1
        funext j
        exact R.apply_symm_apply (v j)
      map_add' := by
        intro T U
        ext v
        exact map_add e _ _
      map_smul' := by
        intro c T
        ext v
        exact map_smul e c _ }
  exact L.toContinuousLinearEquiv

theorem fixedTensorTransport_apply (q : ℕ) (R : E4 ≃L[ℝ] E4) (e : V ≃L[ℝ] W)
    (T : NativeOrdered 4 q V) (v : Fin q → E4) :
    fixedTensorTransport q R e T v = e (T (fun j => R.symm (v j))) := rfl

theorem fixedTensorTransport_coherent (q : ℕ) (R : E4 ≃L[ℝ] E4) (e : V ≃L[ℝ] W)
    (T : NativeOrdered 4 q V) (v : Fin q → E4) :
    fixedTensorTransport q R e T (fun j => R (v j)) = e (T v) := by
  rw [fixedTensorTransport_apply]
  congr 2
  funext j
  exact R.symm_apply_apply (v j)
end TensorTransport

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

open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor

def retainedTensorTransport (q : ℕ) (i : (A).Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) :
    NativeOrdered 4 q (F i) ≃L[ℝ] NativeOrdered 4 q AdjointModel := by
  letI : FiniteDimensional ℝ (F i) := (B).finiteDimensional i
  exact fixedTensorTransport q (P026SelectedDerivative.retainedOriginalGauge x d S p bp)
    (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).toContinuousLinearEquiv

def retainedOldField (q : ℕ) (i : (A).Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (s : E4 → NativeOrdered 4 q (F i)) :
    E4 → NativeOrdered 4 q AdjointModel := fun y =>
  retainedTensorTransport x d n S hS hAb pos anchor hn Q hReduction q i p bp
    (s ((P026SelectedDerivative.retainedOriginalGauge x d S p bp).symm y))

/-- Literal same-Q D31 covariant derivative in the actual retained gauge,
with old field constructed from the original selected fibre/tangent maps. -/
theorem retainedOriginal_covariant_transport {q : ℕ}
    (i : (A).Chart) (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (s : E4 → NativeOrdered 4 q (F i)) (z : E4) (hz : z ∈ (A).domain i)
    (hs : DifferentiableAt ℝ s z) :
    retainedTensorTransport x d n S hS hAb pos anchor hn Q hReduction (q+1) i p bp
      ((P).D31.ordered i s z) =
    P026Connection.tensorDerivative (actualAtlasCoverSmoothMetric S hS p)
      (P026Connection.retainedCoefficients x d S hS p)
      (retainedOldField x d n S hS hAb pos anchor hn Q hReduction q i p bp s)
      (P026SelectedDerivative.retainedOriginalGauge x d S p bp z) := by
  let R := P026SelectedDerivative.retainedOriginalGauge x d S p bp
  let e := (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).toContinuousLinearEquiv
  let t := retainedOldField x d n S hS hAb pos anchor hn Q hReduction q i p bp s
  letI : FiniteDimensional ℝ (F i) := (B).finiteDimensional i
  have hread (y : E4) (v : Fin q → E4) : t (R y) (fun j => R (v j)) = e (s y v) := by
    change fixedTensorTransport q R e (s (R.symm (R y))) (fun j => R (v j)) = _
    rw [R.symm_apply_apply,fixedTensorTransport_coherent]
  have ht : DifferentiableAt ℝ t (R z) := by
    have hs' : DifferentiableAt ℝ s (R.symm (R z)) := by rw [R.symm_apply_apply]; exact hs
    exact (retainedTensorTransport x d n S hS hAb pos anchor hn Q hReduction q i p bp).differentiableAt.comp
      (R z) (hs'.comp (R z) R.symm.differentiableAt)
  apply ContinuousMultilinearMap.ext
  intro v
  have h := P026SelectedDerivative.retained_ordered_read x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    i p bp hi s t z hz hs ht (Filter.Eventually.of_forall hread) (fun j => R.symm (v j))
  have hv : (fun j => R (R.symm (v j))) = v := by funext j; exact R.apply_symm_apply (v j)
  change e ((P).D31.ordered i s z (fun j => R.symm (v j))) =
    P026Connection.tensorDerivative (actualAtlasCoverSmoothMetric S hS p)
      (P026Connection.retainedCoefficients x d S hS p) t (R z) (fun j => R (R.symm (v j))) at h
  rw [hv] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
