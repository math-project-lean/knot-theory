import P043RotationRetained

/-! Exact all-rank metric contraction under the original retained gauge.
The frame on the old side is the image of the same Q metric frame. Its
orthonormality is a consequence of the original metric readback, so the
conclusion is equality of the actual I02 inverse-Gram pairing. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026SelectedDerivative
open KnotHolonomy.P002I02 NativeFiniteJets
open KnotHolonomy.ContractRevision20261020
open NativeEuclideanMetricTensor NativeSmoothNormalCoverMetric NativeNormalCoverLeviCivita

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
variable (i : D7.native.Chart) (p : Completion.Surface d.disk)
  (bp : retained949Domain x d n S p)
  (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
local notation "Q" => retainedOriginalGauge x d S p bp

theorem original_metric_model (z v w : E4) :
    actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p) z v w=
      (originalNativeMetric S hS).tensor (.inl p) z v w := by
  change (actualAtlasCoverSmoothMetric S hS p).tensor z
    ((NormedSpace.fromTangentSpace z).symm v)
    ((NormedSpace.fromTangentSpace z).symm w)=_
  rw [actualAtlasCoverSmoothMetric,actualSmoothNormalCoverMetric_tensor]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [NativeNormalCoverMetricRegularity.actualCoverMetricTensor_apply]
  rfl

include hi in
theorem metric_read (z v w : E4) :
    D8.metric.tensor i z v w=
      (originalNativeMetric S hS).tensor (.inl p) (Q z) (Q v) (Q w) := by
  rw [retained_metric_read x d S hS hn gcap D7 D8 i p bp hi]
  exact original_metric_model x d n S hS p (Q z) (Q v) (Q w)

include hi in
theorem ordered_pairing_read {r : ℕ} (z : E4) (hz : z∈D7.native.domain i)
    (T U : NativeOrdered 4 r (F i)) (t u : NativeOrdered 4 r AdjointModel)
    (hT : ∀ v : Fin r→E4, e i (T v)=t (fun j=>Q (v j)))
    (hU : ∀ v : Fin r→E4, e i (U v)=u (fun j=>Q (v j))) :
    nativeOrderedPairing D8.metric i z T U=
      nativeOrderedPairing (V:=OriginalNativeColour S) (originalNativeMetric S hS) (.inl p) (Q z) t u := by
  let f := Geometry.GG37.nativeMetricFrame D7.native D8.metric i z
  let h := fun j=>Q (f j)
  have hf := Geometry.GG37.nativeMetricFrame_orthonormal D7.native D8.metric i z hz
  have hh (a b : Fin 4) :
      (originalNativeMetric S hS).tensor (.inl p) (Q z) (h a) (h b)=
        if a=b then 1 else 0 := by
    rw [←metric_read x d n S hS hn gcap D7 D8 i p bp hi]
    exact hf a b
  rw [←pairing_in_any_actual_orthonormalFrame D8.metric i z f hf,
    ←pairing_in_any_actual_orthonormalFrame (V:=OriginalNativeColour S) (originalNativeMetric S hS) (.inl p) (Q z) h hh]
  apply Finset.sum_congr rfl
  intro a _
  calc
    inner ℝ (T (fun j=>f (a j))) (U (fun j=>f (a j))) =
      inner ℝ (e i (T (fun j=>f (a j)))) (e i (U (fun j=>f (a j)))) :=
        ((e i).inner_map_map _ _).symm
    _ = _ := by rw [hT,hU]; rfl

#print axioms original_metric_model
#print axioms metric_read
#print axioms ordered_pairing_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RetainedCovariantMetric
