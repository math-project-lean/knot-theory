import P043OrdinaryCovariantJets
import P036OriginalJetNorm

/-! Equality of the actual ordinary I02 energy and original physical
finite-jet energy. The inverse Gram is that of the original pulled-back
D8 metric, and the fibre identification is an actual linear isometry. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryCovariantEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open KnotHolonomy.P002I02 P026Ordinary P026OrdinaryCurvature P026Connection GG28Construction
open KnotHolonomy.P036OriginalNativePhysicalCore KnotHolonomy.P036OriginalAllJets NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
variable (gcap : ∀ _z : CapFilledCarrier x d n, E4→L[ℝ] E4→L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7)
  (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
  (i : D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (hi : D7.charts.finite.index i=.inr (.inr (.inr ⟨q,a⟩)))
local notation "Conn" => D01NativeCore.originalCoefficients D7.native D8.metric F C

theorem colour_pairing {r : ℕ} (z : E4) (T U : NativeOrdered 4 r (F i)) :
    nativeOrderedPairing D8.metric i z T U=
      nativeOrderedPairing (V:=fun _=>AdjointModel) D8.metric i z
        (tensorCoordinates (e i) T) (tensorCoordinates (e i) U) := by
  unfold nativeOrderedPairing
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  exact ((e i).inner_map_map _ _).symm

include hi D8 in
theorem tangent_bijective (z : E4) (hz : z∈D7.native.domain i) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z).toLinearMap := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z
  have hinj : Function.Injective L := by
    intro u v h
    by_contra hne
    have hnz : u-v≠0 := sub_ne_zero.mpr hne
    have hp := D8.metric.positive i z hz (u-v) hnz
    rw [P043OrdinaryMetricReadback.metric_physical x d n S hn D7 gcap D8 i q a hi
      z (u-v) (u-v) hz] at hp
    have hzero : L (u-v)=0 := by rw [map_sub,h,sub_self]
    change 0<S.metricData.metric.tensor (ordinaryPoint x d S q a z) (L (u-v)) (L (u-v)) at hp
    simpa [hzero] using hp
  exact ⟨hinj,(LinearMap.injective_iff_surjective).mp hinj⟩

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)
local notation "T" => (⟨physicalTensor S R s,physicalTensor_smooth S R s⟩ : SmoothTensor S r)

include hi D31 in
theorem local_jet_pairing
    (coreQ : D01NativeCore.CoreAt D7.native F (M.native hS hAb) r)
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (m : ℕ) (z : E4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀ y∈U, ∀ b : Fin r→E4, e i (coreQ.val i y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    nativeOrderedPairing D8.metric i z
      (orderedCovariantTensorJet Conn coreQ m i z)
      (orderedCovariantTensorJet Conn coreQ m i z)=
      ‖ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _=>1) (physicalTensor S R s) m (ordinaryPoint x d S q a z)‖^2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  let p := ordinaryPoint x d S q a z
  let J := jet S T m
  let N := tensorCoordinates (e i) (orderedCovariantTensorJet Conn coreQ m i z)
  let L := mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z
  have hC : ∀ v : Fin (r+m)→E4,
      N v=(actualOriginalFrame S.bundle p).symm (J.val p (fun j=>L (v j))) := by
    intro v
    exact P043OrdinaryCovariantJets.local_all_jets x d n S hS hAb anchor hn D7 gcap D8 M D31
      i q a hi R s coreQ U hU hUi m z hz v hread
  have hnorm := actualWeightedTensor_norm_sq_of_pullback S.metricData.metric p AdjointModel
    ASDDomains.coefficientBasis J.val L.toLinearMap
    (tangent_bijective x d n S hn D7 gcap D8 i q a hi z (hUi hz))
    (actualOriginalFrame S.bundle p).symm N hC
  have hgram : actualTangentPullbackGram S.metricData.metric p L.toLinearMap=
      metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (D8.metric.tensor i z) := by
    ext b c
    exact (P043OrdinaryMetricReadback.metric_physical x d n S hn D7 gcap D8 i q a hi z
      (EuclideanSpace.basisFun (Fin 4) ℝ b) (EuclideanSpace.basisFun (Fin 4) ℝ c) (hUi hz)).symm
  rw [hgram] at hnorm
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _=>1) J.val p‖^2=
      nativeOrderedPairing (V:=fun _=>AdjointModel) D8.metric i z N N at hnorm
  exact (colour_pairing x d n S hS hAb anchor hn D7 gcap D8 i z _ _).trans
    ((KnotHolonomy.P036OriginalJetNorm.revisedJet_weighted_norm_sq S T (fun _=>1) m p).trans hnorm).symm

include hi D31 in
theorem local_energy
    (coreQ : D01NativeCore.CoreAt D7.native F (M.native hS hAb) r)
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (m : ℕ) (z : E4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀ y∈U, ∀ b : Fin r→E4, e i (coreQ.val i y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    nativeJetEnergy Conn D8.metric coreQ m i z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m
        (.inr (ordinaryPoint x d S q a z)) (regularCenter S (ordinaryPoint x d S q a z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  rw [←nativeJetPairing_self_eq_energy Conn D8.metric coreQ m i z (hUi hz),
    ←nativeJetPairing_self_eq_energy (originalNativeConnection S hS) (originalNativeMetric S hS)
      s m (.inr (ordinaryPoint x d S q a z)) (regularCenter S (ordinaryPoint x d S q a z))
      (regularCenter_mem S (ordinaryPoint x d S q a z))]
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro j _
  exact (local_jet_pairing x d n S hS hAb anchor hn D7 gcap D8 M D31 i q a hi R s
    coreQ U hU hUi j z hz hread).trans
      (KnotHolonomy.P036OriginalJetNorm.physical_weightedJet_norm_sq S hS R s j (ordinaryPoint x d S q a z))

#print axioms tangent_bijective
#print axioms local_jet_pairing
#print axioms local_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryCovariantEnergy
