import P043OrdinaryCovariantEnergy
import P043NativeMultiplierEnergy


/-! Local original ordinary-copy energy. Only a smooth local raw tensor
and its literal value are used; no globally supported unweighted copy is
assumed before multiplication by the actual rotation cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOrdinaryMultiplier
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
open P043NativeTensorAlgebra P043NativeMultiplierEnergy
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
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)
local notation "T" => (⟨physicalTensor S R s,physicalTensor_smooth S R s⟩ : SmoothTensor S r)

include hi D31 in
theorem raw_all_jets
    (t : E4→NativeOrdered 4 r (F i))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (ht : ContDiffOn ℝ ∞ t U)
    (m : ℕ) (z : E4) (hz : z∈U) (v : Fin (r+m)→E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀y∈U,∀b : Fin r→E4,e i (t y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    e i (P043NativeTensorAlgebra.jet ((Conn).christoffel i) ((Conn).coefficient i) t m z v)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
        ((jet S T m).val (ordinaryPoint x d S q a z)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  induction m generalizing z with
  | zero => exact hread z hz v
  | succ m ih =>
    let p := ordinaryPoint x d S q a z
    have hp : p∈(extChartAt (𝓡 4) p).source := mem_extChartAt_source p
    have hreg : actualCoordinates x d S q a p z∈originalRegularDomain S p := by
      simpa [actualCoordinates,extChartAt] using originalRegularDomain_self S p
    have hs := P043NativeTensorAlgebra.jet_smoothOn ((Conn).christoffel i) ((Conn).coefficient i)
      t hU ((P026LC.nativeLC_smooth D7.native D8.metric i).mono hUi)
      ((selectedCoefficients_smooth x d S hS hAb anchor hn D7 i).mono hUi) ht m
    rw [P043NativeTensorAlgebra.jet_succ,←orderedCovariantTensor_eq_derivative Conn i,
      ←D01NativeCore.ordered_eq_I02 D7.native D8.metric F (M.native hS hAb) C D31]
    exact P043OrdinaryPhysicalStep.physical_step_in_chart x d n S hS hAb anchor hn
      D7 gcap D8 M D31 i q a hi (jet S T m).val (jet S T m).property
      (P043NativeTensorAlgebra.jet ((Conn).christoffel i) ((Conn).coefficient i) t m)
      U hU hUi hs p z hz hreg v (fun y hy b=>ih y hy b) hp

include hi D31 in
theorem raw_pairing
    (t : E4→NativeOrdered 4 r (F i))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (ht : ContDiffOn ℝ ∞ t U)
    (m : ℕ) (z : E4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀y∈U,∀b : Fin r→E4,e i (t y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    coefficientEnergy (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z)
      (P043NativeTensorAlgebra.jet ((Conn).christoffel i) ((Conn).coefficient i) t m z)=
      ‖ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _=>1) (physicalTensor S R s) m (ordinaryPoint x d S q a z)‖^2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  let p := ordinaryPoint x d S q a z
  let J := jet S T m
  let j := P043NativeTensorAlgebra.jet ((Conn).christoffel i) ((Conn).coefficient i) t m z
  let N := tensorCoordinates (e i) j
  let L := mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z
  have hC : ∀v : Fin (r+m)→E4,
      N v=(actualOriginalFrame S.bundle p).symm (J.val p (fun k=>L (v k))) :=
    fun v=>raw_all_jets x d n S hS hAb anchor hn D7 gcap D8 M D31
      i q a hi R s t U hU hUi ht m z hz v hread
  have hnorm := actualWeightedTensor_norm_sq_of_pullback S.metricData.metric p AdjointModel
    ASDDomains.coefficientBasis J.val L.toLinearMap
    (P043OrdinaryCovariantEnergy.tangent_bijective x d n S hn D7 gcap D8 i q a hi z (hUi hz))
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
  apply (nativeOrderedEnergy_eq_intrinsic D8.metric i z (hUi hz) j).trans
  exact (P043OrdinaryCovariantEnergy.colour_pairing x d n S hS hAb anchor hn D7 gcap D8 i z j j).trans
    ((KnotHolonomy.P036OriginalJetNorm.revisedJet_weighted_norm_sq S T (fun _=>1) m p).trans hnorm).symm

include hi D31 in
theorem raw_energy
    (t : E4→NativeOrdered 4 r (F i))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (ht : ContDiffOn ℝ ∞ t U)
    (m : ℕ) (z : E4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀y∈U,∀b : Fin r→E4,e i (t y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    jetEnergy ((Conn).christoffel i) ((Conn).coefficient i) t m
      (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m
        (.inr (ordinaryPoint x d S q a z)) (regularCenter S (ordinaryPoint x d S q a z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  rw [←nativeJetPairing_self_eq_energy (originalNativeConnection S hS) (originalNativeMetric S hS)
    s m (.inr (ordinaryPoint x d S q a z)) (regularCenter S (ordinaryPoint x d S q a z))
    (regularCenter_mem S (ordinaryPoint x d S q a z))]
  unfold jetEnergy nativeJetPairing
  apply Finset.sum_congr rfl
  intro j hj
  exact (raw_pairing x d n S hS hAb anchor hn D7 gcap D8 M D31
    i q a hi R s t U hU hUi ht j z hz hread).trans
      (KnotHolonomy.P036OriginalJetNorm.physical_weightedJet_norm_sq S hS R s j
        (ordinaryPoint x d S q a z))

include hi D31 in
theorem multiplied_raw_energy
    (t : E4→NativeOrdered 4 r (F i))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (ht : ContDiffOn ℝ ∞ t U) (rho : E4→ℝ) (hrho : ContDiffOn ℝ ∞ rho U)
    (m : ℕ) (z : E4) (hz : z∈U) (B : ℝ) (hB : 0≤B)
    (hjets : ∀k≤m,coefficientL1 (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z)
      (P043NativeTensorAlgebra.jet ((Conn).christoffel i) (0 : E4→E4→L[ℝ]ℝ→L[ℝ]ℝ)
        (scalarSeed rho) k z)≤B) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (∀y∈U,∀b : Fin r→E4,e i (t y b)=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a y)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a y)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) y (b j)))) →
    jetEnergy ((Conn).christoffel i) ((Conn).coefficient i) (fun y=>rho y • t y) m
      (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) z ≤
      (multiplierBudget 4 r m B)^2 *
        nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m
          (.inr (ordinaryPoint x d S q a z)) (regularCenter S (ordinaryPoint x d S q a z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hread
  rw [←raw_energy x d n S hS hAb anchor hn D7 gcap D8 M D31 i q a hi R s
    t U hU hUi ht m z hz hread]
  exact scalar_mul_jet_energy_bound ((Conn).christoffel i) ((Conn).coefficient i)
    hU ((P026LC.nativeLC_smooth D7.native D8.metric i).mono hUi)
    ((selectedCoefficients_smooth x d S hS hAb anchor hn D7 i).mono hUi)
    rho t hrho ht m z hz (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) B hB hjets

#print axioms raw_all_jets
#print axioms raw_pairing
#print axioms raw_energy
#print axioms multiplied_raw_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOrdinaryMultiplier
