import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarCanonicalSignTransport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

structure CalibratedLocalBoundaryFlowChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] (B : Set M) (γ : M × ℝ → M) (p : M) (σ : M → ℝ)
    extends OrientedLocalBoundaryFlowChart B γ p where
  calibration_transport : ∀ b ∈ domain ∩ B, ∀ t ∈ Set.Ico 0 time, σ (γ (b,t)) = σ b

theorem actualGlobalFlow_local_calibrated_chart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) (A : ℝ), 0 < A →
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 A) →
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) →
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 A,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 A) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      Nonempty (CalibratedLocalBoundaryFlowChart (actualBoundary x d n hn) γ p
        (actualFilledPointCalibration x d n hn p)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  dsimp only
  intro γ A hA hc hi hd
  obtain ⟨C⟩ := actualGlobalFlow_local_oriented_chart x d n hn p hp γ A hA hc hi hd
  obtain ⟨W,hW,hpW,hWs,a,ha,haA,htransport⟩ :=
    actualCollar_canonicalCalibration_transport x d n hn p hp γ A hA hc (hi p hp)
  let D := C.domain ∩ W
  let ε := min C.time a
  have hbC : ∀ b ∈ D ∩ actualBoundary x d n hn, b ∈ C.domain ∩ actualBoundary x d n hn :=
    fun b hb => ⟨hb.1.1,hb.2⟩
  have htC : Set.Ico 0 ε ⊆ Set.Ico 0 C.time := fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hta : Set.Ico 0 ε ⊆ Set.Ico 0 a := fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  exact ⟨{
    domain := D
    domain_open := C.domain_open.inter hW
    center_mem := ⟨C.center_mem,hpW⟩
    domain_chartSource := fun b hb => C.domain_chartSource hb.1
    time := ε
    time_pos := lt_min C.time_pos ha
    chart := C.chart
    center_source := C.center_source
    center_target := C.center_target
    positive := C.positive
    maps_to_native := C.maps_to_native
    smooth := C.smooth
    inverse_smooth := C.inverse_smooth
    encode_mem := fun b hb t ht => C.encode_mem b (hbC b hb) t (htC ht)
    readback := fun b hb t ht => C.readback b (hbC b hb) t (htC ht)
    positive_jacobian := fun b hb t ht => C.positive_jacobian b (hbC b hb) t (htC ht)
    calibration_transport := fun b hb t ht => (htransport b ⟨hb.1.2,hb.2⟩ t (hta ht)).2
  }⟩

#print axioms actualGlobalFlow_local_calibrated_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
