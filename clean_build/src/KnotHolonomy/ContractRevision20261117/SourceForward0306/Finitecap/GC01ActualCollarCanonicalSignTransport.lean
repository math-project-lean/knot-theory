import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualPointCalibrationNeighborhood
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOrientedLocalCollarChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas






/-- Actual canonical calibration is transported for one produced common
positive time and a whole original boundary neighborhood. -/
theorem actualCollar_canonicalCalibration_transport (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (A : ℝ) (hA : 0 < A)
    (hc : ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 A))
    (hi : γ (p,0) = p) :
    ∃ W : Set (CapFilledCarrier x d n), IsOpen W ∧ p ∈ W ∧
      W ⊆ (capFilledChartAt x d n hn p).source ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧
      ∀ b ∈ W ∩ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 δ,
        γ (b,t) ∈ (capFilledChartAt x d n hn p).source ∧
        actualFilledPointCalibration x d n hn p (γ (b,t)) =
          actualFilledPointCalibration x d n hn p b := by
  obtain ⟨U,hU,hpU,hUs,hcal⟩ := actualFilledPointCalibration_neighborhood x d n hn p
  have hc0 : ContinuousWithinAt γ (actualBoundary x d n hn ×ˢ Set.Ici 0) (p,0) := by
    have h := hc (p,0) ⟨hp,le_rfl,hA⟩
    change Tendsto γ (nhdsWithin (p,0) (actualBoundary x d n hn ×ˢ Set.Ico 0 A)) (𝓝 (γ (p,0))) at h
    rw [nhdsWithin_prod_eq,nhdsWithin_Ico_eq_nhdsGE hA,←nhdsWithin_prod_eq] at h
    exact h
  obtain ⟨N,hN,a,ha,hstay⟩ := joint_positive_uniform_stay γ (actualBoundary x d n hn) p hc0 hU (hi.symm ▸ hpU)
  obtain ⟨T,hT,hTN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  obtain ⟨R,hRT,hR,hpR⟩ := mem_nhds_iff.mp hT
  refine ⟨R ∩ U,hR.inter hU,⟨hpR,hpU⟩,fun _ hb => hUs hb.2,min a A,lt_min ha hA,min_le_right _ _,?_⟩
  intro b hb t ht
  have ht' : t ∈ Set.Ico 0 a := ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hy := hstay b (hTN ⟨hRT hb.1.1,hb.2⟩) t ht'
  exact ⟨hUs hy,(hcal _ hy).trans (hcal _ hb.1.2).symm⟩

#print axioms actualCollar_canonicalCalibration_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
