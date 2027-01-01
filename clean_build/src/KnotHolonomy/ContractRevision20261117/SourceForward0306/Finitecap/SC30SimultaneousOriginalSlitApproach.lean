import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30ActualSlitMVArmVanishing
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (hn : 0<n) (p : CapSurface x)
private abbrev rad (j : Fin n) (t : unitInterval) :=
  currentRadialFilledMap x d n hn (currentNumberedRadialSheet x d n hn j) (p,t)
theorem trueOrderedSlitApproach (W : Set (CapFilledCarrier x d n)) (ho : IsOpen W)
    (hp : capBranchInclusion x d n p ∈ W) :
    ∃ t : unitInterval,t<1 ∧ ∀ j : Fin n,rad x d n hn p j t ∈ slitOpenPart x d n ∩ W := by
  let S := ⋂ j : Fin n, (rad x d n hn p j) ⁻¹' W
  have hS : IsOpen S := isOpen_iInter_of_finite (fun j =>
    ho.preimage ((currentRadialFilledMap x d n hn _).continuous.comp (continuous_const.prodMk continuous_id)))
  have hone : (1:unitInterval) ∈ S := by
    apply mem_iInter.mpr;intro j
    change currentRadialFilledMap x d n hn _ (p,1) ∈ W
    rw [currentRadialFilledMap_axis];exact hp
  have hc : (1:unitInterval) ∈ closure (Iio (1:unitInterval)) := by
    rw [closure_Iio' (show (Iio (1:unitInterval)).Nonempty from ⟨0,by change (0:ℝ)<1;norm_num⟩)]
    exact (show (1:unitInterval) ≤ 1 from le_rfl)
  obtain ⟨t,ht,ht'⟩ := (mem_closure_iff.mp hc) S hS hone
  refine ⟨t,ht',fun j => ⟨?_,mem_iInter.mp ht j⟩⟩
  apply (slitOpenPart_iff x d n _).mpr
  rw [currentRadialFilledMap_projection]
  exact capRadialInterior_not_mem_curtain x d p t.val t.property.1 ht'
#print axioms trueOrderedSlitApproach
theorem trueOriginalBranchChartMeetsAllSheets :
    ∃ t : unitInterval,t<1 ∧ ∀ j : Fin n, rad x d n hn p j t ∈
      slitOpenPart x d n ∩ range (capFullChartMap x d n p) :=
  trueOrderedSlitApproach x d n hn p _ (SourceCapFilledChartEmbedding.capFullChartImage_isOpen x d n hn p)
    (SourceCapFilledChartEmbedding.capBranchPoint_mem_fullChart x d n p)
#print axioms trueOriginalBranchChartMeetsAllSheets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
