import P040DG11TargetRechart

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GC01 GC02 DG01 DG07 P040DG03 P040DG11

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance targetAtlas : ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance targetManifold : IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance targetT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn

/-- The positive chart from the same PD11 package is differentiable in
the actual manifold chart, in both directions at the selected point. -/
theorem originalPositiveChart_chartAt_differentiable (p : doubleTop x d n hn) :
    DifferentiableAt ℝ
      (fun u => originalPositiveChart x d n hn p ((chartAt DoubleCoordinates p).symm u))
      (chartAt DoubleCoordinates p p) ∧
    DifferentiableAt ℝ
      (fun u => chartAt DoubleCoordinates p ((originalPositiveChart x d n hn p).symm u))
      (originalPositiveChart x d n hn p p) := by
  let G := PD11.originalPhysicalGenerators x d n hn
  let law := PD11.originalPhysicalOrientation x d n hn
  let i := PD11.originalPhysicalChartIndex x d n hn p
  let j := originalChartAtIndex x d n hn p
  let L : DoubleCoordinates ≃L[ℝ] E4 :=
    (PD05.actualPointOrientationCorrectionIso
      (actualDoubleGeneratorCalibration x d n hn i (G i p)) (law.2.1 i (G i p))).trans
      tangentNormalSplit4.symm
  have hi : p ∈ (G i).source := by
    simpa [G,i,originalPositiveChart,SC25.correctedGeneratorChart,
      PD05.signedNativePointChart,PD05.convertChartModel] using originalPositiveChart_mem x d n hn p
  have hj : p ∈ (G j).source := by
    rw [show G j = chartAt DoubleCoordinates p from originalChartAtIndex_spec x d n hn p]
    exact mem_chart_source DoubleCoordinates p
  have hji := SC25.generator_overlap_differentiable x d n hn G law j i p hj hi
  have hij := SC25.generator_overlap_differentiable x d n hn G law i j p hi hj
  rw [show G j = chartAt DoubleCoordinates p from originalChartAtIndex_spec x d n hn p] at hji hij
  constructor
  · change DifferentiableAt ℝ (fun u => L (G i ((chartAt DoubleCoordinates p).symm u)))
      (chartAt DoubleCoordinates p p)
    exact L.differentiableAt.comp _ hji
  · change DifferentiableAt ℝ
      (fun u => chartAt DoubleCoordinates p ((G i).symm (L.symm u))) (L (G i p))
    have hij' : DifferentiableAt ℝ
        (fun u => chartAt DoubleCoordinates p ((G i).symm u)) (L.symm (L (G i p))) := by
      simpa only [L.symm_apply_apply] using hij
    exact hij'.comp _ L.symm.differentiableAt

theorem actualInterior_mem_atlas (Q : CapFilledCarrier x d n) :
    actualDoubleInteriorChart x d n hn true Q ∈
      atlas DoubleCoordinates (ActualAuxiliaryDouble x d n hn) := by
  have H := (actualGC01Data x d n hn).certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hAtlas,_⟩ := H
  change actualDoubleInteriorChart x d n hn true Q ∈ (actualGC01Data x d n hn).atlas.atlas
  rw [hAtlas]
  exact Or.inr ⟨(true,Q),rfl⟩

theorem raw_atlas_chart_overlap
    (e : OpenPartialHomeomorph (doubleTop x d n hn) DoubleCoordinates)
    (hem : e ∈ atlas DoubleCoordinates (ActualAuxiliaryDouble x d n hn))
    (p : doubleTop x d n hn) (hp : p ∈ e.source) :
    DifferentiableAt ℝ (fun u => chartAt DoubleCoordinates p (e.symm u)) (e p) ∧
    DifferentiableAt ℝ (fun u => e ((chartAt DoubleCoordinates p).symm u))
      (chartAt DoubleCoordinates p p) := by
  have he : e ∈ IsManifold.maximalAtlas DoubleModel ∞ (doubleTop x d n hn) :=
    IsManifold.subset_maximalAtlas hem
  have hc : chartAt DoubleCoordinates p ∈ IsManifold.maximalAtlas DoubleModel ∞ (doubleTop x d n hn) :=
    IsManifold.chart_mem_maximalAtlas p
  have eread : e.symm (e p) = p := e.left_inv hp
  have cread : (chartAt DoubleCoordinates p).symm (chartAt DoubleCoordinates p p) = p :=
    (chartAt DoubleCoordinates p).left_inv (mem_chart_source DoubleCoordinates p)
  constructor
  · have hd : ContMDiffAt DoubleModel DoubleModel ∞ (chartAt DoubleCoordinates p) (e.symm (e p)) := by
      rw [eread]
      exact contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source DoubleCoordinates p)
    exact ((hd.comp (e p)
      (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp))).contDiffAt).differentiableAt (by simp)
  · have hd : ContMDiffAt DoubleModel DoubleModel ∞ e
        ((chartAt DoubleCoordinates p).symm (chartAt DoubleCoordinates p p)) := by
      rw [cread]
      exact contMDiffAt_of_mem_maximalAtlas he hp
    exact ((hd.comp (chartAt DoubleCoordinates p p)
      (contMDiffAt_symm_of_mem_maximalAtlas hc
        ((chartAt DoubleCoordinates p).map_source (mem_chart_source DoubleCoordinates p)))).contDiffAt).differentiableAt (by simp)

/-- The raw actual first-copy coordinates and the fixed positive target
chart are differentiably compatible at the literal physical point. -/
theorem actualInterior_positive_overlap
    (Q : CapFilledCarrier x d n) (p : doubleTop x d n hn)
    (hp : p ∈ (actualDoubleInteriorChart x d n hn true Q).source) :
    let e := PD05.convertChartModel tangentNormalSplit4.symm
      (actualDoubleInteriorChart x d n hn true Q)
    let C := originalPositiveChart x d n hn p
    DifferentiableAt ℝ (fun u => C (e.symm u)) (e p) ∧
      DifferentiableAt ℝ (fun u => e (C.symm u)) (C p) := by
  let e := actualDoubleInteriorChart x d n hn true Q
  let e4 := PD05.convertChartModel tangentNormalSplit4.symm e
  let c := chartAt DoubleCoordinates p
  let C := originalPositiveChart x d n hn p
  have hraw := raw_atlas_chart_overlap x d n hn e (actualInterior_mem_atlas x d n hn Q) p hp
  have hpos := originalPositiveChart_chartAt_differentiable x d n hn p
  have e4mem : p ∈ e4.source := ⟨hp,trivial⟩
  have hc : p ∈ c.source := mem_chart_source DoubleCoordinates p
  have h1 : DifferentiableAt ℝ (fun u => c (e4.symm u)) (e4 p) := by
    change DifferentiableAt ℝ (fun u => c (e.symm (tangentNormalSplit4 u)))
      (tangentNormalSplit4.symm (e p))
    have hraw' : DifferentiableAt ℝ (fun u => c (e.symm u))
        (tangentNormalSplit4 (tangentNormalSplit4.symm (e p))) := by
      simpa only [tangentNormalSplit4.apply_symm_apply] using hraw.1
    exact hraw'.comp _ tangentNormalSplit4.differentiableAt
  have h2 : DifferentiableAt ℝ (fun u => e4 (c.symm u)) (c p) :=
    tangentNormalSplit4.symm.differentiableAt.comp _ hraw.2
  exact ⟨chartTransition_differentiable_trans e4 c C p e4mem hc h1 hpos.1,
    chartTransition_differentiable_trans C c e4 p (originalPositiveChart_mem x d n hn p) hc hpos.2 h2⟩

#print axioms originalPositiveChart_chartAt_differentiable
#print axioms actualInterior_mem_atlas
#print axioms actualInterior_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
