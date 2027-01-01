import KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMeasureSheets001
import KnotHolonomy.ContractRevision20261110.FiniteCoverLocalMeasure
import KnotHolonomy.ContractRevision20261109.SourceOriginalCornerLocalVolume
import KnotHolonomy.ContractRevision20261109.SourceCornerChartBorelSet

/-!
The actual normalized incoming metric measure equals the ORIGINAL S.measure
on the actual outer physical collar.  Every local volume, finite-sheet and
null-divisor input is discharged for the same fixed map and same global g.
This is the incoming measure input for the same two-cap X, not its gluing.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasureMatch001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
open KnotHolonomy.ContractRevision20261109.SourceCornerChartImageMeasure
open KnotHolonomy.ContractRevision20261109.SourceOriginalCornerLocalVolume
open KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts
open KnotHolonomy.ContractRevision20261109.SourceCornerChartBorelSet
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricPhysical001
open SourceActualIncomingMetricWindows001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingBallDensity001 SourceActualIncomingBallCover001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMeasureSheets001
open FiniteCoverLocalMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def incomingPhysicalMatchingOpen : TopologicalSpace.Opens incomingCapBall :=
  incomingMetricOuterCollar ⊓ incomingOriginalMeasureCollarOpen x d

theorem incomingNativeBallMap_mem_physicalMatching (n : ℕ) (p : incomingCapBall) :
    incomingNativeBallMap n p ∈ incomingPhysicalMatchingOpen x d ↔
      p ∈ incomingPhysicalMatchingOpen x d := by
  change ((3 / 4 : ℝ) < ‖incomingNativeCover n p.val‖ ∧
      incomingNativeBallMap n p ∈ incomingOriginalMeasureCollarOpen x d) ↔
    ((3 / 4 : ℝ) < ‖p.val‖ ∧ p ∈ incomingOriginalMeasureCollarOpen x d)
  rw [incomingOriginalMeasureCollarOpen_iff, incomingOriginalMeasureCollarOpen_iff]
  change ((3 / 4 : ℝ) < ‖incomingNativeCover n p.val‖ ∧
      (1 / 2 : ℝ) < ‖incomingNativeCover n p.val‖ ∧ incomingNativeBallMap n p ∉ incomingCapDivisor) ↔
    ((3 / 4 : ℝ) < ‖p.val‖ ∧ (1 / 2 : ℝ) < ‖p.val‖ ∧ p ∉ incomingCapDivisor)
  simp only [incomingNativeCover_norm, incomingNativeBallMap_divisor_iff]

include hS in
theorem exists_incomingActualMetricVolume_physical_neighborhood
    (p : incomingCapBall) (hp : p ∈ incomingPhysicalMatchingOpen x d) :
    ∃ U : TopologicalSpace.Opens incomingCapBall, p ∈ U ∧
      (U : Set incomingCapBall) ⊆ incomingPhysicalMatchingOpen x d ∧
      InjOn (incomingMetricPhysicalTotal x d S) U ∧
      ∀ A, MeasurableSet A → A ⊆ U →
        incomingActualMetricVolume x d S hnu A =
          incomingOriginalCollarBallMeasure x d S (incomingNativeBallMap nu '' A) := by
  let F := incomingMetricPhysicalTotal x d S
  let g := incomingGlobalTensor x d S hnu
  obtain ⟨U₀, hp₀, hU₀, hInj⟩ := exists_incomingMetricPhysicalTotal_injective_neighborhood
    x d S hnu p hp.2
  let E := euclideanChart (𝓡 4) p
  have hpE : p ∈ E.source := euclideanChart_mem_source (𝓡 4) p (by
    simp [ModelWithCorners.isInteriorPoint_iff, extChartAt]
    rw [(chartAt E4 p).open_target.interior_eq]
    exact (chartAt E4 p).map_source (mem_chart_source E4 p))
  have hP : IsOpen (extChartAt (𝓡 4) (F p)).source := by
    rw [extChartAt_source]
    exact (chartAt E4 (F p)).open_source
  let T : TopologicalSpace.Opens (incomingOriginalMeasureCollarOpen x d) :=
    ⟨incomingMetricCoveredPhysical x d S ⁻¹' (extChartAt (𝓡 4) (F p)).source,
      hP.preimage (incomingMetricCoveredPhysical_smooth x d S hnu).continuous⟩
  let Tball : TopologicalSpace.Opens incomingCapBall :=
    ⟨Subtype.val '' (T : Set (incomingOriginalMeasureCollarOpen x d)),
      (incomingOriginalMeasureCollarOpen x d).isOpen.isOpenMap_subtype_val _ T.isOpen⟩
  have hpT : p ∈ Tball := by
    refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
    change incomingMetricCoveredPhysical x d S ⟨p, hp.2⟩ ∈ (extChartAt (𝓡 4) (F p)).source
    rw [← incomingMetricPhysicalTotal_on x d S ⟨p, hp.2⟩]
    exact mem_extChartAt_source (F p)
  let U : TopologicalSpace.Opens incomingCapBall :=
    ((U₀ ⊓ incomingPhysicalMatchingOpen x d) ⊓ ⟨E.source, E.open_source⟩) ⊓ Tball
  have hUphysical (y : incomingCapBall) (hy : y ∈ U) :
      F y ∈ (extChartAt (𝓡 4) (F p)).source := by
    obtain ⟨q, hq, rfl⟩ := hy.2
    change incomingMetricPhysicalTotal x d S q.val ∈ _
    rw [incomingMetricPhysicalTotal_on]
    exact hq
  refine ⟨U, ⟨⟨⟨hp₀, hp⟩, hpE⟩, hpT⟩, fun _ h => h.1.1.2,
    hInj.mono (fun _ h => h.1.1.1), ?_⟩
  intro A hA hAU
  obtain ⟨Q, hQ, hQt, _, hIm⟩ := cornerChartPoint_image_borel_domain (𝓡 4) p A hA
    (fun _ h => (hAU h).1.2)
  have hQm : MeasurableSet (cornerChartPoint (𝓡 4) p '' Q) := hIm ▸ hA
  have hm (w : E4) (hw : w ∈ Q) : cornerChartPoint (𝓡 4) p w ∈ A :=
    hIm ▸ mem_image_of_mem _ hw
  have hmD (w : E4) (hw : w ∈ Q) :
      cornerChartPoint (𝓡 4) p w ∈ incomingPhysicalMatchingOpen x d :=
    (hAU (hm w hw)).1.1.2
  have hi : InjOn (F ∘ cornerChartPoint (𝓡 4) p) Q := by
    intro u hu v hv he
    exact cornerChartPoint_injOn (𝓡 4) p (hQt hu) (hQt hv)
      (hInj (hAU (hm u hu)).1.1.1 (hAU (hm v hv)).1.1.1 he)
  have hDensity := originalS_parameter_image_eq_cornerDensity S (𝓡 4) hS
    g F p (F p) Q hQ hQt (by simp)
    (fun w hw => hUphysical _ (hAU (hm w hw))) hi
    (fun w hw => ((incomingMetricPhysicalTotal_smoothOn x d S hnu) _ (hmD w hw).2).contMDiffAt
      ((incomingOriginalMeasureCollarOpen x d).isOpen.mem_nhds (hmD w hw).2))
    (fun w hw u v => incomingGlobalTensor_original_metric x d S hS hnu _
      (le_of_lt (hmD w hw).1) (hmD w hw).2.2 u v)
  have hChart : incomingActualMetricVolume x d S hnu =
      cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p := by
    simpa only [incomingBall_chart_source, Measure.restrict_univ] using
      incomingActualMetricVolume_chart x d S hS hnu p
  have hVol : S.measure (F '' A) = incomingActualMetricVolume x d S hnu A := by
    have h : S.measure (F '' (cornerChartPoint (𝓡 4) p '' Q)) =
        cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          g p (cornerChartPoint (𝓡 4) p '' Q) := by
      rw [← Set.image_comp]
      exact hDensity.trans (cornerChartMeasure_image (𝓡 4) volume
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p Q hQ hQt hQm).symm
    rw [← hChart] at h
    simpa only [hIm] using h
  exact hVol.symm.trans (incomingOriginalCollarBallMeasure_physical_cover_image x d S A
    (fun y hy => (hAU hy).1.1.2.2)).symm

include hS in
theorem incomingActualPhysicalMeasure_restrict_matching :
    (incomingActualPhysicalMeasure x d S hnu).restrict (incomingPhysicalMatchingOpen x d) =
      (incomingOriginalCollarBallMeasure x d S).restrict (incomingPhysicalMatchingOpen x d) := by
  apply normalizedCoverMeasure_restrict_eq nu hnu (incomingNativeBallMap nu)
    (incomingNativeBallMap nu).continuous (incomingActualMetricVolume x d S hnu)
    (incomingOriginalCollarBallMeasure x d S) (incomingPhysicalMatchingOpen x d)
    (incomingPhysicalMatchingOpen x d).isOpen
  · intro y hy
    exact incomingNativeBallMap_evenlyCovered_n nu hnu y hy.2.2
  · intro z hz
    have hz' := (incomingNativeBallMap_mem_physicalMatching x d nu z).mp hz
    obtain ⟨U, hzU, hUD, hInj, hVol⟩ :=
      exists_incomingActualMetricVolume_physical_neighborhood x d S hS hnu z hz'
    exact ⟨U, U.isOpen, hzU, hVol⟩

include hS in
theorem incomingActualPhysicalMeasure_restrict_outer :
    (incomingActualPhysicalMeasure x d S hnu).restrict incomingMetricOuterCollar =
      (incomingOriginalCollarBallMeasure x d S).restrict incomingMetricOuterCollar := by
  have hremove (ρ : Measure incomingCapBall) (hρ : ρ incomingCapDivisor = 0) :
      ρ.restrict incomingMetricOuterCollar = ρ.restrict (incomingPhysicalMatchingOpen x d) := by
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ y ∂ρ, y ∉ incomingCapDivisor := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hρ
    filter_upwards [hne] with y hy
    apply propext
    constructor
    · intro ho
      refine ⟨ho, ?_⟩
      apply (incomingOriginalMeasureCollarOpen_iff x d y).mpr
      refine ⟨?_, hy⟩
      change (3 / 4 : ℝ) < ‖y.val‖ at ho
      linarith
    · exact fun h => h.1
  exact (hremove _ (incomingActualPhysicalMeasure_divisor_zero x d S hnu)).trans
    ((incomingActualPhysicalMeasure_restrict_matching x d S hS hnu).trans
      (hremove _ (incomingOriginalCollarBallMeasure_divisor_zero x d S)).symm)

include hS in
theorem incomingActualPhysicalMeasure_originalS_readback
    (A : Set incomingCapBall) (hA : MeasurableSet A) (hAo : A ⊆ incomingMetricOuterCollar) :
    incomingActualPhysicalMeasure x d S hnu A =
      S.measure (incomingOriginalMeasurePoint x d S.completion ''
        ((Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) ⁻¹' A)) := by
  have h := congrArg (fun ρ : Measure incomingCapBall => ρ A)
    (incomingActualPhysicalMeasure_restrict_outer x d S hS hnu)
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, inter_eq_left.mpr hAo] at h
  exact h.trans (incomingOriginalCollarBallMeasure_apply x d S A)

#print axioms exists_incomingActualMetricVolume_physical_neighborhood
#print axioms incomingActualPhysicalMeasure_restrict_matching
#print axioms incomingActualPhysicalMeasure_restrict_outer
#print axioms incomingActualPhysicalMeasure_originalS_readback
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasureMatch001
