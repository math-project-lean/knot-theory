import KnotHolonomy.ContractRevision20261109.SourceCapOriginalLocalVolume
import KnotHolonomy.ContractRevision20261109.SourceCornerChartBorelSet
import KnotHolonomy.ContractRevision20261109.SourceCapBoundaryIdentification

/-! Every strict-interior point of the SAME matched punctured cap collar
has a genuine open neighbourhood on which the original S.measure of the
actual physical image equals the SAME metric measure for every Borel set.
No local injectivity, smoothness or measure-density hypothesis is added
to the original S geometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapLocalMeasureEquality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension
open SourceCapMatchedCollarMetric SourceCornerChartMeasure SourceCapPhysicalSheetInjection
open SourceInteriorEuclideanCharts SourceCapBoundaryIdentification SourceCapOriginalLocalVolume
open SourceCornerChartBorelSet
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCap_originalS_sheet_borel_volume (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
        TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n))
      (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : Set (CapFilledCarrier x d n))
      (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
      (p : CapFilledCarrier x d n) (e : CapCyclicComplementCover x d n)
      (a : ASDGeometry.Complement S.completion)
      (A : Set (CapFilledCarrier x d n)) (hA : MeasurableSet A)
      (hAs : A⊆(euclideanChart (𝓡∂ 4) p).source) (hAW : A⊆W)
      (hAC : A⊆(capPuncturedSphereOpen x d n : Set _)∩(capFilledCoverChart x d n e).source)
      (hAP : capExtendedSpherePhysical x d n hn S k '' A⊆(extChartAt (𝓡 4) a).source),
    S.measure (capExtendedSpherePhysical x d n hn S k '' A)=σ A := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g σ hσ W hg p e a A hA hAs hAW hAC hAP
  obtain ⟨Q,hQ,hQt,hQi,hIm⟩ := cornerChartPoint_image_borel_domain (𝓡∂ 4) p A hA hAs
  have hQm : MeasurableSet (cornerChartPoint (𝓡∂ 4) p '' Q) := hIm ▸ hA
  have hm (w:E4) (hw:w∈Q) : cornerChartPoint (𝓡∂ 4) p w∈A := hIm ▸ mem_image_of_mem _ hw
  have h := actualCap_originalS_sheet_parameter_volume x d n hn S hS k g σ hσ W hg p e a Q
    hQ hQt hQi hQm (fun w hw=>hAW (hm w hw)) (fun w hw=>hAC (hm w hw))
    (fun w hw=>hAP (mem_image_of_mem _ (hm w hw)))
  simpa only [hIm] using h

theorem exists_actualCap_originalS_volume_neighborhood (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
        TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n))
      (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
      (p : CapFilledCarrier x d n) (hpW : p∈W) (hpC : p∈capPuncturedSphereOpen x d n)
      (hpI : ‖(capBranchedProjection x d n p).val‖<1),
    ∃ U : TopologicalSpace.Opens (CapFilledCarrier x d n),p∈U ∧
      (U : Set (CapFilledCarrier x d n))⊆(W : Set (CapFilledCarrier x d n))∩
      (capPuncturedSphereOpen x d n : Set (CapFilledCarrier x d n)) ∧
      InjOn (capExtendedSpherePhysical x d n hn S k) U ∧
      ∀ A,MeasurableSet A→A⊆U→S.measure (capExtendedSpherePhysical x d n hn S k '' A)=σ A := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g σ hσ W hg p hpW hpC hpI
  obtain ⟨e,he⟩ := hpC.1
  have hpe : p∈(capFilledCoverChart x d n e).source := by
    rw [←he]
    exact capFilledCoverChart_mem_source x d n e
  let F := capExtendedSpherePhysical x d n hn S k
  let E := euclideanChart (𝓡∂ 4) p
  have hpE : p∈E.source := euclideanChart_mem_source (𝓡∂ 4) p
    ((capFilled_isInteriorPoint_iff_norm_lt_one x d n hn p).mpr hpI)
  have hP : IsOpen (extChartAt (𝓡 4) (F p)).source := by
    rw [extChartAt_source]
    exact (chartAt E4 (F p)).open_source
  have h0 : IsOpen ((capPuncturedSphereOpen x d n : Set _)∩F ⁻¹' (extChartAt (𝓡 4) (F p)).source) :=
    (capExtendedSpherePhysical_smoothOn x d n hn S k).continuousOn.isOpen_inter_preimage
      (capPuncturedSphereOpen x d n).isOpen hP
  let U : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
    ⟨((capPuncturedSphereOpen x d n : Set _)∩F ⁻¹' (extChartAt (𝓡 4) (F p)).source)∩
      ((E.source∩(capFilledCoverChart x d n e).source)∩W),
      h0.inter ((E.open_source.inter (capFilledCoverChart x d n e).open_source).inter W.isOpen)⟩
  refine ⟨U,⟨⟨hpC,mem_extChartAt_source (F p)⟩,⟨⟨hpE,hpe⟩,hpW⟩⟩,?_,?_,?_⟩
  · intro z hz
    exact ⟨hz.2.2,hz.1.1⟩
  · intro z hz w hw heq
    exact capExtendedSpherePhysical_injOn_sheet x d n hn S k e
      ⟨hz.1.1,hz.2.1.2⟩ ⟨hw.1.1,hw.2.1.2⟩ heq
  · intro A hA hAU
    apply actualCap_originalS_sheet_borel_volume x d n hn S hS k g σ hσ W hg p e (F p) A hA
    · exact fun z hz=>(hAU hz).2.1.1
    · exact fun z hz=>(hAU hz).2.2
    · exact fun z hz=>⟨(hAU hz).1.1,(hAU hz).2.1.2⟩
    · rintro q ⟨z,hz,rfl⟩
      exact (hAU hz).1.2

#print axioms exists_actualCap_originalS_volume_neighborhood
end KnotHolonomy.ContractRevision20261109.SourceActualCapLocalMeasureEquality
