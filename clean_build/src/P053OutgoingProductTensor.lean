import P053OutgoingProductAxisCoverage
import P053OutgoingProductRegularTensor
import P053OutgoingFixedSheetTensor

/-! The original ordered tensor on every full outgoing product chart.
The root data appearing in the regular totalizer only select values off
its domain. On the actual deep chart, every regular point has the literal
physical readback and every axis point has an original full-lift model.
Uniqueness on the dense regular locus gives a smooth linear extension. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingProductTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundaryConnectionRestriction
open _root_.P053.OutgoingNativeCoordinateChange

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def deepDomain (ia : OutgoingChartIndex x d n hn × ℝ) : Set (Model 4) :=
  (outgoingCylinderChartE4 x d n hn ia).target ∩
    (outgoingCylinderChartE4 x d n hn ia).symm ⁻¹'
      {p : OutgoingBoundary x d n × ℝ | 1 < p.2}

def regularLocus (ia : OutgoingChartIndex x d n hn × ℝ) : Set (Model 4) :=
  {z | ((outgoingCylinderChartE4 x d n hn ia).symm z).1 ∈ outgoingRegularBoundaryOpen x d n}

theorem deepDomain_open (ia : OutgoingChartIndex x d n hn × ℝ) :
    IsOpen (deepDomain x d n hn ia) :=
  (outgoingCylinderChartE4 x d n hn ia).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (outgoingCylinderChartE4 x d n hn ia).open_target (isOpen_lt continuous_const continuous_snd)

variable (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap) (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)

theorem regularDomain_eq (ia : OutgoingChartIndex x d n hn × ℝ) :
    P053OutgoingRegularTensor.domain x d n hn R cap a₀ y₀ ia =
      deepDomain x d n hn ia ∩ regularLocus x d n hn ia := by
  ext z
  rw [P053OutgoingRegularTensor.domain_iff]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  tauto

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S)

local instance productOrderedSMul (q : ℕ) : SMul ℝ (NativeOrdered 4 q AdjointModel) := inferInstance

def regularLinear (q : ℕ) (ia : OutgoingChartIndex x d n hn × ℝ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) where
  toFun a := P053OutgoingRegularTensor.tensor x d n hn R cap a₀ y₀ S hS hAb anchor paired a ia
  map_add' a b := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q
      (P053OutgoingRegularTensor.sourcePoint x d n hn R cap a₀ y₀ S ia z)
    let C := P053OutgoingRegularTensor.colourField x d n hn S hS hAb anchor paired
      (_root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R cap a₀ y₀ ia z)
    let T := mfderiv 𝓘(ℝ,Model 4) (𝓡 4)
      (P053OutgoingRegularTensor.sourcePoint x d n hn R cap a₀ y₀ S ia) z
    change C (V (a+b) (fun j => T (v j))) =
      C (V a (fun j => T (v j))) + C (V b (fun j => T (v j)))
    exact (congrArg (fun t : NativeOrdered 4 q AdjointModel =>
      C (t (fun j => T (v j)))) (V.map_add a b)).trans (C.map_add _ _)
  map_smul' r a := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q
      (P053OutgoingRegularTensor.sourcePoint x d n hn R cap a₀ y₀ S ia z)
    let C := P053OutgoingRegularTensor.colourField x d n hn S hS hAb anchor paired
      (_root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R cap a₀ y₀ ia z)
    let T := mfderiv 𝓘(ℝ,Model 4) (𝓡 4)
      (P053OutgoingRegularTensor.sourcePoint x d n hn R cap a₀ y₀ S ia) z
    change C (V (r • a) (fun j => T (v j))) = r • C (V a (fun j => T (v j)))
    exact (congrArg (fun t : NativeOrdered 4 q AdjointModel =>
      C (t (fun j => T (v j)))) (V.map_smul r a)).trans (C.map_smul r _)

include hS in
theorem axis_model (ia : OutgoingChartIndex x d n hn × ℝ) (z : Model 4)
    (hz : z ∈ deepDomain x d n hn ia) (haxis : z ∉ regularLocus x d n hn ia) :
    ∃ (R' : CapMetricRootData x d n) (cap' : CapSurface x)
      (a' : CapSmoothFullDomain x d cap') (y' : fixedSheetBoundaryDomain x d n hn R' cap' a')
      (c : Completion.Surface d.disk) (b : normalBase)
      (L : FullLift S.completion (S.atlas.charts c).chart true n b),
      z ∈ (coordinateChange x d n hn R' cap' a' y' S c b L ia).source := by
  let y := ((outgoingCylinderChartE4 x d n hn ia).symm z).1
  let t : Completion.PositiveTime :=
    ⟨((outgoingCylinderChartE4 x d n hn ia).symm z).2, by
      change 0 < ((outgoingCylinderChartE4 x d n hn ia).symm z).2
      exact lt_trans zero_lt_one hz.2⟩
  have hy : y.val.2 ∈ range d.representative := Classical.not_not.mp haxis
  obtain ⟨cap',a',circle,hdom,hF,haxis'⟩ :=
    P053OutgoingAxisCoverage.actual_axis_coordinate_coverage x d n hn S hS
      y hy t hz.2 ia z hz.1 rfl
  exact ⟨capActualBoundaryRoot x d n hn circle,cap',a',⟨y,hdom⟩,
    endSurfacePoint true t circle,(circle,t),actualFullLift S hS true t hz.2 circle,hF⟩

theorem coordinate_deep (R' : CapMetricRootData x d n) (cap' : CapSurface x)
    (a' : CapSmoothFullDomain x d cap') (y' : fixedSheetBoundaryDomain x d n hn R' cap' a')
    (c : Completion.Surface d.disk) (b : normalBase)
    (L : FullLift S.completion (S.atlas.charts c).chart true n b)
    (ia : OutgoingChartIndex x d n hn × ℝ) :
    (coordinateChange x d n hn R' cap' a' y' S c b L ia).source ⊆ deepDomain x d n hn ia := by
  intro z hz
  refine ⟨hz.1,?_⟩
  change 1 < ((outgoingCylinderChartE4 x d n hn ia).symm z).2
  rw [parameter_readback x d n hn R' cap' a' y' S c b L ia z hz]
  exact time_gt_one x d n hn R' cap' a' y' S c b L ia z hz

include S hS in
theorem regular_density (ia : OutgoingChartIndex x d n hn × ℝ) :
    ∀ V : Set (Model 4), IsOpen V → V ⊆ deepDomain x d n hn ia →
      V ⊆ closure (V ∩ regularLocus x d n hn ia) := by
  intro V hV hVU z hz
  by_cases hreg : z ∈ regularLocus x d n hn ia
  · exact subset_closure ⟨hz,hreg⟩
  obtain ⟨R',cap',a',y',c,b,L,hzF⟩ := axis_model x d n hn S hS ia z (hVU hz) hreg
  let F := coordinateChange x d n hn R' cap' a' y' S c b L ia
  have hd := P053OutgoingFixedTensor.regular_density x d n hn R' cap' a' y' S c b L ia
    (V ∩ F.source) (hV.inter F.open_source) inter_subset_right ⟨hz,hzF⟩
  apply (closure_mono (show (V ∩ F.source) ∩ F ⁻¹' originalNativeOffAxisSet S (.inl c) ⊆
    V ∩ regularLocus x d n hn ia from ?_)) hd
  rintro y ⟨⟨hy,hyF⟩,hoff⟩
  exact ⟨hy,(P053OutgoingAxisCoverage.coordinate_regular_iff
    x d n hn R' cap' a' y' S c b L ia y hyF).mp hoff⟩

private theorem outgoing_parameter_congr {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (p p' : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (hp : p = p')
    (ht : 1 < p.2.val) (ht' : 1 < p'.2.val)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : Model 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val))
    (hb' : (outgoingCylinderChartE4 x d n hn ia).symm z = (p'.1.val,p'.2.val)) :
    P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a p ht ia z hz hb =
      P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a p' ht' ia z hz hb' := by
  cases hp
  rfl

include pos in
theorem local_model {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : Model 4)
    (hz : z ∈ deepDomain x d n hn ia) :
    Nonempty (_root_.P053.DenseSmoothExtension.LocalModel
      (deepDomain x d n hn ia) (regularLocus x d n hn ia)
      (regularLinear x d n hn R cap a₀ y₀ S hS hAb anchor paired q ia a) z) := by
  by_cases hreg : z ∈ regularLocus x d n hn ia
  · refine ⟨{
      domain := P053OutgoingRegularTensor.domain x d n hn R cap a₀ y₀ ia
      isOpen := P053OutgoingRegularTensor.domain_open x d n hn R cap a₀ y₀ ia
      centre := ?_
      subset := ?_
      value := P053OutgoingRegularTensor.tensor x d n hn R cap a₀ y₀ S hS hAb anchor paired a ia
      smooth := P053OutgoingRegularTensor.tensor_smooth x d n hn R cap a₀ y₀ S hS hAb anchor paired pos a ia
      readback := fun y hy => rfl }⟩
    · rw [regularDomain_eq]; exact ⟨hz,hreg⟩
    · rw [regularDomain_eq]; exact inter_subset_left
  obtain ⟨R',cap',a',y',c,b,L,hzF⟩ := axis_model x d n hn S hS ia z hz hreg
  let F := coordinateChange x d n hn R' cap' a' y' S c b L ia
  refine ⟨{
    domain := F.source
    isOpen := F.open_source
    centre := hzF
    subset := coordinate_deep x d n hn S R' cap' a' y' c b L ia
    value := P053OutgoingFixedTensor.extendedField x d n hn R' cap' a' y' S hS c b L ia hAb anchor paired pos a
    smooth := P053OutgoingFixedTensor.extendedField_smooth x d n hn R' cap' a' y' S hS c b L ia hAb anchor paired pos a
    readback := ?_ }⟩
  intro y hy
  have hoff := (P053OutgoingAxisCoverage.coordinate_regular_iff
    x d n hn R' cap' a' y' S c b L ia y hy.1).mpr hy.2
  have hdeep := coordinate_deep x d n hn S R' cap' a' y' c b L ia hy.1
  have hyR : y ∈ P053OutgoingRegularTensor.domain x d n hn R cap a₀ y₀ ia := by
    rw [regularDomain_eq]; exact ⟨hdeep,hy.2⟩
  have hyR' : y ∈ P053OutgoingRegularTensor.domain x d n hn R' cap' a' y' ia := by
    rw [regularDomain_eq]; exact ⟨hdeep,hy.2⟩
  have hp : _root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R' cap' a' y' ia y =
      _root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R cap a₀ y₀ ia y := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst
        ((P053OutgoingRegularTensor.parameter_readback x d n hn R' cap' a' y' ia y hyR').symm.trans
          (P053OutgoingRegularTensor.parameter_readback x d n hn R cap a₀ y₀ ia y hyR))
    · apply Subtype.ext
      exact congrArg Prod.snd
        ((P053OutgoingRegularTensor.parameter_readback x d n hn R' cap' a' y' ia y hyR').symm.trans
          (P053OutgoingRegularTensor.parameter_readback x d n hn R cap a₀ y₀ ia y hyR))
  have he := P053OutgoingFixedTensor.extendedField_readback
    x d n hn R' cap' a' y' S hS c b L ia hAb anchor paired pos a y hy.1 hoff
  have hj := outgoing_parameter_congr x d n hn S hS hAb anchor paired a
    (_root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R' cap' a' y' ia y)
    (_root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R cap a₀ y₀ ia y) hp
    (_root_.P053.OutgoingOriginalMetricChange.regular_time x d n hn R' cap' a' y' S c b L ia y hy.1 hoff)
    (P053OutgoingRegularTensor.parameter_time x d n hn R cap a₀ y₀ ia y hyR)
    ia y hyR.1
    (_root_.P053.OutgoingOriginalMetricChange.regular_readback x d n hn R' cap' a' y' S c b L ia y hy.1 hoff)
    (P053OutgoingRegularTensor.parameter_readback x d n hn R cap a₀ y₀ ia y hyR)
  exact he.trans (hj.trans (P053OutgoingRegularTensor.tensor_readback
    x d n hn R cap a₀ y₀ S hS hAb anchor paired a ia y hyR).symm)

def linear (q : ℕ) (ia : OutgoingChartIndex x d n hn × ℝ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.DenseSmoothExtension.linearExtension
    (deepDomain x d n hn ia) (regularLocus x d n hn ia)
    (regular_density x d n hn S hS ia) (deepDomain_open x d n hn ia)
    (regularLinear x d n hn R cap a₀ y₀ S hS hAb anchor paired q ia)
    (fun a => local_model x d n hn R cap a₀ y₀ S hS hAb anchor paired pos a ia)

theorem linear_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) :
    ContDiffOn ℝ ∞ (linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a)
      (deepDomain x d n hn ia) :=
  _root_.P053.DenseSmoothExtension.extension_smooth _ _
    (regular_density x d n hn S hS ia) _ _

theorem linear_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : Model 4)
    (hz : z ∈ P053OutgoingRegularTensor.domain x d n hn R cap a₀ y₀ ia) :
    linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a z =
      P053OutgoingRegularTensor.tensor x d n hn R cap a₀ y₀ S hS hAb anchor paired a ia z := by
  have h : z ∈ deepDomain x d n hn ia ∩ regularLocus x d n hn ia := by
    rwa [← regularDomain_eq]
  exact _root_.P053.DenseSmoothExtension.extension_readback _ _ _ _ h

theorem linear_zero_out {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : Model 4)
    (hz : z ∉ deepDomain x d n hn ia) :
    linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos q ia a z = 0 :=
  _root_.P053.DenseSmoothExtension.extension_zero_out _ _ _ _ z hz

#print axioms axis_model
#print axioms regular_density
#print axioms local_model
#print axioms linear
#print axioms linear_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingProductTensor
