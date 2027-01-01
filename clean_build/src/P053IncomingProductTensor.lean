import P053IncomingProductAxisCoverage

/-! The actual ordered physical tensor on the whole deep incoming
product chart. Regular points use the original physical derivative in
every slot. Every axis point has a proved original full-lift chart.
The fixed-sheet extensions agree on the actual dense regular locus,
so their unique gluing is smooth and linear in the original core. -/
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingProductTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open _root_.P053.IncomingNativeCoordinateChange

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
variable [NeZero n]

def regularLinear (q : ℕ) (ia : IncomingChartIndex × ℝ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) where
  toFun a := P053IncomingRegularTensor.tensor x d n hn S hS hAb anchor paired hR a ia
  map_add' a b := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q
      (P053IncomingRegularTensor.sourcePoint x d n S ia z)
    let C := P053IncomingRegularTensor.colourField x d n hn S hS hAb anchor paired hR
      (_root_.P053.IncomingOriginalMetricChange.regularParameter ia z)
    let T := mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (P053IncomingRegularTensor.sourcePoint x d n S ia) z
    change C (V (a+b) (fun j => T (v j))) =
      C (V a (fun j => T (v j))) + C (V b (fun j => T (v j)))
    exact (congrArg (fun t : NativeOrdered 4 q AdjointModel =>
      C (t (fun j => T (v j)))) (V.map_add a b)).trans (C.map_add _ _)
  map_smul' r a := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q
      (P053IncomingRegularTensor.sourcePoint x d n S ia z)
    let C := P053IncomingRegularTensor.colourField x d n hn S hS hAb anchor paired hR
      (_root_.P053.IncomingOriginalMetricChange.regularParameter ia z)
    let T := mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (P053IncomingRegularTensor.sourcePoint x d n S ia) z
    have hread (b : _root_.P053.OriginalPhysicalTensor.Core S q) :
        P053IncomingRegularTensor.tensor x d n hn S hS hAb anchor paired hR b ia z v =
          C (V b (fun j => T (v j))) := rfl
    simp only [Pi.smul_apply,RingHom.id_apply]
    rw [ContinuousMultilinearMap.smul_apply,hread _,hread a]
    exact (congrArg (fun t : NativeOrdered 4 q AdjointModel =>
      C (t (fun j => T (v j)))) (V.map_smul r a)).trans (C.map_smul r _)

include x d n hn S hS in
theorem regular_density (ia : IncomingChartIndex × ℝ) :
    ∀ V : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4), IsOpen V → V ⊆ P053IncomingRegularTensor.deepDomain ia →
      V ⊆ closure (V ∩ P053IncomingRegularTensor.regularLocus ia) := by
  intro V hV hVU z hz
  by_cases hreg : z ∈ P053IncomingRegularTensor.regularLocus ia
  · exact subset_closure ⟨hz,hreg⟩
  obtain ⟨c,b,L,circle,hzF,haxis⟩ :=
    P053IncomingProductAxis.axis_coverage x d n hn S hS ia z (hVU hz) hreg
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  have hd := P053IncomingFixedTensor.regular_density x d n hn S c b L circle ia
    (V ∩ F.source) (hV.inter F.open_source) inter_subset_right ⟨hz,hzF⟩
  apply (closure_mono (show (V ∩ F.source) ∩ F ⁻¹' originalNativeOffAxisSet S (.inl c) ⊆
    V ∩ P053IncomingRegularTensor.regularLocus ia from ?_)) hd
  rintro y ⟨⟨hy,hyF⟩,hoff⟩
  exact ⟨hy,(P053IncomingRegularTensor.coordinate_regular_iff
    x d n hn S c b L circle ia y hyF).mp hoff⟩

theorem local_model {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ P053IncomingRegularTensor.deepDomain ia) :
    Nonempty (_root_.P053.DenseSmoothExtension.LocalModel
      (P053IncomingRegularTensor.deepDomain ia) (P053IncomingRegularTensor.regularLocus ia)
      (regularLinear x d n hn S hS hAb anchor paired hR q ia a) z) := by
  by_cases hreg : z ∈ P053IncomingRegularTensor.regularLocus ia
  · refine ⟨{
      domain := P053IncomingRegularTensor.domain ia
      isOpen := P053IncomingRegularTensor.domain_open ia
      centre := ?_
      subset := ?_
      value := P053IncomingRegularTensor.tensor x d n hn S hS hAb anchor paired hR a ia
      smooth := P053IncomingRegularTensor.tensor_smooth x d n hn S hS hAb anchor paired hR a ia
      readback := fun y hy => rfl }⟩
    · rw [P053IncomingRegularTensor.domain_eq]
      exact ⟨hz,hreg⟩
    · rw [P053IncomingRegularTensor.domain_eq]
      exact inter_subset_left
  obtain ⟨c,b,L,circle,hzF,haxis⟩ :=
    P053IncomingProductAxis.axis_coverage x d n hn S hS ia z hz hreg
  let F := coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia
  refine ⟨{
    domain := F.source
    isOpen := F.open_source
    centre := hzF
    subset := fun y hy => P053IncomingRegularTensor.coordinate_deep_domain
      x d n hn S c b L circle ia y hy
    value := P053IncomingFixedTensor.extendedField x d n hn S hS c b L circle ia hAb anchor paired hR a
    smooth := P053IncomingFixedTensor.extendedField_smooth x d n hn S hS c b L circle ia hAb anchor paired hR a
    readback := ?_ }⟩
  intro y hy
  have hoff := (P053IncomingRegularTensor.coordinate_regular_iff
    x d n hn S c b L circle ia y hy.1).mpr hy.2
  have hyR := P053IncomingRegularTensor.coordinate_regular_domain
    x d n hn S c b L circle ia y hy.1 hoff
  exact (P053IncomingFixedTensor.extendedField_readback
    x d n hn S hS c b L circle ia hAb anchor paired hR a y hy.1 hoff).trans
      (P053IncomingRegularTensor.tensor_readback
        x d n hn S hS hAb anchor paired hR a ia y hyR).symm

def linear (q : ℕ) (ia : IncomingChartIndex × ℝ) :
    _root_.P053.OriginalPhysicalTensor.Core S q →ₗ[ℝ]
      KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.DenseSmoothExtension.linearExtension
    (P053IncomingRegularTensor.deepDomain ia) (P053IncomingRegularTensor.regularLocus ia)
    (regular_density x d n hn S hS ia) (P053IncomingRegularTensor.deepDomain_open ia)
    (regularLinear x d n hn S hS hAb anchor paired hR q ia)
    (fun a => local_model x d n hn S hS hAb anchor paired hR a ia)

theorem linear_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) :
    ContDiffOn ℝ ∞ (linear x d n hn S hS hAb anchor paired hR q ia a)
      (P053IncomingRegularTensor.deepDomain ia) :=
  _root_.P053.DenseSmoothExtension.extension_smooth _ _
    (regular_density x d n hn S hS ia) _ _

theorem linear_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ P053IncomingRegularTensor.domain ia) :
    linear x d n hn S hS hAb anchor paired hR q ia a z =
      P053IncomingRegularTensor.tensor x d n hn S hS hAb anchor paired hR a ia z := by
  have h : z ∈ P053IncomingRegularTensor.deepDomain ia ∩ P053IncomingRegularTensor.regularLocus ia := by
    rwa [← P053IncomingRegularTensor.domain_eq]
  exact _root_.P053.DenseSmoothExtension.extension_readback _ _ _ _ h

theorem linear_zero_out {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∉ P053IncomingRegularTensor.deepDomain ia) :
    linear x d n hn S hS hAb anchor paired hR q ia a z = 0 :=
  _root_.P053.DenseSmoothExtension.extension_zero_out _ _ _ _ z hz

#print axioms regularLinear
#print axioms regular_density
#print axioms local_model
#print axioms linear
#print axioms linear_smooth
#print axioms linear_readback
#print axioms linear_zero_out
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingProductTensor
