import P043OriginalOutgoingCylinderTensor
import P043OriginalEndCompactSupport

/-! The actual original compact support gives a finite full-cylinder
strip through the unchanged attached clock. No target support premise
or bounded end-time hypothesis is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderSupport
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037OriginalProduct P043RotationPhysicalCutoff
open P043OriginalOutgoingCylinderTensor P043OriginalEndCompactSupport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R) (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : CompactSpace Y := GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem compact_support :
    ∃K : Set (Y×ℝ), IsCompact K ∧ ∀p∉K,
      tensor x d n S hS hAb anchor R s hn B p=0 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨C,hC,hzero⟩ := NativeCompactCore.core_compactlySupported s
  obtain ⟨M,hM⟩ := original_clock_bound x d C hC
  refine ⟨strip Y 2 M,strip_compact _ _ _,?_⟩
  intro p hp
  by_cases hlo : p.2≤2+B.gamma/3
  · exact tensor_low x d n S hS hAb anchor R s hn B p hlo
  by_cases hact : p∈active x d n
  · have hpoint : (point x d n S ⟨p,hact⟩).val∉C := by
      intro hc
      have hm := hM _ hc
      rw [point_eq_source x d n S] at hm
      change actualAttachedTime d.disk
        (openEndMap (d:=d.disk) true (p.1.val.2,⟨p.2,hact.2⟩))≤M at hm
      rw [actualAttachedTime_openEnd_all] at hm
      apply hp
      refine ⟨mem_univ _,?_,hm⟩
      have hg : 0<B.gamma := B.gamma_pos
      have hh := lt_of_not_ge hlo
      linarith
    have ht := physicalTensor_support S R s C hzero (point x d n S ⟨p,hact⟩) hpoint
    rw [tensor_active x d n S hS hAb anchor R s hn B ⟨p,hact⟩]
    apply ContinuousMultilinearMap.ext
    intro v
    change gOutgoing x d n S hn anchor B p •
      regularTensor x d n S hS hAb anchor R s ⟨p,hact⟩ v=(0 : V0)
    rw [regularTensor_apply x d n S hS hAb anchor R s]
    simp only [ht,ContinuousMultilinearMap.zero_apply,map_zero,smul_zero]
  · simp only [tensor,dif_neg hact]

#print axioms compact_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderSupport
