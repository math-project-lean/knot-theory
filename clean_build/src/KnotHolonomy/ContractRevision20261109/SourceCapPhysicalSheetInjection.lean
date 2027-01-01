import KnotHolonomy.ContractRevision20261109.SourceCapCommonCollarExtension

/-! Actual injectivity on cap covering sheets of the SAME physical map.
The original end diffeomorphism supplies separation; no substitute
physical map or extra injectivity assumption is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapPhysicalSheetInjection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceActualCollarIdentification SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceCapCommonCollarExtension SourceCapPuncturedSpherePhysical

theorem nativeProductEndPoint_injective {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) :
    Injective (nativeProductEndPoint G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p q hpq
  have hval := congrArg (fun z : ASDGeometry.Complement G => z.val) hpq
  have hv : (actualEndDiffeomorph G side (p.1.val,p.2)).val =
      (actualEndDiffeomorph G side (q.1.val,q.2)).val := hval
  have he := (actualEndDiffeomorph G side).injective (Subtype.ext hv)
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun v : UnitS3 × Completion.PositiveTime => v.1) he)
  · exact congrArg (fun v : UnitS3 × Completion.PositiveTime => v.2) he

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

theorem capPuncturedSpherePhysical_fiber
    (y z : capPuncturedSphereOpen x d n)
    (h : capPuncturedSpherePhysical x d n S y = capPuncturedSpherePhysical x d n S z) :
    capBranchedProjection x d n y.val = capBranchedProjection x d n z.val := by
  have hp := nativeProductEndPoint_injective S.completion true h
  have hs : (capPuncturedSphereCoordinates x d n y).1 =
      (capPuncturedSphereCoordinates x d n z).1 := congrArg (fun p => p.1.val) hp
  have ht : (capPuncturedSphereCoordinates x d n y).2 =
      (capPuncturedSphereCoordinates x d n z).2 := by
    have ht := congrArg (fun p => p.2.val) hp
    change 2+(capPuncturedSphereCoordinates x d n y).2 =
      2+(capPuncturedSphereCoordinates x d n z).2 at ht
    exact add_left_cancel ht
  apply Subtype.ext
  rw [←capPuncturedSphereCoordinates_projection x d n y,
    ←capPuncturedSphereCoordinates_projection x d n z,Prod.ext hs ht]

theorem capExtendedSpherePhysical_fiber (k : Circle)
    (z w : CapFilledCarrier x d n)
    (hz : z∈capPuncturedSphereOpen x d n) (hw : w∈capPuncturedSphereOpen x d n)
    (h : capExtendedSpherePhysical x d n hn S k z = capExtendedSpherePhysical x d n hn S k w) :
    capBranchedProjection x d n z = capBranchedProjection x d n w := by
  rw [capExtendedSpherePhysical_value x d n hn S k ⟨z,hz⟩,
    capExtendedSpherePhysical_value x d n hn S k ⟨w,hw⟩] at h
  exact capPuncturedSpherePhysical_fiber x d n S ⟨z,hz⟩ ⟨w,hw⟩ h

theorem capExtendedSpherePhysical_injOn_sheet (k : Circle)
    (e : CapCyclicComplementCover x d n) :
    InjOn (capExtendedSpherePhysical x d n hn S k)
      ((capPuncturedSphereOpen x d n : Set _) ∩ (capFilledCoverChart x d n e).source) := by
  letI := capFilledChartedSpace x d n hn
  intro z hz w hw h
  have hp := capExtendedSpherePhysical_fiber x d n hn S k z w hz.1 hw.1 h
  apply (capProjectionLocalDiffeomorph x d n hn e).toPartialEquiv.injOn
  · rw [capProjectionLocalDiffeomorph_source]
    exact hz.2
  · rw [capProjectionLocalDiffeomorph_source]
    exact hw.2
  · rw [capProjectionLocalDiffeomorph_value x d n hn e z hz.2,
      capProjectionLocalDiffeomorph_value x d n hn e w hw.2]
    exact hp

#print axioms capExtendedSpherePhysical_injOn_sheet
end KnotHolonomy.ContractRevision20261109.SourceCapPhysicalSheetInjection
