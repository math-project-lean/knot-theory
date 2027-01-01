import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier

/-! The same filled-cap projection is compared with the original native
boundary tube through the actually generated local unit root.  This is a
full normal-disk equality, including zero, with the original radius-preserving
coverMap. Neither a global root nor winding divisibility is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeBoundaryProjection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapRelativeNormalMap
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeBoundaryGerm SourceActualCapNativeNormalFrame
open SourceActualCapPositiveNormalCoordinates SourceActualCapNativeUnitaryTransition
open SourceActualCapNativeCoverTransition SourceActualCapLocalNativeTube
open SourceActualCapBoundaryTube SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capPositiveNativeFrame_rotation (q : CapCollarSource x d)
    (hq : q.2.val ≤ capNativeCollarWidth x d) (v : NormalE2) :
    capBoundaryNormalTransition x d (capCollarParameter x d q)
      (capPositiveNormalFrame x d (capCollarParameter x d q) (nativeNormalPair v))=
      nativeNormalRotation (capNativeUnitaryScalarFull x d q) v := by
  let r : CapNativeClosedCollar x d := (q.1,⟨q.2.val,q.2.property.1,hq⟩)
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  have h := capPositiveNormalFrame_original_complex x d r (nativeNormalPair v)
  change normalComplexCLM (capBoundaryNormalTransition x d (capCollarParameter x d q)
      (capPositiveNormalFrame x d (capCollarParameter x d q) (nativeNormalPair v)))=
    capNativeUnitaryScalarFull x d q*
      (((nativeNormalPair v).1 : ℂ)+((nativeNormalPair v).2 : ℂ)*Complex.I) at h
  change normalComplexCLM _=normalComplexCLM _
  rw [nativeNormalRotation_complex]
  rw [nativeNormalPair_complex] at h
  exact h

def capPositiveNativeProjection (n : ℕ) (q : CapCollarSource x d) (v : NormalE2) : E4 :=
  capRelativeNormalMap x d (capCollarParameter x d q)
    (capPositiveNormalFrame x d (capCollarParameter x d q) (nativeNormalPair (coverMap n v)))

theorem capPositiveNativeProjection_boundary (n : ℕ) (q : CapCollarSource x d)
    (hq : q.2.val ≤ capNativeCollarWidth x d) (v : NormalE2) :
    capPositiveNativeProjection x d n q v=
      capBoundaryTube x d
        ((q.1,nativeNormalRotation (capNativeUnitaryScalarFull x d q) (coverMap n v)),q.2.val) := by
  let w := capPositiveNormalFrame x d (capCollarParameter x d q) (nativeNormalPair (coverMap n v))
  have h := capRelativeNormalMap_nativeBoundary_readback x d
    (q,capBoundaryNormalTransition x d (capCollarParameter x d q) w) hq
  change capRelativeNormalMap x d (capCollarParameter x d q)
    (capBoundaryNormalInverse x d (capCollarParameter x d q)
      (capBoundaryNormalTransition x d (capCollarParameter x d q) w))=_ at h
  rw [capBoundaryNormalInverse_left x d _ (capCollarParameter_mem_region x d q)] at h
  change capPositiveNativeProjection x d n q v=capBoundaryTube x d
    ((q.1,capBoundaryNormalTransition x d (capCollarParameter x d q)
      (capPositiveNormalFrame x d (capCollarParameter x d q) (nativeNormalPair (coverMap n v)))),q.2.val) at h
  rw [capPositiveNativeFrame_rotation x d q hq] at h
  exact h

/-- Literal projection of the already constructed filled-cap chart. -/
theorem capFilledChart_boundary_projection (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) (q : CapCollarSource x d)
    (hbase : a.1.val=capCollarParameter x d q) :
    (capBranchedProjection x d n (capFullChartMap x d n p a)).val=
      capPositiveNativeProjection x d n q a.2.val := by
  rw [capBranchedProjection_chart,capLocalNativeTube_value]
  change capRelativeNormalMap x d a.1.val
    (capPositiveNormalFrame x d a.1.val (nativeNormalPair (coverMap n a.2.val)))=_
  rw [hbase]
  rfl

/-- The local branch and its smooth inverse are generated at every actual
collar point. Their projection identity holds on the entire normal fiber,
including the axis. The original radial coordinate is unchanged. -/
theorem exists_capNativeBoundaryProjection_local (n : ℕ) (hn : 0<n)
    (q0 : CapCollarSource x d) (hq0 : q0.2.val<capNativeCollarWidth x d) :
    ∃ U : Set (CapCollarSource x d), IsOpen U ∧ q0∈U ∧
      U⊆{q | q.2.val<capNativeCollarWidth x d} ∧
      ∃ e : PartialDiffeomorph (CapCollarModel.prod 𝓘(ℝ,NormalE2))
        (CapCollarModel.prod 𝓘(ℝ,NormalE2))
        (CapCollarSource x d × NormalE2) (CapCollarSource x d × NormalE2) ∞,
      U ×ˢ univ ⊆ e.source ∧ U ×ˢ univ ⊆ e.target ∧
      ∀ q∈U, ∀ v : NormalE2, (e (q,v)).1=q ∧ ‖(e (q,v)).2‖=‖v‖ ∧
        capPositiveNativeProjection x d n q v=
          capBoundaryTube x d ((q.1,coverMap n (e (q,v)).2),q.2.val) := by
  obtain ⟨V,hV,hqV,a,e,hes,het,hemap,hroot⟩ :=
    exists_actualNativeFullCoverTransition x d n hn q0 hq0
  let U := V ∩ {q : CapCollarSource x d | q.2.val<capNativeCollarWidth x d}
  have hU : IsOpen U := hV.inter
    (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))
  refine ⟨U,hU,⟨hqV,hq0⟩,fun _ h => h.2,e,?_,?_,?_⟩
  · rw [hes]
    exact fun _ h => ⟨h.1.1,h.2⟩
  · rw [het]
    exact fun _ h => ⟨h.1.1,h.2⟩
  · intro q hq v
    refine ⟨congrArg Prod.fst (hemap q v),((hroot q hq.1).2.2 v).1,?_⟩
    rw [capPositiveNativeProjection_boundary x d n q hq.2.le,
      ((hroot q hq.1).2.2 v).2]

#print axioms capFilledChart_boundary_projection
#print axioms exists_capNativeBoundaryProjection_local
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeBoundaryProjection
