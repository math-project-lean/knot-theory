import P015OutgoingNativeLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (R : CapMetricRootData x d n)

/-- Change the literal intrinsic collar base and time while fixing the same
normal root coordinate of the original boundary root. -/
def outgoingRootMove (z : CollarNormalSource x d × CapCollarSource x d) : CollarNormalSource x d :=
  R.root.symm (z.2,(R.root z.1).2)

theorem outgoingRootMove_smoothAt (z : CollarNormalSource x d × CapCollarSource x d)
    (hs : z.1 ∈ R.root.source) (ht : (z.2,(R.root z.1).2) ∈ R.root.target) :
    ContMDiffAt (CollarNormalModel.prod CapCollarModel) CollarNormalModel ∞
      (outgoingRootMove x d n R) z := by
  have hr : ContMDiffAt (CollarNormalModel.prod CapCollarModel) CollarNormalModel ∞
      (fun a : CollarNormalSource x d × CapCollarSource x d => R.root a.1) z :=
    (R.root.contMDiffOn_toFun.contMDiffAt (R.root.open_source.mem_nhds hs)).comp z contMDiffAt_fst
  exact (R.root.contMDiffOn_invFun.contMDiffAt (R.root.open_target.mem_nhds ht)).comp z
    (contMDiffAt_snd.prodMk hr.snd)

theorem outgoingRootMove_base (z : CollarNormalSource x d × CapCollarSource x d)
    (ht : (z.2,(R.root z.1).2) ∈ R.root.target)
    (hb : (outgoingRootMove x d n R z).1 ∈ R.baseSet) :
    (outgoingRootMove x d n R z).1 = z.2 := by
  have he := R.root.right_inv ht
  have hb' := R.base_eq _ hb (outgoingRootMove x d n R z).2
  exact hb'.symm.trans (congrArg Prod.fst he)

theorem outgoingRootMove_normal (z : CollarNormalSource x d × CapCollarSource x d)
    (ht : (z.2,(R.root z.1).2) ∈ R.root.target) :
    (R.root (outgoingRootMove x d n R z)).2 = (R.root z.1).2 := by
  have he := congrArg (fun q : CollarNormalSource x d => q.2) (R.root.right_inv ht)
  exact he

theorem outgoingRootMove_same (w : CollarNormalSource x d) (hw : w.1 ∈ R.baseSet) :
    outgoingRootMove x d n R (w,w.1) = w := by
  have hs : w ∈ R.root.source := R.source_on ⟨hw,mem_univ _⟩
  have he : (w.1,(R.root w).2) = R.root w := Prod.ext (R.base_eq w.1 hw w.2).symm rfl
  unfold outgoingRootMove
  rw [he]
  exact R.root.left_inv hs

theorem outgoingRootMove_norm (z : CollarNormalSource x d × CapCollarSource x d)
    (hw : z.1.1 ∈ R.baseSet) (ht : (z.2,(R.root z.1).2) ∈ R.root.target)
    (hb : (outgoingRootMove x d n R z).1 ∈ R.baseSet) :
    ‖(outgoingRootMove x d n R z).2‖ = ‖z.1.2‖ := by
  rw [← R.norm_eq _ hb, outgoingRootMove_normal x d n R z ht]
  exact R.norm_eq z.1.1 hw z.1.2

def outgoingRootMoveCoordinates (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (z : CollarNormalSource x d × CapCollarSource x d) : CapSmoothFullDomain x d p := by
  classical
  let w := outgoingRootMove x d n R z
  exact if h : capCollarParameter x d w.1 ∈ capSmoothSurfaceOpen x d p ∧
      w.2 ∈ capSmoothNormalDisk x d then
    (⟨capCollarParameter x d w.1,h.1⟩,⟨w.2,h.2⟩)
  else a₀

theorem outgoingRootMoveCoordinates_value (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (z : CollarNormalSource x d × CapCollarSource x d)
    (hb : capCollarParameter x d (outgoingRootMove x d n R z).1 ∈ capSmoothSurfaceOpen x d p)
    (hnorm : (outgoingRootMove x d n R z).2 ∈ capSmoothNormalDisk x d) :
    ((outgoingRootMoveCoordinates x d n R p a₀ z).1.val,
      (outgoingRootMoveCoordinates x d n R p a₀ z).2.val) =
      (capCollarParameter x d (outgoingRootMove x d n R z).1, (outgoingRootMove x d n R z).2) := by
  classical
  simp only [outgoingRootMoveCoordinates, hb, hnorm, and_self, dite_true]

theorem outgoingRootMoveCoordinates_smoothAt (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (z : CollarNormalSource x d × CapCollarSource x d)
    (hs : z.1 ∈ R.root.source) (ht : (z.2,(R.root z.1).2) ∈ R.root.target)
    (hb : capCollarParameter x d (outgoingRootMove x d n R z).1 ∈ capSmoothSurfaceOpen x d p)
    (hnorm : (outgoingRootMove x d n R z).2 ∈ capSmoothNormalDisk x d) :
    ContMDiffAt (CollarNormalModel.prod CapCollarModel)
      SourceCapHalfspaceModel.NativeCapProductModel ∞ (outgoingRootMoveCoordinates x d n R p a₀) z := by
  have hm := outgoingRootMove_smoothAt x d n R z hs ht
  have hbase := (capCollarParameter_smooth x d).contMDiffAt.comp z hm.fst
  have hnormal := hm.snd
  have he1 : ∀ᶠ y in 𝓝 z,
      capCollarParameter x d (outgoingRootMove x d n R y).1 ∈ capSmoothSurfaceOpen x d p :=
    hbase.continuousAt.preimage_mem_nhds ((capSmoothSurfaceOpen x d p).isOpen.mem_nhds hb)
  have he2 : ∀ᶠ y in 𝓝 z, (outgoingRootMove x d n R y).2 ∈ capSmoothNormalDisk x d :=
    hnormal.continuousAt.preimage_mem_nhds ((capSmoothNormalDisk x d).isOpen.mem_nhds hnorm)
  have hev : ∀ᶠ y in 𝓝 z,
      capCollarParameter x d (outgoingRootMove x d n R y).1 ∈ capSmoothSurfaceOpen x d p ∧
        (outgoingRootMove x d n R y).2 ∈ capSmoothNormalDisk x d :=
    he1.and he2
  have hbf : ContMDiffAt (CollarNormalModel.prod CapCollarModel)
      KnotHolonomy.Geometry.SurfaceLocalGeometry.boundaryModel ∞
      (fun y => (outgoingRootMoveCoordinates x d n R p a₀ y).1.val) z :=
    hbase.congr_of_eventuallyEq (hev.mono (fun y hy =>
      congrArg Prod.fst (outgoingRootMoveCoordinates_value x d n R p a₀ y hy.1 hy.2)))
  have hnf : ContMDiffAt (CollarNormalModel.prod CapCollarModel)
      (modelWithCornersSelf ℝ E2) ∞ (fun y => (outgoingRootMoveCoordinates x d n R p a₀ y).2.val) z :=
    hnormal.congr_of_eventuallyEq (hev.mono (fun y hy =>
      congrArg Prod.snd (outgoingRootMoveCoordinates_value x d n R p a₀ y hy.1 hy.2)))
  exact ((ContMDiffAt.subtypeVal_comp_iff (capSmoothSurfaceOpen x d p) _ z).mp hbf).prodMk
    ((ContMDiffAt.subtypeVal_comp_iff (capSmoothNormalDisk x d) _ z).mp hnf)

def outgoingRootMoveCap (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (z : CollarNormalSource x d × CapCollarSource x d) : CapFilledCarrier x d n :=
  capFullChartMap x d n p (outgoingRootMoveCoordinates x d n R p a₀ z)

theorem outgoingRootMoveCap_smoothAt (hn : 0 < n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (z : CollarNormalSource x d × CapCollarSource x d)
    (hs : z.1 ∈ R.root.source) (ht : (z.2,(R.root z.1).2) ∈ R.root.target)
    (hb : capCollarParameter x d (outgoingRootMove x d n R z).1 ∈ capSmoothSurfaceOpen x d p)
    (hnorm : (outgoingRootMove x d n R z).2 ∈ capSmoothNormalDisk x d) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiffAt (CollarNormalModel.prod CapCollarModel) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingRootMoveCap x d n R p a₀) z := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact (capFullChartMap_smooth x d n hn p).contMDiffAt.comp z
    (outgoingRootMoveCoordinates_smoothAt x d n R p a₀ z hs ht hb hnorm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
