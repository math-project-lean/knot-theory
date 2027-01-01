import KnotHolonomy.ContractRevision20261109.SourceCapSmoothChartReadback

/-!
The ACTUAL transition between two full native chart domains is smooth in
both directions. The target is the same full cover, and the proved
locally constant deck rotation is read back from its actual inverse.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapNativeChartSmoothTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartEmbedding
open SourceCapFilledProjectionNeighborhood SourceCapLocalChartOverlap
open SourceCapFullDiskTransition SourceCapFullDiskSmoothTransition
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapSmoothChartReadback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNativeChartTransition (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    OpenPartialHomeomorph (CapFullChartDomain x d p) (CapFullChartDomain x d q) :=
  (capFilledTubeChart x d n hn p).trans (capFilledTubeChart x d n hn q).symm

theorem capNativeChartTransition_source (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapFullChartDomain x d p) :
    a∈(capNativeChartTransition x d n hn p q).source ↔
      capFullChartMap x d n p a∈range (capFullChartMap x d n q) := by
  simp only [capNativeChartTransition,OpenPartialHomeomorph.trans_source,
    capFilledTubeChart_source,OpenPartialHomeomorph.symm_source,capFilledTubeChart_target,
    mem_inter_iff,mem_univ,true_and,mem_preimage]
  rfl

theorem capNativeChartTransition_chart (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapFullChartDomain x d p) (ha : a∈(capNativeChartTransition x d n hn p q).source) :
    capFullChartMap x d n q (capNativeChartTransition x d n hn p q a)=
      capFullChartMap x d n p a :=
  (capFilledTubeChart x d n hn q).right_inv (by
    rw [capFilledTubeChart_target]
    exact (capNativeChartTransition_source x d n hn p q a).mp ha)

theorem capNativeChartTransition_base (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapFullChartDomain x d p) (ha : a∈(capNativeChartTransition x d n hn p q).source) :
    (capNativeChartTransition x d n hn p q a).1.val=a.1.val :=
  capFullChartMap_eq_base x d n q p _ _ (capNativeChartTransition_chart x d n hn p q a ha)

theorem capNativeChartTransition_overlap (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapFullChartDomain x d p) (ha : a∈(capNativeChartTransition x d n hn p q).source) :
    a.1.val∈capLocalChartOverlap x d p q := by
  refine ⟨a.1.property,?_⟩
  rw [←capNativeChartTransition_base x d n hn p q a ha]
  exact (capNativeChartTransition x d n hn p q a).1.property

theorem capNativeChartTransition_raw (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapFullChartDomain x d p) (ha : a∈(capNativeChartTransition x d n hn p q).source) :
    ((capNativeChartTransition x d n hn p q a).1.val,
      (capNativeChartTransition x d n hn p q a).2.val)=
      capFullDiskSmoothTransition x d n hn p q (a.1.val,a.2.val) := by
  let u : capLocalChartOverlap x d p q :=
    ⟨a.1.val,capNativeChartTransition_overlap x d n hn p q a ha⟩
  have hl : capFullOverlapLeft x d p q (u,a.2)=a := Prod.ext (Subtype.ext rfl) rfl
  have ht : capNativeChartTransition x d n hn p q a=
      capFullTransitionToRight x d n hn p q (u,a.2) := by
    apply capFullChartMap_injective x d n hn q
    rw [capNativeChartTransition_chart x d n hn p q a ha,
      capFullTransitionToRight_chart x d n hn p q (u,a.2),hl]
  rw [ht]
  exact (capFullDiskSmoothTransition_actual x d n hn p q u a.2).symm

theorem capNativeChartTransition_smoothOn (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    ContMDiffOn NativeCapProductModel NativeCapProductModel ∞
      (capNativeChartTransition x d n hn p q) (capNativeChartTransition x d n hn p q).source := by
  have hi : ContMDiff NativeCapProductModel NativeCapProductModel ∞
      (fun a : CapFullChartDomain x d p => (a.1.val,a.2.val)) :=
    ((contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst).prodMk
      ((contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd)
  have hs : ContMDiffOn NativeCapProductModel NativeCapProductModel ∞
      (fun a : CapFullChartDomain x d p =>
        ((capNativeChartTransition x d n hn p q a).1.val,
          (capNativeChartTransition x d n hn p q a).2.val))
      (capNativeChartTransition x d n hn p q).source := by
    apply ((capFullDiskSmoothTransition x d n hn p q).contMDiffOn_toFun.comp
      hi.contMDiffOn (fun a ha =>
        ⟨capNativeChartTransition_overlap x d n hn p q a ha,mem_univ _⟩)).congr
    exact capNativeChartTransition_raw x d n hn p q
  intro a ha
  apply ContMDiffWithinAt.prodMk
  · apply (ContMDiffWithinAt.subtypeVal_comp_iff (capSmoothSurfaceOpen x d q) _ _ _).mp
    exact (hs a ha).fst
  · apply (ContMDiffWithinAt.subtypeVal_comp_iff (capSmoothNormalDisk x d) _ _ _).mp
    exact (hs a ha).snd

def capNativeChartPartialDiffeomorph (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    PartialDiffeomorph NativeCapProductModel NativeCapProductModel
      (CapFullChartDomain x d p) (CapFullChartDomain x d q) ∞ where
  toPartialEquiv := (capNativeChartTransition x d n hn p q).toPartialEquiv
  open_source := (capNativeChartTransition x d n hn p q).open_source
  open_target := (capNativeChartTransition x d n hn p q).open_target
  contMDiffOn_toFun := capNativeChartTransition_smoothOn x d n hn p q
  contMDiffOn_invFun := by
    exact capNativeChartTransition_smoothOn x d n hn q p

#print axioms capNativeChartTransition_raw
#print axioms capNativeChartPartialDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapNativeChartSmoothTransition
