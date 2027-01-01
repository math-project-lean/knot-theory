import P053RefinedPhysicalCore

/-! The sign refinement retains the original global finite representation,
including every base derivative and alternating slot. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
open Geometry Geometry.GG41Original Geometry.GG41Product P037OriginalFlat P037NativeAtlas
open P037OrientedCharts P037OrientedMetric P037OrientedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ} [NeZero m]
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (cal : CalibrationData I C) (base : ZMod n → Diffeomorph I I M M ∞)
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "V" => InitialFibre x d S hS hAb anchor

theorem global_change_raw (k : ZMod n) (a b : ι × Bool) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I plusC base k a b).source) :
    (signEquiv (m:=m) a.2).symm z ∈ (globalDeckChange I C base k a.1 b.1).source := by
  refine ⟨⟨refined_target_raw I C cal.sign cal.locally_constant a z hz.1.1,hz.1.2⟩,?_⟩
  have h := hz.2
  change base k ((plusC a).symm z) ∈ (plusC b).source at h
  rw [P037OrientedGeometry.charts,refinedChart_source] at h
  exact signSource_subset I C cal.sign b.1 b.2 h

theorem global_change_value (k : ZMod n) (a b : ι × Bool) (z : NativeE m) :
    globalDeckChange I plusC base k a b z =
      signEquiv (m:=m) b.2
        (globalDeckChange I C base k a.1 b.1 ((signEquiv (m:=m) a.2).symm z)) := rfl

theorem global_change_tangent (k : ZMod n) (a b : ι × Bool) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I plusC base k a b).source) (v : NativeE m) :
    (signEquiv (m:=m) b.2).symm (fderiv ℝ (globalDeckChange I plusC base k a b) z v) =
      fderiv ℝ (globalDeckChange I C base k a.1 b.1) ((signEquiv (m:=m) a.2).symm z)
        ((signEquiv (m:=m) a.2).symm v) := by
  let G := globalDeckChange I C base k a.1 b.1
  have hzraw := global_change_raw I C cal base k a b z hz
  have hd : DifferentiableAt ℝ G ((signEquiv (m:=m) a.2).symm z) :=
    (G.contMDiffOn_toFun.contDiffOn.contDiffAt (G.open_source.mem_nhds hzraw)).differentiableAt (by simp)
  have hc := (signEquiv (m:=m) b.2).hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z (signEquiv (m:=m) a.2).symm.hasFDerivAt)
  have he : fderiv ℝ (globalDeckChange I plusC base k a b) z =
      (signEquiv (m:=m) b.2).toContinuousLinearMap.comp
        ((fderiv ℝ G ((signEquiv (m:=m) a.2).symm z)).comp
          (signEquiv (m:=m) a.2).symm.toContinuousLinearMap) := hc.fderiv
  rw [he]
  exact (signEquiv (m:=m) b.2).symm_apply_apply _

theorem refineCore_globalSigned (q : ℕ)
    (s : AtlasCore x d S hS hAb anchor I C cover q)
    (hs : GlobalSignedCompatible x d S hS hAb anchor D26 I C cover base q s) :
    GlobalSignedCompatible x d S hS hAb anchor D26 I plusC plusCover base q
      (refineCore x d S hS hAb anchor I C cover cal q s) := by
  intro k a b z hz
  apply ContinuousAlternatingMap.ext
  intro v
  change (refineCore x d S hS hAb anchor I C cover cal q s).val b
      (globalDeckChange I plusC base k a b z)
      (fun j => fderiv ℝ (globalDeckChange I plusC base k a b) z (v j)) =
    signedTransport x d S hS hAb anchor D26 k
      ((refineCore x d S hS hAb anchor I C cover cal q s).val a z v)
  rw [refineCore_readback x d S hS hAb anchor I C cover cal q s a z hz.1.1,
    refineCore_readback x d S hS hAb anchor I C cover cal q s b
      (globalDeckChange I plusC base k a b z) ((plusC b).map_source hz.2)]
  erw [global_change_value,ContinuousLinearEquiv.symm_apply_apply]
  have hv : (fun j => (signEquiv (m:=m) b.2).symm
        (fderiv ℝ (globalDeckChange I plusC base k a b) z (v j))) =
      (fun j => fderiv ℝ (globalDeckChange I C base k a.1 b.1) ((signEquiv (m:=m) a.2).symm z)
        ((signEquiv (m:=m) a.2).symm (v j))) := by
    funext j
    exact global_change_tangent I C cal base k a b z hz (v j)
  rw [hv]
  exact globalSigned_all_slots x d S hS hAb anchor D26 I C cover base q s hs k a.1 b.1 _
    (global_change_raw I C cal base k a b z hz) _

def refinePhysicalCore (q : ℕ) :
    physicalCore x d S hS hAb anchor D26 I C cover base q →ₗ[ℝ]
      physicalCore x d S hS hAb anchor D26 I plusC plusCover base q where
  toFun s := ⟨refineCore x d S hS hAb anchor I C cover cal q s.val,
    refineCore_globalSigned x d S hS hAb anchor D26 I C cover cal base q s.val s.property⟩
  map_add' s t := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro a z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (refineCore x d S hS hAb anchor I C cover cal q (s.val + t.val)).val a z v =
      (refineCore x d S hS hAb anchor I C cover cal q s.val).val a z v +
      (refineCore x d S hS hAb anchor I C cover cal q t.val).val a z v
    erw [refineCore_readback x d S hS hAb anchor I C cover cal q (s.val+t.val) a z hz,
      refineCore_readback x d S hS hAb anchor I C cover cal q s.val a z hz,
      refineCore_readback x d S hS hAb anchor I C cover cal q t.val a z hz]
    all_goals rfl
  map_smul' c s := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro a z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (refineCore x d S hS hAb anchor I C cover cal q (c • s.val)).val a z v =
      c • (refineCore x d S hS hAb anchor I C cover cal q s.val).val a z v
    erw [refineCore_readback x d S hS hAb anchor I C cover cal q (c • s.val) a z hz,
      refineCore_readback x d S hS hAb anchor I C cover cal q s.val a z hz]
    all_goals rfl

#print axioms refineCore_globalSigned
#print axioms refinePhysicalCore
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
