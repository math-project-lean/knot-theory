import P053RefinedSignedCore
import P053RefinedCoreInverse

/-! The inverse refinement preserves the literal original global signed
core, so refinement is an equality of physical section carriers. -/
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
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source) (cal : CalibrationData I C)
  (base : ZMod n → Diffeomorph I I M M ∞)
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "PlusCore" q:arg => AtlasCore x d S hS hAb anchor I plusC plusCover q

theorem raw_global_refined_mem (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) (a b : Bool)
    (ha : signEquiv (m:=m) a z ∈ (plusC (i,a)).target)
    (hb : signEquiv (m:=m) b (globalDeckChange I C base k i j z) ∈ (plusC (j,b)).target) :
    signEquiv (m:=m) a z ∈ (globalDeckChange I plusC base k (i,a) (j,b)).source := by
  refine ⟨⟨ha,Set.mem_univ _⟩,?_⟩
  have hh := (plusC (j,b)).map_target hb
  change (C j).symm ((signEquiv (m:=m) b).symm
    (signEquiv (m:=m) b (globalDeckChange I C base k i j z))) ∈ (plusC (j,b)).source at hh
  rw [ContinuousLinearEquiv.symm_apply_apply] at hh
  have hp : (C j).symm (globalDeckChange I C base k i j z) = base k ((C i).symm z) :=
    (C j).left_inv hz.2
  rw [hp] at hh
  change base k ((C i).symm ((signEquiv (m:=m) a).symm (signEquiv (m:=m) a z))) ∈
    (plusC (j,b)).source
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh

theorem unrefineCore_globalSigned (q : ℕ) (s : PlusCore q)
    (hs : GlobalSignedCompatible x d S hS hAb anchor D26 I plusC plusCover base q s) :
    GlobalSignedCompatible x d S hS hAb anchor D26 I C cover base q
      (unrefineCore x d S hS hAb anchor I C cover cal q s) := by
  intro k i j z hz
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨a,ha⟩ := raw_sign_cover I C cal i z hz.1.1
  obtain ⟨b,hb⟩ := raw_sign_cover I C cal j (globalDeckChange I C base k i j z)
    ((C j).map_source hz.2)
  change (unrefineCore x d S hS hAb anchor I C cover cal q s).val j
      (globalDeckChange I C base k i j z)
      (fun l => fderiv ℝ (globalDeckChange I C base k i j) z (v l)) =
    signedTransport x d S hS hAb anchor D26 k
      ((unrefineCore x d S hS hAb anchor I C cover cal q s).val i z v)
  rw [unrefineCore_readback x d S hS hAb anchor I C cover cal q s i a z ha,
    unrefineCore_readback x d S hS hAb anchor I C cover cal q s j b
      (globalDeckChange I C base k i j z) hb]
  have hab := raw_global_refined_mem I C cal base k i j z hz a b ha hb
  have h := globalSigned_all_slots x d S hS hAb anchor D26 I plusC plusCover base q s hs
    k (i,a) (j,b) (signEquiv (m:=m) a z) hab (fun l => signEquiv (m:=m) a (v l))
  have hp : globalDeckChange I plusC base k (i,a) (j,b) (signEquiv (m:=m) a z) =
      signEquiv (m:=m) b (globalDeckChange I C base k i j z) := by
    erw [global_change_value,ContinuousLinearEquiv.symm_apply_apply]
  have hv : (fun l => fderiv ℝ (globalDeckChange I plusC base k (i,a) (j,b))
      (signEquiv (m:=m) a z) (signEquiv (m:=m) a (v l))) =
      (fun l => signEquiv (m:=m) b (fderiv ℝ (globalDeckChange I C base k i j) z (v l))) := by
    funext l
    apply (signEquiv (m:=m) b).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      global_change_tangent I C cal base k (i,a) (j,b) (signEquiv (m:=m) a z) hab
        (signEquiv (m:=m) a (v l))
  erw [hp,hv] at h
  exact h

def unrefinePhysicalCore (q : ℕ)
    (s : physicalCore x d S hS hAb anchor D26 I plusC plusCover base q) :
    physicalCore x d S hS hAb anchor D26 I C cover base q :=
  ⟨unrefineCore x d S hS hAb anchor I C cover cal q s.val,
    unrefineCore_globalSigned x d S hS hAb anchor D26 I C cover cal base q s.val s.property⟩

def physicalCoreEquiv (q : ℕ) :
    physicalCore x d S hS hAb anchor D26 I C cover base q ≃ₗ[ℝ]
      physicalCore x d S hS hAb anchor D26 I plusC plusCover base q :=
  { refinePhysicalCore x d S hS hAb anchor D26 I C cover cal base q with
    invFun := unrefinePhysicalCore x d S hS hAb anchor D26 I C cover cal base q
    left_inv := fun s => Subtype.ext (unrefine_refine x d S hS hAb anchor I C cover cal q s.val)
    right_inv := fun s => Subtype.ext (refine_unrefine x d S hS hAb anchor I C cover cal q s.val) }

#print axioms unrefineCore_globalSigned
#print axioms physicalCoreEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
