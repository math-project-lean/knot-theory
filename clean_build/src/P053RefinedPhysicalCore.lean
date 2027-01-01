import P037ActualPhysicalFlat
import P037OrientedGeometry

/-! The original auxiliary compact form core is pulled to its actual
orientation-sign refinement. Every chart keeps zero extension and the
same compact support on the unchanged native manifold. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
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
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ} [NeZero m]
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (cal : CalibrationData I C)
local notation "rawA" => ofDiffeomorphicCover I C cover
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "plusA" => P037OrientedGeometry.atlas I C cal cover
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "RawCore" q => AtlasCore x d S hS hAb anchor I C cover q
local notation "PlusCore" q => AtlasCore x d S hS hAb anchor I plusC plusCover q

theorem raw_covariance (q : ℕ) (s : RawCore q) (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) (v : Fin q → NativeE m) :
    s.val j (overlap I C i j z) (fun k => fderiv ℝ (overlap I C i j) z (v k)) =
      s.val i z v := by
  have h := congrArg
    (fun T : NativeAlternating m q V => T (fun k => ((rawA).derivative (i,j) z) (v k)))
    (s.property.2.1.2 (i,j) z hz)
  erw [nativeAlternating_arrow_all_slots x d S hS hAb anchor rawA q (i,j) z hz] at h
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hd := overlapDerivative_eq I C i j z hz
  rw [fderivWithin_of_isOpen (overlap I C i j).open_source hz] at hd
  change s.val j (overlap I C i j z)
    (fun k => (overlapDerivative I C i j z).toContinuousLinearMap (v k)) = s.val i z v at h
  simpa only [hd] using h

def refineField (q : ℕ) (s : RawCore q) (a : ι × Bool) (z : NativeE m) :
    NativeAlternating m q V :=
  if z ∈ (plusC a).target then
    (s.val a.1 ((signEquiv (m:=m) a.2).symm z)).compContinuousLinearMap
      (signEquiv (m:=m) a.2).symm.toContinuousLinearMap else 0

theorem refineField_on (q : ℕ) (s : RawCore q) (a : ι × Bool) (z : NativeE m)
    (hz : z ∈ (plusC a).target) :
    refineField x d S hS hAb anchor I C cover cal q s a z =
      (s.val a.1 ((signEquiv (m:=m) a.2).symm z)).compContinuousLinearMap
        (signEquiv (m:=m) a.2).symm.toContinuousLinearMap := if_pos hz

theorem refineField_smooth (q : ℕ) (s : RawCore q) (a : ι × Bool) :
    ContDiffOn ℝ ∞ (refineField x d S hS hAb anchor I C cover cal q s a)
      (plusC a).target := by
  let T : NativeAlternating m q V →L[ℝ] NativeAlternating m q V :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      (signEquiv (m:=m) a.2).symm.toContinuousLinearMap
  have hraw := (s.property.1 a.1).comp
    (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn
    (refined_target_raw I C cal.sign cal.locally_constant a)
  exact (T.contDiff.comp_contDiffOn hraw).congr
    (fun z hz => refineField_on x d S hS hAb anchor I C cover cal q s a z hz)

theorem refineField_covariance (q : ℕ) (s : RawCore q) (a b : ι × Bool)
    (z : NativeE m) (hz : z ∈ (overlap I plusC a b).source)
    (v : Fin q → NativeE m) :
    refineField x d S hS hAb anchor I C cover cal q s b (overlap I plusC a b z)
      (fun k => fderiv ℝ (overlap I plusC a b) z (v k)) =
        refineField x d S hS hAb anchor I C cover cal q s a z v := by
  rw [refineField_on x d S hS hAb anchor I C cover cal q s a z hz.1,
    refineField_on x d S hS hAb anchor I C cover cal q s b
      (overlap I plusC a b z) ((plusC b).map_source hz.2)]
  change s.val b.1 ((signEquiv (m:=m) b.2).symm (overlap I plusC a b z))
    (fun k => (signEquiv (m:=m) b.2).symm (fderiv ℝ (overlap I plusC a b) z (v k))) = _
  erw [refined_overlap_value I C cal.sign cal.locally_constant a b z,ContinuousLinearEquiv.symm_apply_apply]
  have hv : (fun k => (signEquiv (m:=m) b.2).symm
      (fderiv ℝ (overlap I plusC a b) z (v k))) =
      (fun k => fderiv ℝ (overlap I C a.1 b.1) ((signEquiv (m:=m) a.2).symm z)
        ((signEquiv (m:=m) a.2).symm (v k))) := by
    funext k
    exact refined_overlap_tangent I C cal.sign cal.locally_constant a b z hz (v k)
  rw [hv]
  exact raw_covariance x d S hS hAb anchor I C cover q s a.1 b.1 _
    (refined_overlap_raw I C cal.sign cal.locally_constant a b z hz) _

def refineCore (q : ℕ) (s : RawCore q) : PlusCore q := by
  classical
  let f := refineField x d S hS hAb anchor I C cover cal q s
  refine ⟨f,refineField_smooth x d S hS hAb anchor I C cover cal q s,?_,?_,?_⟩
  · constructor
    · intro a k z hz
      apply ContinuousAlternatingMap.ext
      intro v
      erw [nativeAlternating_deck_all_slots x d S hS hAb anchor plusA q a k z hz]
    · intro ab z hz
      apply ContinuousAlternatingMap.ext
      intro v
      erw [nativeAlternating_arrow_all_slots x d S hS hAb anchor plusA q ab z hz]
      have hd := overlapDerivative_eq I plusC ab.1 ab.2 z hz
      rw [fderivWithin_of_isOpen (overlap I plusC ab.1 ab.2).open_source hz] at hd
      have h := refineField_covariance x d S hS hAb anchor I C cover cal q s ab.1 ab.2 z hz
        (fun k => ((plusA).derivative ab z).symm (v k))
      have hv : (fun k => fderiv ℝ (overlap I plusC ab.1 ab.2) z
          (((plusA).derivative ab z).symm (v k))) = v := by
        funext k
        rw [←hd]
        exact (overlapDerivative I plusC ab.1 ab.2 z).apply_symm_apply (v k)
      rw [hv] at h
      exact h
  · obtain ⟨K,hK,hs⟩ := s.property.2.2.1
    refine ⟨K,hK,?_⟩
    intro a z hz hnot
    change refineField x d S hS hAb anchor I C cover cal q s a z = 0
    rw [refineField_on x d S hS hAb anchor I C cover cal q s a z hz,
      hs a.1 ((signEquiv (m:=m) a.2).symm z)
        (refined_target_raw I C cal.sign cal.locally_constant a z hz) hnot]
    ext v
    rfl
  · intro a z hz
    exact if_neg hz

theorem refineCore_readback (q : ℕ) (s : RawCore q) (a : ι × Bool) (z : NativeE m)
    (hz : z ∈ (plusC a).target) (v : Fin q → NativeE m) :
    (refineCore x d S hS hAb anchor I C cover cal q s).val a z v =
      s.val a.1 ((signEquiv (m:=m) a.2).symm z)
        (fun k => (signEquiv (m:=m) a.2).symm (v k)) := by
  change refineField x d S hS hAb anchor I C cover cal q s a z v = _
  rw [refineField_on x d S hS hAb anchor I C cover cal q s a z hz]
  rfl

#print axioms refineCore
#print axioms refineCore_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
