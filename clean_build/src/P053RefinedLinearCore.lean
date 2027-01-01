import P053RefinedCoreInverse

/-! The inverse orientation refinement as an actual linear map on the
unchanged native compact core. Each chart value is the existing two-sign
sum, and both inverse identities use the original chart readbacks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff BigOperators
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
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source) (cal : CalibrationData I C)
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "Raw" q:arg => AtlasCore x d S hS hAb anchor I C cover q
local notation "Plus" q:arg => AtlasCore x d S hS hAb anchor I plusC plusCover q

def unrefineLinear (q : ℕ) : Plus q →ₗ[ℝ] Raw q where
  toFun := unrefineCore x d S hS hAb anchor I C cover cal q
  map_add' a b := by
    apply NativeCompactCore.ext_on
    intro i z hz
    obtain ⟨s,hs⟩ := raw_sign_cover I C cal i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (unrefineCore x d S hS hAb anchor I C cover cal q (a+b)).val i z v =
      (unrefineCore x d S hS hAb anchor I C cover cal q a).val i z v +
        (unrefineCore x d S hS hAb anchor I C cover cal q b).val i z v
    rw [unrefineCore_readback x d S hS hAb anchor I C cover cal q (a+b) i s z hs,
      unrefineCore_readback x d S hS hAb anchor I C cover cal q a i s z hs,
      unrefineCore_readback x d S hS hAb anchor I C cover cal q b i s z hs]
    rfl
  map_smul' c a := by
    apply NativeCompactCore.ext_on
    intro i z hz
    obtain ⟨s,hs⟩ := raw_sign_cover I C cal i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (unrefineCore x d S hS hAb anchor I C cover cal q (c • a)).val i z v =
      c • (unrefineCore x d S hS hAb anchor I C cover cal q a).val i z v
    rw [unrefineCore_readback x d S hS hAb anchor I C cover cal q (c • a) i s z hs,
      unrefineCore_readback x d S hS hAb anchor I C cover cal q a i s z hs]
    rfl

theorem unrefineLinear_apply (q : ℕ) (a : Plus q) :
    unrefineLinear x d S hS hAb anchor I C cover cal q a =
      unrefineCore x d S hS hAb anchor I C cover cal q a := rfl

theorem unrefineLinear_refine (q : ℕ) (a : Raw q) :
    unrefineLinear x d S hS hAb anchor I C cover cal q
      (refineCore x d S hS hAb anchor I C cover cal q a) = a :=
  unrefine_refine x d S hS hAb anchor I C cover cal q a

theorem refine_unrefineLinear (q : ℕ) (a : Plus q) :
    refineCore x d S hS hAb anchor I C cover cal q
      (unrefineLinear x d S hS hAb anchor I C cover cal q a) = a :=
  refine_unrefine x d S hS hAb anchor I C cover cal q a

#print axioms unrefineLinear
#print axioms unrefineLinear_refine
#print axioms refine_unrefineLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
