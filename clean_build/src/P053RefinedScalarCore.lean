import P053RefinedPhysicalCore
import P053SignedGlobalMultiplier

/-! The literal scalar multiplier commutes with the actual sign refinement.
Its refined smoothness is derived from the raw chart pullback, including
noncompact prescribed positive weights. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedScalarCore
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry P037OriginalFlat P053RefinedCore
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
local notation "PlusC" => P037OrientedGeometry.charts I C cal
local notation "PlusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "Plus" => P037OrientedGeometry.atlas I C cal cover
local notation "Core" q => AtlasCore x d S hS hAb anchor I C cover q

 theorem scalar_smooth (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((C i).symm z)) (C i).target) :
    ∀ a, ContDiffOn ℝ ∞ (fun z => φ ((PlusC a).symm z)) (PlusC a).target := by
  intro a
  exact (hφ a.1).comp (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn
    (P037OrientedMetric.refined_target_raw I C cal.sign cal.locally_constant a)

 theorem commute (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((C i).symm z)) (C i).target)
    (q : ℕ) (s : Core q) :
    refineCore x d S hS hAb anchor I C cover cal q
      (atlasScalarMultiplication x d S hS hAb anchor I C cover φ hφ q s) =
    atlasScalarMultiplication x d S hS hAb anchor I PlusC PlusCover φ
      (scalar_smooth I C cal φ hφ) q
      (refineCore x d S hS hAb anchor I C cover cal q s) := by
  apply NativeCompactCore.ext_on
  intro a z hz
  apply ContinuousAlternatingMap.ext
  intro v
  rw [refineCore_readback x d S hS hAb anchor I C cover cal q _ a z hz v]
  change φ ((C a.1).symm ((signEquiv (m:=m) a.2).symm z)) •
    s.val a.1 ((signEquiv (m:=m) a.2).symm z) (fun j => (signEquiv (m:=m) a.2).symm (v j)) =
      φ ((PlusC a).symm z) • (refineCore x d S hS hAb anchor I C cover cal q s).val a z v
  rw [refineCore_readback x d S hS hAb anchor I C cover cal q s a z hz v]
  rfl
#print axioms scalar_smooth
#print axioms commute
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedScalarCore
end
