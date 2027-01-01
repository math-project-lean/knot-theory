import KnotHolonomy.ContractRevision20261109.SourceCapGlobalMetricDeckGerm
import KnotHolonomy.ContractRevision20261109.SourceFiniteOrbitMetricGerm

/-! An actual positive smooth invariant metric tensor on the SAME filled
SOURCE cap, equal to the SAME original-S tensor on a single invariant open
neighbourhood of its entire boundary. The global extension and every
finite-orbit neighbourhood are supplied internally from the original
cap/S geometry. No auxiliary metric or equivariance assumption is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapInvariantMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapMatchedCollarMetric SourceCapMetricBoundaryCoverage SourceActualCapGlobalMetric
open SourceSmoothTensorPullback SourceFiniteDeckMetricAverage SourceFiniteOrbitMetricGerm
open SourceCapGlobalMetricDeckGerm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capProjectedBoundary_positiveDeck_mapsTo :
    MapsTo (capFilledPositiveDeck x d n) (capProjectedBoundary x d n) (capProjectedBoundary x d n) := by
  intro z hz
  change ‖(capBranchedProjection x d n (capFilledPositiveDeck x d n z)).val‖=1
  rw [capFilledPositiveDeck_projection]
  exact hz

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem exists_capGlobalInvariantMatchedMetric (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ g : ∀ z : CapFilledCarrier x d n,
        TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
      (∀ z, ∀ u v : TangentSpace (𝓡∂ 4) z, g z u v=g z v u) ∧
      (∀ z, ∀ u : TangentSpace (𝓡∂ 4) z, u≠0 → 0<g z u u) ∧
      ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2) ∧
      (∀ z, ∀ u v : TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v)=g z u v) ∧
      ∃ W : TopologicalSpace.Opens (CapFilledCarrier x d n),
        capProjectedBoundary x d n ⊆ W ∧ (W : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn ∧
        (∀ z, capFilledPositiveDeck x d n z∈W ↔ z∈W) ∧
        ∀ z∈W, g z=capMatchedCollarTensor x d n hn S k z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,hgs,hgp,hgq,V,hBV,hVU,hgV⟩ := exists_capGlobalMatchedMetric x d n hn S hS k
  let D := capFilledPositiveDeck x d n
  have hD : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ D := capFilledPositiveDeck_smooth x d n hn
  let W := finiteOrbitOpen D hD.continuous n V
  refine ⟨finiteDeckMetricAverage (𝓡∂ 4) D n g,
    finiteDeckMetricAverage_symmetric (𝓡∂ 4) D n g hgs,
    finiteDeckMetricAverage_positive (𝓡∂ 4) D n hn g hgp,
    finiteDeckMetricAverage_quadratic_smooth (𝓡∂ 4) D hD n g hgq,
    finiteDeckMetricAverage_invariant (𝓡∂ 4) D hD n (capFilledPositiveDeck_iterate_period x d n) g,
    W,finiteOrbitOpen_covers D hD.continuous n V _ hBV (capProjectedBoundary_positiveDeck_mapsTo x d n),
    hVU.trans' (finiteOrbitOpen_subset D hD.continuous n hn V),
    finiteOrbitOpen_deck_iff D hD.continuous n hn (capFilledPositiveDeck_iterate_period x d n) V,?_⟩
  intro z hz
  have hzV : z∈V := finiteOrbitOpen_subset D hD.continuous n hn V hz
  have he : finiteDeckMetricAverage (𝓡∂ 4) D n g z=g z := by
    apply finiteDeckMetricAverage_eq_of_orbit (𝓡∂ 4) D n hn g z
    intro j hj
    exact capGlobalMetric_iterate_on_collar x d n hn S hS k g hgs hgq V hVU hgV j z hzV
      (hz ⟨j,Finset.mem_range.mp hj⟩)
  exact he.trans (hgV z hzV)

#print axioms exists_capGlobalInvariantMatchedMetric
end KnotHolonomy.ContractRevision20261109.SourceActualCapInvariantMetric
