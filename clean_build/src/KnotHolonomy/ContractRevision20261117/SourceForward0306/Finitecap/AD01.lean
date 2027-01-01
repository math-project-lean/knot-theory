import AD011014ClosurePackage
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold Convexity DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
/-- C0306-257. Fixed original SC20 smooth species and full-native locally lifted
species. No assertion of a smooth/continuous homology equivalence is made. -/
structure AD01Data (D : SC20Data) : Prop where
  smooth : SmoothClosure
  native : NativeClosure
  filled_prism : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (k : ℕ) (h : C(Prism k,Filled x d n)),
    letI := capFilledChartedSpace x d n hn
    smoothPrismNeighborhood (𝓡∂ 4) h → ∀ i : Fin (k+1),
      prismSingular h i ∈ (filledSmoothSingular x d n hn).obj (Opposite.op ⦋k+1⦌)
  native_barycentric : ∀ {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋k⦌)),
    nativeSmooth A (Opposite.op ⦋k⦌) s → ∀ σ : Equiv.Perm (Fin (k+1)),
      nativeSmooth A (Opposite.op ⦋k⦌) (barySingular s σ)
  original_quotient : ∀ x d n hn,
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (D.carrier x d n hn).relativeComparison
namespace AD01Data

theorem ofActual (D : SC20Data) : AD01Data D where
  smooth := smoothClosure
  native := nativeClosure
  filled_prism := by
    intro x d n hn k h
    let := capFilledChartedSpace x d n hn
    exact smooth_prism_membership (𝓡∂ 4) h
  native_barycentric := native_barycentric_membership
  original_quotient := D.smoothQuotient

theorem actual : AD01Data SC20.actual := ofActual SC20.actual
end AD01Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
