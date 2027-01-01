import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualInteriorPrismHomology
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [T2Space M]

/-- Local smoothing with the exact cap interior as codomain of the full compact
prism, preserving the rational degree-two homology class of any domain cycle.
A single interior coordinate ball is needed; this is not finite-chart gluing. -/
theorem actualInterior_local_same_class
    (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (W : GC01Data x d n hn) (p : CapFilledCarrier x d n)
    (f : C(M,CapFilledCarrier x d n)) (hf : ∀ a, f a ∉ actualBoundary x d n hn)
    (c : EuclideanSpace ℝ (Fin 4)) (r₀ r : ℝ) (hr : r₀ < r)
    {S U : Set M} (hS : IsClosed S) (hU : U ∈ nhdsSet S) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let e := extChartAt IC p
    (∀ a, f a ∈ e.source) →
    (∀ a, dist (e (f a)) c < r₀) →
    (ball c r ⊆ e.target) →
    (∀ z ∈ ball c r, e.symm z ∉ actualBoundary x d n hn) →
    ContMDiffOn IM IC ∞ f U →
    ∃ (g : C(M,CapFilledCarrier x d n)) (hg : ∀ a, g a ∉ actualBoundary x d n hn)
      (Q : (interiorEndpoint f hf).Homotopy (interiorEndpoint g hg)),
      ContMDiff IM IC ∞ g ∧ IsCompact (range Q) ∧
      (∀ z, W.firstCopy (Q z).val ∉ range (inclusion (actualBoundary x d n hn) false)) ∧
      (∀ (t : Icc (0 : ℝ) 1) (a : M), a ∈ S → (Q (t,a)).val = f a) ∧
      let F := (singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)
      HomologicalComplex.homologyMap (F.map (TopCat.ofHom (interiorEndpoint f hf))) 2 =
      HomologicalComplex.homologyMap (F.map (TopCat.ofHom (interiorEndpoint g hg))) 2 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  dsimp only
  intro hsrc hdist htar hint hfU
  obtain ⟨g,P,hg,hfear,hcopy,hfix⟩ :=
    actualInterior_chart_relative_prism IM x d n hn W p f c r₀ r hr hS hU hsrc hdist htar hint hfU
  have hgend (a : M) : g a ∉ actualBoundary x d n hn := by
    have h : P ((1 : unitInterval),a) = g a := P.map_one_left a
    rw [←h]
    exact hfear (1,a)
  obtain ⟨Q,hQ,hcompact⟩ := toActualInteriorPrism P hfear hf hgend
  refine ⟨g,hgend,Q,hg,hcompact,?_,?_,actualInteriorPrism_preserves_rational_H2 Q⟩
  · intro z
    rw [hQ]
    exact hcopy z
  · intro t a ha
    rw [hQ]
    exact hfix t a ha

#print axioms actualInterior_local_same_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
