import P013SmoothPrism
import P013OriginalPairHomotopy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function CategoryTheory Opposite Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Actual
open SC20Actual SC22 AD01Reentry1014 P013SmoothPrism P013Admissible
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {X : Type} [TopologicalSpace X]

/-- The original chosen admissible species, pulled back along the literal
local inclusion. This introduces no alternate class of smooth simplices. -/
def localSmooth (ι : C(X,Filled x d n)) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  (filledSmoothSingular x d n hn).preimage (TopCat.toSSet.map (TopCat.ofHom ι))

/-- The same SC20 pair restriction construction on the actual local TopPair. -/
abbrev localSmoothPair (E : Set X) (ι : C(X,Filled x d n)) : SSetPair.{0} :=
  (TopPair.toSSetPair.obj (TopPair.ofSubset E)).restrict (localSmooth x d n hn ι)

/-- A constant simplex remains the same rational point generator in every
degree; a global constant coordinate extension proves its original admissibility. -/
theorem constantSmooth (p : Filled x d n) (k : ℕ) :
    letI := capFilledChartedSpace x d n hn
    hasSmoothNeighborhood (𝓡∂ 4) (op ⦋k⦌)
      ((TopCat.toSSetObjEquiv (TopCat.of (Filled x d n)) (op ⦋k⦌)).symm
        (ContinuousMap.const _ p)) := by
  letI := capFilledChartedSpace x d n hn
  intro z
  refine ⟨p,univ,isOpen_univ,mem_univ _,?_,fun _ => extChartAt (𝓡∂ 4) p p,?_,?_⟩
  · intro w _
    change p ∈ (extChartAt (𝓡∂ 4) p).source
    rw [extChartAt_source]
    exact mem_chart_source (EuclideanHalfSpace 4) p
  · intro a _
    exact contMDiffAt_const
  · intro w _
    rfl

/-- Actual AD01 is called on the same homotopy and original input simplex.
The genuinely open prism neighbourhood is proved by composition. -/
theorem filledPrismMember (ι : C(X,Filled x d n)) (h : C(unitInterval × X,X)) :
    letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂ 4) ι h →
    ∀ (k : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
      s ∈ (localSmooth x d n hn ι).obj (op ⦋k⦌) → ∀ i : Fin (k+1),
      prismSingular (localPrism ι h s) i ∈
        (filledSmoothSingular x d n hn).obj (op ⦋k+1⦌) := by
  letI := capFilledChartedSpace x d n hn
  intro he k s hs i
  have hp : smoothPrismNeighborhood (𝓡∂ 4) (localPrism ι h s) :=
    smoothPrism_of_chartExtension (𝓡∂ 4) ι h he s hs
  exact AD01Data.actual.filled_prism x d n hn k (localPrism ι h s) hp i

/-- The exact original global quotient comparison carried into every
local restriction; both original producer constants are explicitly retained. -/
theorem originalQuotient :
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison := by
  have h := SC20.actual.smoothQuotient x d n hn
  exact (AD01Data.actual.original_quotient x d n hn).trans h.symm |>.trans h

#print axioms constantSmooth
#print axioms filledPrismMember
#print axioms originalQuotient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Actual
