import CT01OriginalSourceIntegralAnnulusEnds
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralNormalizationBoundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalCubeChainTransport
open NativeActualRelativeTwoChainRepresentatives

variable {K : Representative} (d : ImmersedDisk K)
local notation "M" => PuncturedSource d

/-- The original integral positive cube determines the boundary of the
same original z modulo an actual integral boundary supported away from
the original interior point. No rational coefficient change. -/
theorem original_source_normalization_boundary_away
    (z : Chain 2 M) (hz : SourceFundamentalCycle d z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ r > (0:ℝ), ∃ g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3),M),
      (∀ π t, (g π t).val = p.val + r • cubeSimplexValue 2 π t) ∧
      ∃ v : Chain 2 (↥(({p} : Set M)ᶜ)),
        (integralSingularChains M).d 2 1 z -
          (integralSingularChains M).d 2 1 (cubeChain 2 g) =
          (integralSingularChainMap (singularSubspaceInclusion ({p}ᶜ))).f 1
            ((integralSingularChains (↥(({p} : Set M)ᶜ))).d 2 1 v) := by
  obtain ⟨r,g,hr,hg,w,hw⟩ := hz.2 p hp
  let C := integralSingularChains M
  let j := integralSingularChainMap (singularSubspaceInclusion (({p} : Set M)ᶜ))
  change z - cubeChain 2 g - C.d 3 2 w ∈ LinearMap.range (j.f 2).hom at hw
  obtain ⟨v,hv⟩ := hw
  refine ⟨r,hr,g,hg,v,?_⟩
  have eq := congrArg (C.d 2 1).hom hv
  rw [map_sub,map_sub] at eq
  have eq0 : C.d 2 1 (C.d 3 2 w) = 0 :=
    ConcreteCategory.congr_hom (C.d_comp_d 3 2 1) w
  have eqv := ConcreteCategory.congr_hom (j.comm 2 1) v
  change C.d 2 1 (j.f 2 v) = j.f 1 ((integralSingularChains (↥(({p} : Set M)ᶜ))).d 2 1 v) at eqv
  change C.d 2 1 (j.f 2 v) =
    C.d 2 1 z - C.d 2 1 (cubeChain 2 g) - C.d 2 1 (C.d 3 2 w) at eq
  rw [eq0,sub_zero,eqv] at eq
  exact eq.symm

#print axioms original_source_normalization_boundary_away
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralNormalizationBoundary
