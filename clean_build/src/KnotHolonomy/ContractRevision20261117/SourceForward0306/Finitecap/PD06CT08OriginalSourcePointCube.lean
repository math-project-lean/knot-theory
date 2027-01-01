import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IntegralToAbsolute
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

private def sourcePointProjection {X : Type} [TopologicalSpace X] (A : Set X) :
    integralSingularChains X ⟶ integralRelativeChains A := originalIntProjection A

/-- The original arbitrary source fundamental cycle, not a newly selected
fundamental chain, has the specified positive coordinate-cube readback
in the literal pointed relative quotient. -/
theorem originalSourceFundamental_point_cube {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    (p : PuncturedSource d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ r > (0:ℝ), ∃ g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3),PuncturedSource d),
      (∀ π t, (g π t).val = p.val + r • cubeSimplexValue 2 π t) ∧
      ∃ b : Chain 3 (PuncturedSource d),
        ((sourcePointProjection ({p}ᶜ)).f 2).hom z =
          ((sourcePointProjection ({p}ᶜ)).f 2).hom (cubeChain 2 g) +
          (integralRelativeChains ({p}ᶜ)).d 3 2 (((sourcePointProjection ({p}ᶜ)).f 3).hom b) := by
  obtain ⟨r,g,hr,hg,b,hb⟩ := hz.2 p hp
  let P := sourcePointProjection ({p}ᶜ)
  refine ⟨r,hr,g,hg,b,?_⟩
  let d' := (integralSingularChains (PuncturedSource d)).d 3 2
  let u := z - cubeChain 2 g - d' b
  change u ∈ LinearMap.range
    ((integralSingularChainMap (singularSubspaceInclusion ({p}ᶜ))).f 2).hom at hb
  obtain ⟨v,hv⟩ := hb
  have hu : (P.f 2).hom u = 0 :=
    (chainCokernelπ_eq_zero_iff (integralSingularChainMap (singularSubspaceInclusion ({p}ᶜ))) 2 u).mpr ⟨v,hv⟩
  have hd' := ConcreteCategory.congr_hom (P.comm 3 2) b
  change (integralRelativeChains ({p}ᶜ)).d 3 2 ((P.f 3).hom b) = (P.f 2).hom (d' b) at hd'
  change (P.f 2).hom z = (P.f 2).hom (cubeChain 2 g) + (integralRelativeChains ({p}ᶜ)).d 3 2 ((P.f 3).hom b)
  rw [hd']
  change (P.f 2).hom (z - cubeChain 2 g - d' b) = 0 at hu
  rw [map_sub,map_sub,sub_sub,sub_eq_zero] at hu
  exact hu
#print axioms originalSourceFundamental_point_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
