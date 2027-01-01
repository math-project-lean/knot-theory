import CT01OriginalIntegralPlaneNormalization
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralPlaneBoundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalCubeChainTransport
open NativeActualRelativeTwoChainRepresentatives NativeActualSourceAnnulusPrism
open CT01OriginalIntegralPlaneNormalization CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint

variable {K : Representative}
local notation "Q" => ({(0:E2)} : Set E2)ᶜ

/-- After literal translation around the same original source interior p,
the boundary of the given z differs from the boundary of the native
positive reference by an exact integral boundary in the punctured plane.
No arbitrary-z substitution and no absolute H₂ or LES theorem. -/
theorem original_source_translated_boundary_agrees_canonical
    (d : ImmersedDisk K) (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    (p : PuncturedSource d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    let f := integralSingularChainMap (originalPlaneAt d p)
    let z₀ := originalSourceAnnulusTwoChain d
    let j := integralSingularChainMap (singularSubspaceInclusion Q)
    ∃ v : Chain 2 (↥Q),
      f.f 1 ((integralSingularChains (PuncturedSource d)).d 2 1 z) -
        f.f 1 ((integralSingularChains (PuncturedSource d)).d 2 1 z₀) =
        j.f 1 ((integralSingularChains (↥Q)).d 2 1 v) := by
  dsimp only
  let M := PuncturedSource d
  let C := integralSingularChains E2
  let A := ({p} : Set M)ᶜ
  let z₀ := originalSourceAnnulusTwoChain d
  let hz₀ := canonical_original_integral_annulus_normalized d
  let f := integralSingularChainMap (originalPlaneAt d p)
  let j := integralSingularChainMap (singularSubspaceInclusion Q)
  have E := original_source_integral_plane_compares_canonical d z hz p hp
  dsimp only at E
  rw [originalRelativeTwoClass_map,originalRelativeTwoClass_map] at E
  obtain ⟨W,hW⟩ := (originalRelativeTwoClass_eq_iff Q
    (f.f 2 z) (f.f 2 z₀) _ _).mp E
  change f.f 2 z - f.f 2 z₀ - C.d 3 2 W ∈ LinearMap.range (j.f 2).hom at hW
  obtain ⟨v,hv⟩ := hW
  refine ⟨v,?_⟩
  have eq := congrArg (C.d 2 1).hom hv
  rw [map_sub,map_sub] at eq
  have nil : C.d 2 1 (C.d 3 2 W) = 0 :=
    ConcreteCategory.congr_hom (C.d_comp_d 3 2 1) W
  have dj := ConcreteCategory.congr_hom (j.comm 2 1) v
  have dz := ConcreteCategory.congr_hom (f.comm 2 1) z
  have dz₀ := ConcreteCategory.congr_hom (f.comm 2 1) z₀
  change C.d 2 1 (j.f 2 v) = j.f 1 ((integralSingularChains (↥Q)).d 2 1 v) at dj
  change C.d 2 1 (f.f 2 z) = f.f 1 ((integralSingularChains M).d 2 1 z) at dz
  change C.d 2 1 (f.f 2 z₀) = f.f 1 ((integralSingularChains M).d 2 1 z₀) at dz₀
  change C.d 2 1 (j.f 2 v) =
    C.d 2 1 (f.f 2 z) - C.d 2 1 (f.f 2 z₀) - C.d 2 1 (C.d 3 2 W) at eq
  rw [nil,sub_zero,dj,dz,dz₀] at eq
  exact eq.symm

#print axioms original_source_translated_boundary_agrees_canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralPlaneBoundary
