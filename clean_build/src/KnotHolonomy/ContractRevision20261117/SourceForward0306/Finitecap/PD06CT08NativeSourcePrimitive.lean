import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSourcePointCube
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

abbrev sourcePointComplement {K : Representative} {d : ImmersedDisk K} (p : PuncturedSource d) := ({p}ᶜ : Set (PuncturedSource d))
def sourceChartScale {K : Representative} {d : ImmersedDisk K} (p : PuncturedSource d) (r : ℝ) :
    C(PuncturedSource d,E2) := ⟨fun q => r⁻¹ • (q.val - p.val),by
      have h : Continuous (fun q : PuncturedSource d => q.val - p.val) :=
        continuous_subtype_val.sub continuous_const
      exact h.const_smul r⁻¹⟩
theorem sourceChartScale_avoids {K : Representative} {d : ImmersedDisk K} (p : PuncturedSource d) {r : ℝ} (hr : 0 < r) :
    MapsTo (sourceChartScale p r) (sourcePointComplement p) ({(0:E2)}ᶜ) := by
  intro q hq he
  have h : r⁻¹ • (q.val - p.val) = 0 := mem_singleton_iff.mp he
  have D := smul_eq_zero.mp h
  rcases D with hz|hs
  · exact (inv_ne_zero hr.ne') hz
  · exact hq (Subtype.ext (sub_eq_zero.mp hs))

theorem original_source_boundary_avoids_interior {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    (p : PuncturedSource d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    SupportedIn 1 (sourcePointComplement p) ((integralSingularChains (PuncturedSource d)).d 2 1 z) := by
  have hpB := ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
  have sub : (modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d) ⊆ sourcePointComplement p :=
    fun q hq he => hpB (he ▸ hq)
  change _ ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion _)).f 1).hom
  have qb := hz.1
  change _ ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion _)).f 1).hom at qb
  rw [← integralSingularChainsIn_eq_range] at qb ⊢
  exact integralSingularChainsIn_mono 1 sub qb

private theorem original_relative_class_same {X : Type} [TopologicalSpace X]
    (A : Set X) (a b : Chain 2 X)
    (ha : SupportedIn 1 A ((integralSingularChains X).d 2 1 a))
    (hb : SupportedIn 1 A ((integralSingularChains X).d 2 1 b))
    (e : a = b) : originalRelativeTwoClass A a ha = originalRelativeTwoClass A b hb := by
  subst b
  rfl

/-- Every original T.sourceCycle satisfying its existing conditions has
the literal PD04 positive plane primitive after the local source similarity. -/
theorem original_source_has_literal_positive_point_class {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    (p : PuncturedSource d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ r : ℝ, ∃ hr : 0 < r,
      integralRelativeHomologyMap 2 (sourceChartScale p r) (sourceChartScale_avoids p hr)
        (originalRelativeTwoClass (sourcePointComplement p) z (original_source_boundary_avoids_interior d z hz p hp))
        = literalPlaneTwo := by
  obtain ⟨r,g,hr,hg,hzrel⟩ := hz.2 p hp
  let A := sourcePointComplement p
  have hc : SupportedIn 1 A ((integralSingularChains (PuncturedSource d)).d 2 1 (cubeChain 2 g)) :=
    originalSourceCubeChain_boundary_supported d p r hr g hg
  have eq := (originalRelativeTwoClass_eq_iff A z (cubeChain 2 g)
    (original_source_boundary_avoids_interior d z hz p hp) hc).mpr hzrel
  refine ⟨r,hr,?_⟩
  rw [eq,originalRelativeTwoClass_map]
  unfold literalPlaneTwo
  have simpChain : ((integralSingularChainMap (sourceChartScale p r)).f 2).hom (cubeChain 2 g) =
      cubeChain 2 (originalPlaneCubeSimplex 0 1) := by
    rw [originalCubeChain_two_map]
    apply congrArg (cubeChain 2)
    funext π
    apply ContinuousMap.ext
    intro t
    change r⁻¹ • ((g π t).val - p.val) = 0 + (1:ℝ) • cubeSimplexValue 2 π t
    rw [hg,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,zero_add]
  exact original_relative_class_same _ _ _ _ _ simpChain
#print axioms original_source_has_literal_positive_point_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
