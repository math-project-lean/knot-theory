import KnotHolonomy.ProofExecution20261113.OriginalPhysicalNormalAgreementSurvivesComplexMultiplication
import KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalHasSmoothCoreCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open OriginalRegularPositiveNormalHasSmoothCoreCoordinates
open OriginalGlobalSheetProductHasItsExactSimpleZeros
open OriginalPhysicalNormalAgreementSurvivesComplexMultiplication

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalMatchesSheetProductExtensions

theorem the_regular_positive_normal_matches_sheet_product_extensions :
∀ {K : Representative} (d : ImmersedDisk K),
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let R := {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
    let W := fun a => goodCorePatch d a ∩ R
    let V := fun (a : Completion.Surface d) (p : PuncturedSource d) (z : ℂ) =>
      normalVector d a (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr z)
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ U ∧ (∀ p ∈ R, U p ≠ 0) ∧
    ∃ f : Completion.Surface d → PuncturedSource d → ℂ,
      (∀ a, IsOpen (W a) ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (f a) (W a) ∧
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (fun p => f a p * U p) (W a) ∧
        (∀ p ∈ W a, f a p * U p ≠ 0) ∧
        ∀ p ∈ W a, ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
          V a p (f a p) = coreNormalTransport d p (actualPositiveNormal d p hp)) ∧
      (∀ a b p, p ∈ W a → p ∈ W b →
        V a p (f a p * U p) = V b p (f b p * U p)) ∧
      ∀ a b p, p ∈ W a → p ∈ goodCorePatch d b →
        ∀ (hp : d.map (p : E2) ∉ doubleImages d.map) (T : ℂ),
          V b p (T / U p) = coreNormalTransport d p (actualPositiveNormal d p hp) →
          V a p (f a p * U p) = V b p T := by
  intro K d U R W V
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨_,_,_,hU,hne,_⟩ := the_actual_global_sheet_product_has_its_exact_simple_zeros d
  have hUn (p : PuncturedSource d) (hp : p ∈ R) : U p ≠ 0 := by
    apply (hne p).mpr
    rintro ⟨y,b⟩ h
    have him : d.map (globalIncidenceSource d y b : E2) = (y : E4) := by
      cases b
      · exact (disjointDoublePointSites d y).first_image
      · exact (disjointDoublePointSites d y).second_image
    change d.map (p : E2) ∉ doubleImages d.map at hp
    apply hp
    change p = globalIncidenceSource d y b at h
    rw [h,him]
    exact y.property
  have H (a : Completion.Surface d) :=
    the_actual_regular_positive_normal_has_smooth_core_coordinates d a
  let f := fun a => Classical.choose (H a).2
  have hf (a : Completion.Surface d) := Classical.choose_spec (H a).2
  have hread (a : Completion.Surface d) (p : PuncturedSource d) (ha : p ∈ W a)
      (hp : d.map (p : E2) ∉ doubleImages d.map) :
      V a p (f a p) = coreNormalTransport d p (actualPositiveNormal d p hp) :=
    (((hf a).2.2 p ha).2 hp).2
  refine ⟨hU,hUn,f,?_,?_,?_⟩
  · intro a
    refine ⟨(H a).1,(hf a).1,?_,?_,hread a⟩
    · have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
      exact hm.contMDiff.comp_contMDiffOn ((hf a).1.prodMk_space hU.contMDiffOn)
    · intro p hp
      exact mul_ne_zero ((hf a).2.2 p hp).1 (hUn p hp.2)
  · intro a b p ha hb
    have h := the_physical_normal_agreement_survives_complex_multiplication d a b p ha.1 hb.1
    exact h.2.2.1 (f a p) (f b p) (U p)
      ((hread a p ha ha.2).trans (hread b p hb ha.2).symm)
  · intro a b p ha hb hp T ht
    have h := the_physical_normal_agreement_survives_complex_multiplication d a b p ha.1 hb
    exact h.2.2.2.2 (f a p) T (U p) (hUn p ha.2) ((hread a p ha hp).trans ht.symm)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let R := {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
    let W := fun a => goodCorePatch d a ∩ R
    let V := fun (a : Completion.Surface d) (p : PuncturedSource d) (z : ℂ) =>
      normalVector d a (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr z)
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ U ∧ (∀ p ∈ R, U p ≠ 0) ∧
    ∃ f : Completion.Surface d → PuncturedSource d → ℂ,
      (∀ a, IsOpen (W a) ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (f a) (W a) ∧
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (fun p => f a p * U p) (W a) ∧
        (∀ p ∈ W a, f a p * U p ≠ 0) ∧
        ∀ p ∈ W a, ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
          V a p (f a p) = coreNormalTransport d p (actualPositiveNormal d p hp)) ∧
      (∀ a b p, p ∈ W a → p ∈ W b →
        V a p (f a p * U p) = V b p (f b p * U p)) ∧
      ∀ a b p, p ∈ W a → p ∈ goodCorePatch d b →
        ∀ (hp : d.map (p : E2) ∉ doubleImages d.map) (T : ℂ),
          V b p (T / U p) = coreNormalTransport d p (actualPositiveNormal d p hp) →
          V a p (f a p * U p) = V b p T := the_regular_positive_normal_matches_sheet_product_extensions

end KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalMatchesSheetProductExtensions
