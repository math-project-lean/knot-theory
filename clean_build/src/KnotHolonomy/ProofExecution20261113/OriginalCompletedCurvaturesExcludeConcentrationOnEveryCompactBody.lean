import KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvatureHasUniformlySmallPhysicalSurfaceNeighborhoods
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakChartsGiveUniformSmallPhysicalNeighborhoods
import KnotHolonomy.ProofExecution20261113.OriginalCompletedWeakCurvatureHasItsActualOrdinaryCriticalRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvatureHasUniformlySmallPhysicalSurfaceNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakChartsGiveUniformSmallPhysicalNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalCompletedWeakCurvatureHasItsActualOrdinaryCriticalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody

universe u

theorem the_same_completed_subcritical_curvatures_exclude_actual_concentration_on_every_compact_body :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    0 < ν → S.GeometryConditions →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        (∀ (a : Completion.Ambient disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (ASDGeometry.Complement G)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (ASDGeometry.Complement G)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk) (U : ℕ → Set (ASDGeometry.Complement G)),
          (∀ O : Set (Completion.Ambient disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hν hG x F f M E₀ hM hE hsmall hx hf hmass hself
  have hpoint (a : Completion.Ambient disk) (δ : ℝ) (hδ : 0 < δ) :
      ∃ O : Set (Completion.Ambient disk), IsOpen O ∧ a ∈ O ∧
        ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (ASDGeometry.Complement G)),
          ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ := by
    by_cases ha : a ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := ha
      exact the_actual_subcritical_completed_curvatures_have_uniformly_small_ambient_surface_neighborhoods
        S hν hG x F f M E₀ hM hE hsmall hx hf hmass hself s δ hδ
    let p : ASDGeometry.Complement G := ⟨a, ha⟩
    have hν' : (1 : ℝ) ≤ (ν : ℝ) := by
      exact_mod_cast (show 1 ≤ ν from hν)
    have hbound (n : ℕ) : ‖f n‖ ^ 2 / 2 ≤ E₀ :=
      (le_mul_of_one_le_left (by positivity : 0 ≤ ‖f n‖ ^ 2 / 2) hν').trans (hmass n)
    obtain ⟨W, hW, hp, hval⟩ :=
      the_same_subcritical_ordinary_weak_charts_have_uniform_small_physical_neighborhoods
        S hG p F f M E₀ hM hE hsmall hf hbound hself
        (fun K O hK hKU hO hOK n =>
          the_original_completed_weak_curvature_has_its_same_critical_affine_rows_on_every_ordinary_chart
            S hG p (x n) (F n) (hx n) K O hK hKU hO hOK) δ hδ
    obtain ⟨O, ho, heq⟩ := (isOpen_induced_iff
      (f := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)) (s := W)).mp hW
    refine ⟨O, ho, ?_, ?_⟩
    · change p ∈ (Subtype.val ⁻¹' O : Set (ASDGeometry.Complement G))
      rw [heq]
      exact hp
    · rw [heq]
      exact hval
  refine ⟨hpoint, ?_, ?_⟩
  · intro K hK δ hδ
    choose U hU using fun a => hpoint a δ hδ
    have hcover : K ⊆ ⋃ a, U a := fun a _ => Set.mem_iUnion.mpr ⟨a, (hU a).2.1⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun a => (hU a).1) hcover
    refine ⟨t.image U, ?_, ?_⟩
    · intro y hy
      obtain ⟨a, ha, hay⟩ := Set.mem_iUnion₂.mp (ht hy)
      exact Set.mem_sUnion.mpr ⟨U a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, hay⟩
    · intro O hO
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hO
      exact ⟨(hU a).1, (hU a).2.2⟩
  · intro a U hU δ hδ
    obtain ⟨O, ho, ha, hval⟩ := hpoint a δ hδ
    filter_upwards [hU O ho ha] with j hj
    intro n
    have hi : Integrable (fun q => ‖f n q‖ ^ 2 / 2) S.measure :=
      (Lp.memLp (f n)).norm.integrable_sq.div_const 2
    apply lt_of_le_of_lt _ (hval n)
    apply setIntegral_mono_set hi.integrableOn
    · exact Filter.Eventually.of_forall fun q => by
        change 0 ≤ ‖f n q‖ ^ 2 / 2
        positivity
    · exact Filter.Eventually.of_forall fun _ h => hj h

end KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
