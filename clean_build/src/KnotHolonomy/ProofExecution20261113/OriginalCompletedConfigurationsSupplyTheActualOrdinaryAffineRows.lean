import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationsSupplyTheActualOrdinaryAffineRows

universe u

theorem the_original_completed_configuration_supplies_the_same_ordinary_weak_rows_for_every_smooth_reference :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    S.GeometryConditions →
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let b := ASDDomains.coefficientBasis
      let g := S.metricData.metric
      let e := S4StereographicMetric.basis
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
        sameNativeWeakCurvature S x F →
        ∃ (h : ASDAdjoint.CovariantTensor E 1) (k : ASDAdjoint.CovariantTensor E 2)
          (Fref : ASDClosedGraph.TwoForm E),
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
          ASDClosedGraph.WeakCurvatureIdentity E S.measure h k Fref F ∧
          ∀ r : Fin 4 → Model 4 → V, (∀ j, ContDiffOn ℝ ∞ (r j) U) →
        let A := fun (j : Fin 4) (z : Model 4) =>
          r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b h a ![j] l z • b l
        let D := fun (i j : Fin 4) (z : Model 4) =>
          fderiv ℝ (r j) z (e i) +
            ∑ l, CovariantWeakSobolev.weakPartialCoefficient V g S.nativeAdjoint.val b
              h k a i ![j] l z • b l
        ∀ (K O : Set (Model 4)), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
          let μ₀ := (volume : Measure (Model 4)).restrict K
          OriginalNativeAffineWeakRows K O A D ∧ (∀ i, MemLp (A i) 4 μ₀) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG a χ T U b g e x F hF
  obtain ⟨jets, Fref, hPhys, hRef, hCurv, hWeak, _, _⟩ :=
    ActualOrderedWitnessSupport.the_same_original_completed_configuration_has_its_ordered_weak_cover_input
      S hG x F hF
  have hm : 0 < S.order - 1 := by
    have h := hG.order_admissible
    omega
  have hd := hWeak 0 hm
  have h4 :=
    CriticalOriginalSupport.the_same_actual_unweighted_completed_configuration_read_has_its_l4
      S hG x (jets 0) hPhys
  refine ⟨jets 0, jets 1, Fref, hRef, hCurv, ?_⟩
  intro r hr A D K O hK hKU hO hOK μ₀
  have hKt : K ⊆ χ.target := fun _ hz => (hKU hz).1
  have hPull :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK hKt).2 _ 4 h4.norm
  exact the_same_ordinary_weak_partial_coefficients_form_the_actual_critical_affine_rows
    S a (jets 0) (jets 1) r hd hr K O hK hKU hO hOK hPull

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationsSupplyTheActualOrdinaryAffineRows
