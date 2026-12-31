import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationsSupplyTheActualOrdinaryAffineRows
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart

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
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
open KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationsSupplyTheActualOrdinaryAffineRows
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedWeakCurvatureHasItsActualOrdinaryCriticalRows

universe u

theorem the_original_completed_weak_curvature_has_its_same_critical_affine_rows_on_every_ordinary_chart :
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
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
        sameNativeWeakCurvature S x F →
        ∀ (K O : Set (Model 4)), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
          ∃ (A : Fin 4 → Model 4 → V) (D : Fin 4 → Fin 4 → Model 4 → V),
            OriginalNativeAffineWeakRows K O A D ∧
            (∀ i, MemLp (A i) 4 ((volume : Measure (Model 4)).restrict K)) ∧
            ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
                T.continuousLinearMapAt ℝ (χ.symm z)
                  (F (χ.symm z) ![chartFrame a z i, chartFrame a z j]) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG a χ T U x F hF K O hK hKU hO hOK
  obtain ⟨r,hr,hconn,hcartan⟩ :=
    the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
  obtain ⟨h,k,Fref,href,hcurv,hrows⟩ :=
    the_original_completed_configuration_supplies_the_same_ordinary_weak_rows_for_every_smooth_reference
      S hG a x F hF
  obtain ⟨hweak,hfour⟩ := hrows r hr K O hK hKU hO hOK
  refine ⟨_, _, hweak, hfour, ?_⟩
  have htransfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK (fun _ hz => (hKU hz).1)).1
  unfold ASDClosedGraph.WeakCurvatureIdentity at hcurv
  have hchart := htransfer _ hcurv
  filter_upwards [ae_restrict_mem hK.measurableSet, hchart] with z hz hpoint
  have hu := hKU hz
  exact the_actual_ordinary_weak_partials_preserve_the_original_curvature_row_in_the_given_frame
    S a h k r Fref F z hu (hconn z hu) (hcartan Fref href z hu) hpoint

end KnotHolonomy.ProofExecution20261113.OriginalCompletedWeakCurvatureHasItsActualOrdinaryCriticalRows
