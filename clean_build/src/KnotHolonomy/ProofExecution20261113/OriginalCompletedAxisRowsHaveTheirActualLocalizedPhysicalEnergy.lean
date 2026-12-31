import KnotHolonomy.ProofExecution20261113.OriginalOffAxisNativeRowHasItsExactPhysicalHalfEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoverDensityTransfersItsActualOffAxisEnergy
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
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
open KnotHolonomy.ProofExecution20261113.OriginalOffAxisNativeRowHasItsExactPhysicalHalfEnergy
open KnotHolonomy.ProofExecution20261113.OriginalPositiveCoverDensityTransfersItsActualOffAxisEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedAxisRowsHaveTheirActualLocalizedPhysicalEnergy

universe u

private theorem half_read {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Y}
    (f : Lp E 2 μ) (g : Y → E) (hf : (fun p => f p) =ᵐ[μ] g) (W : Set Y) :
    Integrable (fun p => ‖g p‖ ^ 2 / 2) μ ∧
    (∫ p in W, ‖g p‖ ^ 2 / 2 ∂μ) = (∫ p in W, ‖f p‖ ^ 2 / 2 ∂μ) ∧
    (∫ p, ‖g p‖ ^ 2 / 2 ∂μ) = ‖f‖ ^ 2 / 2 := by
  have hg : MemLp g 2 μ := MemLp.ae_eq hf (Lp.memLp f)
  refine ⟨((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).div_const 2, ?_, ?_⟩
  · apply integral_congr_ae
    exact (ae_restrict_of_ae hf).mono fun p hp =>
      congrArg (fun v : E => ‖v‖ ^ 2 / 2) hp.symm
  · rw [integral_div, read_integral_sq f g hf]

theorem the_original_completed_axis_rows_have_their_actual_local_and_global_physical_energy_bounds :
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
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
      let gram := CovariantSobolev.metricGram gC
      ASDGeometry.normalProjection c = 0 → 0 < ν → 0 < R → R < Real.pi →
      Metric.closedBall c R ⊆ U →
      ∀ (K₀ O : Set (Model 4)), IsCompact K₀ → K₀ ⊆ Metric.ball c R → IsOpen O → O ⊆ K₀ →
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm E) (f : Lp ActualReadVector 2 S.measure),
        sameNativeWeakCurvature S x F →
        ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
        ∃ (A : Fin 4 → Model 4 → V) (D : Fin 4 → Fin 4 → Model 4 → V),
          let μ₀ := (volume : Measure (Model 4)).restrict K₀
          let W : Set (ASDGeometry.Complement G) :=
            {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
          let raw := nativeObservedEnergyDensity gram A D
          OriginalNativeAffineWeakRows K₀ O A D ∧
          (∀ i, MemLp (A i) 4 μ₀) ∧ (∀ i j, MemLp (D i j) 2 μ₀) ∧
          (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
            let y : U₀ := ⟨z,hz⟩
            let q := ASDAdjoint.coverPoint ν C.chart y
            curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
              C.fiberIsometry y (F q ![ASDAdjoint.coverTangent ν C.chart y (e i),
                ASDAdjoint.coverTangent ν C.chart y (e j)])) ∧
          IntegrableOn raw K₀ (volume : Measure (Model 4)) ∧
          (∫ z in K₀, raw z) ≤ (ν : ℝ) * (∫ q in W, ‖f q‖ ^ 2 / 2 ∂S.measure) ∧
          (∫ z in K₀, raw z) ≤ (ν : ℝ) * (‖f‖ ^ 2 / 2) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro e hG s R C c U U₀ α B gC gram hc hν hR hπ hU K₀ O hK hKΩ hO hOK x F f hx hf
  obtain ⟨a,da,_Fref,BC,L,_,_,_,_,_,_,_,hweak,hA,hD,hrow,hi,_⟩ :=
    the_same_original_completed_configuration_supplies_its_actual_centered_cover_weak_rows
      S hG x F hx s c R hc hR hU K₀ O O (fun _ => 1) hK hKΩ hO hOK
      (Subset.refl O) continuous_const (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl)
  let Γ := originalCoverChristoffelLinear gC
  let r := fun (i : Fin 4) (z : Model 4) => L (BC z (e i))
  let h := originalActualOffAxisCoverTensor E J C 1 a
  let k := originalActualOffAxisCoverTensor E J C 2 da
  let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
  let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
    fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
      ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
  refine ⟨A, D, hweak, hA, hD, hrow, hi, ?_⟩
  let P := ASDGeometry.Complement G
  let W : Set P := {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
  let Ω := Metric.ball c R
  let ρ := actualNormalizedCoverDensity ν B α
  let η := ((volume : Measure (Model 4)).restrict Ω).withDensity (fun z => ENNReal.ofReal (ρ z))
  let p : U₀ → P := ASDAdjoint.coverPoint ν C.chart
  let raw := nativeObservedEnergyDensity gram A D
  let energy : P → ℝ := fun y => ‖readOriginalFullCurvature S F y‖ ^ 2 / 2
  obtain ⟨_,hρ,hpos,_,q,hq,hmap,hagree⟩ :=
    the_same_original_centered_cover_ball_has_its_actual_full_physical_packet S hG s c R hc hR hU
  have hqoff : ∀ᵐ z ∂η, ∃ hz : z ∈ U₀, q z = p ⟨z,hz⟩ := by
    filter_upwards [hagree] with z hz
    obtain ⟨hz,_,he⟩ := hz
    exact ⟨hz,he⟩
  have hraw : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀,
      ∃ hz : z ∈ U₀, raw z = (ν : ℝ) * ρ z * energy (p ⟨z,hz⟩) := by
    filter_upwards [hrow] with z hz
    obtain ⟨hz,hpair⟩ := hz
    exact ⟨hz, the_original_off_axis_curvature_row_has_its_exact_physical_half_energy
      S hG s R hν hR hπ hU F A D ⟨z,hz⟩ hpair⟩
  obtain ⟨hint,hlocal,hfull⟩ := half_read f (readOriginalFullCurvature S F) hf W
  have hnonneg (y : P) : 0 ≤ energy y :=
    div_nonneg (sq_nonneg _) (by norm_num)
  obtain ⟨_,hwin,hglob,_⟩ :=
    the_original_positive_cover_transfers_its_actual_off_axis_energy
      S.measure volume W Ω K₀ U₀ p ρ energy raw ν hKΩ hK.measurableSet
      hρ.continuous.measurable hpos hint hnonneg ⟨q,hq,hmap,hqoff⟩ hraw
  exact ⟨hwin.trans_eq (congrArg (fun t : ℝ => (ν : ℝ) * t) hlocal),
    hglob.trans_eq (congrArg (fun t : ℝ => (ν : ℝ) * t) hfull)⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompletedAxisRowsHaveTheirActualLocalizedPhysicalEnergy
