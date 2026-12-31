import KnotHolonomy.ProofExecution20261113.OriginalNativeCoverRowsIntertwineTheirActualDeckActions
import KnotHolonomy.ProofExecution20261113.OriginalCompletedAxisRowsHaveTheirActualLocalizedPhysicalEnergy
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
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1200000
set_option maxRecDepth 18000
open KnotHolonomy.ProofExecution20261113.OriginalNativeCoverRowsIntertwineTheirActualDeckActions
open KnotHolonomy.ProofExecution20261113.OriginalCompletedAxisRowsHaveTheirActualLocalizedPhysicalEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedCoverRowsKeepTheirActualReferenceAndDeckSymmetry

universe u

theorem the_same_completed_cover_rows_retain_their_physical_representatives_energy_and_integer_deck_symmetry :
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
        ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
          (Fref : ASDClosedGraph.TwoForm E)
          (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
          (L : (V →L[ℝ] V) →L[ℝ] V),
          let Γ := originalCoverChristoffelLinear gC
          let r := fun i z => L (BC z (e i))
          let h := originalActualOffAxisCoverTensor E J C 1 a
          let k := originalActualOffAxisCoverTensor E J C 2 da
          let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
          let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
            fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
              ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
          let μ₀ := (volume : Measure (Model 4)).restrict K₀
          let W : Set (ASDGeometry.Complement G) :=
            {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
          let raw := nativeObservedEnergyDensity gram A D
          ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a ∧
          CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis a da ∧
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
          ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref F ∧
          ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
          Function.LeftInverse L originalModelCommutatorBilinear ∧
          (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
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
          (∫ z in K₀, raw z) ≤ (ν : ℝ) * (‖f‖ ^ 2 / 2) ∧
          ∀ m : ℤ, MapsTo (integerDeck ν m) O (Metric.ball c R) → ∀ i : Fin 4,
            A i =ᵐ[(volume : Measure (Model 4)).restrict O] fun z =>
              ∑ j, integerRotationEntry ν m j i • actualAd (integerLift ν C.ell m)⁻¹ (A j (integerDeck ν m z)) := by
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
  obtain ⟨a,da,Fref,BC,L,ha,hda,href,hid,hBC,hL,hr,hweak,hA,hD,hrow,hi,_⟩ :=
    the_same_original_completed_configuration_supplies_its_actual_centered_cover_weak_rows
      S hG x F hx s c R hc hR hU K₀ O O (fun _ => 1) hK hKΩ hO hOK
      (Subset.refl O) continuous_const (fun _ _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => rfl)
  let Γ := originalCoverChristoffelLinear gC
  let r := fun (i : Fin 4) (z : Model 4) => L (BC z (e i))
  let h := originalActualOffAxisCoverTensor E J C 1 a
  let k := originalActualOffAxisCoverTensor E J C 2 da
  let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
  let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
    fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
      ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
  let μ₀ := (volume : Measure (Model 4)).restrict K₀
  refine ⟨a,da,Fref,BC,L,ha,hda,href,hid,hBC,hL,hr,hweak,hA,hD,hrow,hi,?_⟩
  obtain ⟨A',D',_,_,_,hrow',_,hlocal,hfull⟩ :=
    the_original_completed_axis_rows_have_their_actual_local_and_global_physical_energy_bounds
      S hG s R hc hν hR hπ hU K₀ O hK hKΩ hO hOK x F f hx hf
  have hdensity :
      nativeObservedEnergyDensity gram A D =ᵐ[μ₀] nativeObservedEnergyDensity gram A' D' := by
    filter_upwards [hrow,hrow'] with z hz hz'
    obtain ⟨_,hpair⟩ := hz
    obtain ⟨_,hpair'⟩ := hz'
    have eq : curvatureRow (fun i => A i z) (fun i j => D i j z) =
        curvatureRow (fun i => A' i z) (fun i j => D' i j z) := by
      funext i j
      exact (hpair i j).trans (hpair' i j).symm
    unfold nativeObservedEnergyDensity
    rw [eq]
  have hint : (∫ z in K₀, nativeObservedEnergyDensity gram A D z) =
      ∫ z in K₀, nativeObservedEnergyDensity gram A' D' z :=
    integral_congr_ae hdensity
  refine ⟨hint.le.trans hlocal,hint.le.trans hfull,?_⟩
  intro m hmaps i
  have hoff : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O, z ∈ U₀ := by
    have offK : ∀ᵐ z ∂μ₀, z ∈ U₀ := by
      filter_upwards [hrow] with z hz
      exact hz.choose
    exact ae_mono (Measure.restrict_mono hOK (le_refl _)) offK
  let read (y : ↥U₀) (j : Fin 4) :=
    L (BC y.val (e j)) + C.fiberIsometry y (a (ASDAdjoint.coverPoint ν C.chart y)
      ![ASDAdjoint.coverTangent ν C.chart y (e j)])
  have exactRead (y : ↥U₀) (j : Fin 4) : A j y.val = read y j := by
    have args : (fun l : Fin 1 => ASDAdjoint.coverTangent ν C.chart y (![e j] l)) =
        ![ASDAdjoint.coverTangent ν C.chart y (e j)] := by
      funext l
      have hl : l = 0 := Subsingleton.elim _ _
      subst l
      rfl
    have hv := original_actual_off_axis_cover_tensor_full_value E J C 1 a y ![e j]
    rw [args] at hv
    exact congrArg (fun X => L (BC y.val (e j)) + X) hv
  filter_upwards [hoff,ae_restrict_mem hO.measurableSet] with z hz hzO
  let y : ↥U₀ := ⟨z,hz⟩
  obtain ⟨w,hw,_,_,rows⟩ :=
    the_actual_cover_connection_and_its_native_rows_intertwine_each_integer_deck_action
      S s BC L hBC hL m y
  have hy : y.val ∈ Metric.ball c R := hKΩ (hOK hzO)
  have hwΩ : w.val ∈ Metric.ball c R := hw.symm ▸ hmaps hzO
  have row := rows (fun j => hr j y.val hy) (fun j => hr j w.val hwΩ) a i
  change A i y.val = ∑ j, integerRotationEntry ν m j i •
    actualAd (integerLift ν C.ell m)⁻¹ (A j (integerDeck ν m y.val))
  rw [← hw,exactRead]
  exact row.trans (Finset.sum_congr rfl (fun j _ =>
    congrArg (fun X => integerRotationEntry ν m j i • actualAd (integerLift ν C.ell m)⁻¹ X)
      (exactRead w j).symm))

end KnotHolonomy.ProofExecution20261113.OriginalCompletedCoverRowsKeepTheirActualReferenceAndDeckSymmetry
