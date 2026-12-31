import Lean
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  OriginalASDDataToCoulombQuotient
  OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open Set Function MeasureTheory Filter Manifold Bundle ContinuousLinearMap
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 8192
universe u

open private axisBasis tensorLower_on_basis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
open private actual_split_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
open private memLp_native_cover_evaluate memLp_apply_bounded_chart_operator memLp_multiply_bounded_chart_scalar integrable_restricted_scalar_test weak_pair_rows_are_same_vector_test_on_compact actual_pair_integrable native_frame_pairing_to_same_flat_axis_with_basis smooth_compact_native_slot_memLp actual_recovered_smooth_row_scalar_weak flat_of_same_positive_ball_density from
  KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport


open private actual_original_bracket_swap actual_metric_christoffel_lower_indices from
  KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
open private cover_curvature_action_is_adjoint_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private cover_bracket from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients


def ExpectedB2839SameNativeWeakCoreCertificate : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let J := S.adjoint;
    let V := ASDAdjoint.AdjointModel;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let R₀ := S.reference.val.val;
    let D₀ := S.nativeAdjoint;
    let e := S4StereographicMetric.basis;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference D₀ S.order x F →
      ∀ (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let Ω := Metric.ball c R;
        let α := S.metricData.normalConnections s;
        let B := S.metricData.surfaceMetrics s;
        let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s);
        let gram := CovariantSobolev.metricGram gC;
        let Γ := originalCoverChristoffelLinear gC;
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ U →
        ∀ (K₀ Oweak Uplateau : Set (Model 4)) (θ : Model 4 → ℝ),
          IsCompact K₀ → K₀ ⊆ Ω → IsOpen Oweak → Oweak ⊆ K₀ → Uplateau ⊆ Oweak →
          Continuous θ → (∀ z ∈ K₀, 0 ≤ θ z ∧ θ z ≤ 1) →
          (∀ z ∈ Uplateau, θ z = 1) →
          let μ₀ := (volume : Measure (Model 4)).restrict K₀;
          ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
            (Fref : ASDClosedGraph.TwoForm E)
            (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
            (L : (V →L[ℝ] V) →L[ℝ] V),
            let ad := originalModelCommutatorBilinear;
            let r := fun i z => L (BC z (e i));
            let h := originalActualOffAxisCoverTensor E J C 1 a;
            let k := originalActualOffAxisCoverTensor E J C 2 da;
            let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i];
            let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
              fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l];
            let raw := nativeObservedEnergyDensity gram A D;
            let cutoff := nativeCutoffEnergyDensity K₀ θ gram A D;
            ASDDomains.PhysicalRealization E J S.atlas g μ R₀ D₀ 1 (S.order-1) (fun _ => 1) x a ∧
            CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis a da ∧
            ASDClosedGraph.CurvatureRepresents E R₀ Fref ∧
            ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ∧
            ASDAdjoint.CoverConnectionCondition E C J R₀ D₀ BC ∧ Function.LeftInverse L ad ∧
            (∀ z ∈ U, ∀ w : Model 4, ad (L (BC z w)) = BC z w) ∧
            OriginalNativeAffineWeakRows K₀ Oweak A D ∧
            (∀ i, MemLp (A i) 4 μ₀) ∧ (∀ i j, MemLp (D i j) 2 μ₀)


theorem the_same_completed_configuration_supplies_its_actual_native_flat_weak_core :
    ExpectedB2839SameNativeWeakCoreCertificate := by
  classical
  intro Knot disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  intro E J V
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ R₀ D₀ e hG x F hRep s c R C U U₀ Ω α B gC gram Γ hc hR hClosed
    K₀ Oweak Uplateau θ hK hKΩ hO hOK hPlateau hθ hθbounds hθone μ₀
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let m := S.order-1
  have hm : 0 < m := by
    dsimp [m]
    have hh := hG.order_admissible
    omega
  obtain ⟨Tn,Fref,ha,hRef,hFact,hStep,hLocal,hNative⟩ :=
    ActualOrderedWitnessSupport.the_same_original_completed_configuration_has_its_ordered_weak_cover_input
      S hG x F hRep
  let a : ASDAdjoint.CovariantTensor E 1 := Tn 0
  let da : ASDAdjoint.CovariantTensor E 2 := Tn 1
  have hda : CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis
      a da := hStep 0 hm
  obtain ⟨BC,hBC⟩ := hG.coverConnection s
  obtain ⟨L,hLeft,hSkew⟩ :=
    ReferenceSupport.the_actual_skew_cover_operator_recovers_its_unique_adjoint_coefficient
  have hRec (z : Model 4) (hz : z ∈ U) (v : Model 4) :
      originalModelCommutatorBilinear (L (BC z v)) = BC z v :=
    hSkew _ (hBC.2.1 z hz v)
  have hΩU : Ω ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  let ρ := actualNormalizedCoverDensity ν B α
  let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
    (fun z => ENNReal.ofReal (ρ z))
  let W : Set P := {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
  obtain ⟨hOff,hρ,hρPos,hW,q,hq,hqMap,hqA⟩ :=
    MeasureSupport.the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
      S hG s c R hc hR hClosed
  have hGMetric (z : U₀) (v w : Model 4) :
      gC.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w) :=
    (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z v w).symm
  have hν : 0 < ν := C.positive_order
  have hL4 := CriticalOriginalSupport.the_same_actual_unweighted_completed_configuration_read_has_its_l4 S hG x a ha
  obtain ⟨hFLp,hWeakCover⟩ :=
    OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover.the_same_physical_weak_adjoint_jets_have_their_actual_cover_tests_and_l2
      S hν hG s gC hGMetric BC hBC c R hClosed ρ hρ hρPos
      q W hq.aemeasurable hqMap hqA 1 1 Tn
      (fun k hk => hStep k (hk.trans_le (Nat.succ_le_of_lt hm)))
      (fun k hk => hLocal k (hk.trans (Nat.succ_le_of_lt hm)))
      (fun k hk => hNative k (hk.trans (Nat.succ_le_of_lt hm)))
  let aCover := originalActualOffAxisCoverTensor E J C 1 a
  let daCover := originalActualOffAxisCoverTensor E J C 2 da
  let readA := CovariantWeakSobolev.weightedTensor V g ASDDomains.coefficientBasis (fun _ => 1) a
  have hValue (z : U₀) (v : Fin 1 → Model 4) :=
    original_actual_off_axis_cover_tensor_full_value E J C 1 a z v
  obtain ⟨N,hN,hBound⟩ :=
    original_cover_tensor_norm_le_original_CFC_on_compact E J C g gC hGMetric 1
      (Module.finrank ℝ V) ASDDomains.coefficientBasis (Metric.closedBall c R) (isCompact_closedBall c R)
  have hL4map : MemLp readA 4 (Measure.map q μρ) := by
    rw [hqMap]
    exact hL4.mono_measure Measure.restrict_le_self
  have hL4pull : MemLp (readA ∘ q) 4 μρ :=
    (memLp_map_measure_iff hL4map.aestronglyMeasurable hq.aemeasurable).mp hL4map
  have hDom : ∀ᵐ z ∂μρ, ‖aCover z‖ ≤ N * ‖(readA ∘ q) z‖ := by
    filter_upwards [hqA] with z hz
    obtain ⟨ho,hzK,hzq⟩ := hz
    have hh := hBound a aCover hValue ⟨z,ho⟩ hzK
    rw [← hzq] at hh
    have he : readA (q z) = CFCMetricReadout.originalTensorReadout V g (q z)
        ASDDomains.coefficientBasis (a (q z)) := by
      ext j
      simp [readA,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value]
    rwa [← he] at hh
  have hACover2 : MemLp aCover 2 μρ := hFLp 0 (by omega)
  have hDaCover2 : MemLp daCover 2 μρ := hFLp 1 (by omega)
  have hACover4 : MemLp aCover 4 μρ :=
    MemLp.of_le_mul (f := aCover) (g := readA ∘ q) (c := N) hL4pull
      hACover2.aestronglyMeasurable hDom
  obtain ⟨M,hM,hFlatLe⟩ :=
    flat_of_same_positive_ball_density c R hR ρ hρ.continuous.continuousOn
      (fun z _ => hρPos z)
  have hFlatAC : (volume.restrict Ω : Measure (Model 4)) ≪ μρ :=
    Measure.absolutelyContinuous_of_le_smul hFlatLe
  have h4flat : MemLp aCover 4 (volume.restrict Ω) :=
    hACover4.of_measure_le_smul hM hFlatLe

  let h : Fin 4 → Model 4 → V := fun j z => aCover z ![e j]
  let b : Fin 4 → Fin 4 → Model 4 → V := fun i j z => daCover z ![e i,e j]
  let gcCoeff (i j l : Fin 4) (z : Model 4) : ℝ := (Γ z (e i) (e j)).ofLp l
  let corr (i j : Fin 4) (z : Model 4) : V :=
    BC z (e i) (h j z) - ∑ l : Fin 4, gcCoeff i j l z • h l z
  let diff (i j : Fin 4) (z : Model 4) : V := b i j z - corr i j z
  let r (j : Fin 4) (z : Model 4) : V := L (BC z (e j))
  let A (j : Fin 4) (z : Model 4) : V := r j z + h j z
  let D (i j : Fin 4) (z : Model 4) : V :=
    fderiv ℝ (r j) z (e i) + b i j z - BC z (e i) (h j z) +
      ∑ l : Fin 4, gcCoeff i j l z • h l z
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hr (j : Fin 4) : ContDiffOn ℝ ∞ (r j) Ω :=
    L.contDiff.comp_contDiffOn ((hBC.1.mono hΩU).clm_apply contDiffOn_const)
  have hBCi (i : Fin 4) : ContinuousOn (fun z => BC z (e i)) (Metric.closedBall c R) :=
    ((hBC.1.mono hClosed).clm_apply contDiffOn_const).continuousOn
  have hΓ (i j l : Fin 4) : Continuous (gcCoeff i j l) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) l).continuous.comp
      (((original_cover_christoffel_linear_smooth gC).clm_apply contDiff_const).clm_apply
        contDiff_const).continuous
  have hρmem : ∀ᵐ z ∂μρ, z ∈ Metric.closedBall c R :=
    hqA.mono fun _ hz => hz.choose_spec.1
  have hh (j : Fin 4) : MemLp (h j) 2 μρ := memLp_native_cover_evaluate hACover2 ![e j]
  have hb (i j : Fin 4) : MemLp (b i j) 2 μρ := memLp_native_cover_evaluate hDaCover2 ![e i,e j]
  have hc (i j : Fin 4) : MemLp (corr i j) 2 μρ := by
    refine (memLp_apply_bounded_chart_operator (hh j) (isCompact_closedBall c R) (hBCi i) hρmem).sub ?_
    exact memLp_finsetSum _ fun l _ =>
      memLp_multiply_bounded_chart_scalar (hh l) (isCompact_closedBall c R)
        (hΓ i j l).continuousOn hρmem
  have hd (i j : Fin 4) : MemLp (diff i j) 2 μρ := (hb i j).sub (hc i j)
  have hWeakRows (j i : Fin 4) (v : Model 4 → V) (hv : ContDiff ℝ ∞ v)
      (hcpt : HasCompactSupport v) (hs : tsupport v ⊆ Ω ∩ U₀) :
      (∫ z, inner ℝ (diff i j z) (v z) ∂μρ) =
        -(∫ z, inner ℝ (h j z)
          (fderiv ℝ v z (e i) + (fderiv ℝ ρ z (e i) / ρ z) • v z) ∂μρ) := by
    have hbasis : (EuclideanSpace.basisFun (Fin 4) ℝ : Fin 4 → Model 4) = e := by
      funext k
      change (EuclideanSpace.basisFun (Fin 4) ℝ) k = EuclideanSpace.single k (1 : ℝ)
      exact EuclideanSpace.basisFun_apply (Fin 4) ℝ k
    have hAxisFun : (axisBasis : Fin 4 → Model 4) = e := by
      exact hbasis
    have hSlots1 (j : Fin 4) : ((e ∘ (fun _ : Fin 1 => j)) : Fin 1 → Model 4) = ![e j] := by
      funext z
      fin_cases z <;> rfl
    have hSlots2 (i j : Fin 4) : ((e ∘ Fin.cons i (fun _ : Fin 1 => j)) : Fin 2 → Model 4) =
        ![e i, e j] := by
      funext z
      fin_cases z <;> rfl
    have hUpd (k : Fin 4) :
        (e ∘ Function.update (fun _ : Fin 1 => j) 0 k) = ![e k] := by
      funext l
      fin_cases l
      simp [Function.comp_apply]
    have hLower (z : Model 4) :
        originalCoverTensorLower 1 (BC z) (Γ z) (aCover z) (e i)
          (e ∘ (fun _ : Fin 1 => j)) = corr i j z := by
      change _ = BC z (e i) (aCover z ![e j]) -
        ∑ k : Fin 4, (Γ z (e i) (e j)).ofLp k • aCover z ![e k]
      simpa only [hAxisFun, Fin.sum_univ_one, hSlots1, hUpd] using
        tensorLower_on_basis (r := 1) BC Γ z i (fun _ : Fin 1 => j) (aCover z)
    have hNativeTest := hWeakCover 0 (by decide) i (fun _ : Fin 1 => j) v hv hcpt hs
    change (∫ z, inner ℝ (daCover z
      (EuclideanSpace.basisFun (Fin 4) ℝ ∘ Fin.cons i (fun _ : Fin 1 => j))) (v z) ∂μρ) =
        -(∫ z, inner ℝ (aCover z (EuclideanSpace.basisFun (Fin 4) ℝ ∘ (fun _ : Fin 1 => j)))
          (fderiv ℝ v z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
            (fderiv ℝ ρ z (EuclideanSpace.basisFun (Fin 4) ℝ i) / ρ z) • v z) ∂μρ) +
        (∫ z, inner ℝ (originalCoverTensorLower 1 (BC z) (Γ z) (aCover z)
          (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (EuclideanSpace.basisFun (Fin 4) ℝ ∘ (fun _ : Fin 1 => j))) (v z) ∂μρ) at hNativeTest
    have hρK : IntegrableOn ρ (Metric.closedBall c R) (volume : Measure (Model 4)) :=
      hρ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c R)
    have hρΩ : Integrable ρ ((volume : Measure (Model 4)).restrict Ω) :=
      hρK.mono_set Metric.ball_subset_closedBall
    letI : IsFiniteMeasure μρ := MeasureTheory.isFiniteMeasure_withDensity_ofReal hρΩ.hasFiniteIntegral
    have hvLp : MemLp v 2 μρ := hv.continuous.memLp_of_hasCompactSupport hcpt
    simp only [hbasis,hSlots2] at hNativeTest
    have hLowerInt :
        (∫ z, inner ℝ (originalCoverTensorLower 1 (BC z) (Γ z) (aCover z)
          (e i) (e ∘ (fun _ : Fin 1 => j))) (v z) ∂μρ) =
        ∫ z, inner ℝ (corr i j z) (v z) ∂μρ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        congrArg (fun u : V => inner ℝ u (v z)) (hLower z)
    rw [hLowerInt] at hNativeTest
    simp only [hSlots1] at hNativeTest
    change (∫ z, inner ℝ (b i j z) (v z) ∂μρ) =
        -(∫ z, inner ℝ (h j z)
          (fderiv ℝ v z (e i) + (fderiv ℝ ρ z (e i) / ρ z) • v z) ∂μρ) +
        (∫ z, inner ℝ (corr i j z) (v z) ∂μρ) at hNativeTest
    simp only [diff,inner_sub_left,integral_sub (actual_pair_integrable (hb i j) hvLp)
      (actual_pair_integrable (hc i j) hvLp)]
    rw [hNativeTest]
    abel
  have hSplit (z : Model 4) (hz : z ∈ Ω ∧
      (WithLp.ofLp (originalActualComplexNormalSplit z)).2 ≠ 0) : z ∈ Ω ∩ U₀ := by
    refine ⟨hz.1,?_⟩
    have hOffExact : U₀ = U \ {d : Model 4 | ASDGeometry.normalProjection d = 0} := hOff
    rw [hOffExact]
    refine ⟨hΩU hz.1,?_⟩
    intro hn
    apply hz.2
    have : z ∈ {x : Model 4 | ASDGeometry.normalProjection x = 0} := hn
    rw [← actual_split_axis] at this
    exact this
  have hOrd (j i : Fin 4) (v : Model 4 → V) (hv : ContDiff ℝ ∞ v)
      (hcpt : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
      (∫ z, inner ℝ (diff i j z) (v z) ∂(volume.restrict Ω)) =
        -(∫ z, inner ℝ (h j z) (fderiv ℝ v z (e i)) ∂(volume.restrict Ω)) :=
    native_frame_pairing_to_same_flat_axis_with_basis originalActualComplexNormalSplit c R hR
      ρ hρ hρPos (h j) (fun i => diff i j) (hh j) (fun i => hd i j)
      (fun i v hv hc hs => hWeakRows j i v hv hc (hs.trans fun z hz => hSplit z hz)) i v hv hcpt hs
  have hMeasure : μ₀ ≤ (volume : Measure (Model 4)).restrict Ω :=
    Measure.restrict_mono hKΩ le_rfl
  have hPhysical (j : Fin 4) : MemLp (h j) 2 μ₀ :=
    ((hh j).of_measure_le_smul hM hFlatLe).mono_measure hMeasure
  have hPhysicalD (i j : Fin 4) : MemLp (diff i j) 2 μ₀ :=
    ((hd i j).of_measure_le_smul hM hFlatLe).mono_measure hMeasure
  have hRefL (p : ℝ≥0∞) (j : Fin 4) : MemLp (r j) p μ₀ :=
    smooth_compact_native_slot_memLp p hK ((hr j).continuousOn.mono hKΩ)
  have hDerivative (i j : Fin 4) : ContinuousOn (fun z => fderiv ℝ (r j) z (e i)) Ω := by
    exact ((hr j).continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hRefD (i j : Fin 4) : MemLp (fun z => fderiv ℝ (r j) z (e i)) 2 μ₀ :=
    smooth_compact_native_slot_memLp 2 hK ((hDerivative i j).mono hKΩ)
  have hDval (i j : Fin 4) (z : Model 4) : D i j z = fderiv ℝ (r j) z (e i) + diff i j z := by
    unfold D diff corr
    abel
  have hA4 (j : Fin 4) : MemLp (A j) 4 μ₀ := by
    exact (hRefL 4 j).add ((memLp_native_cover_evaluate h4flat ![e j]).mono_measure hMeasure)
  have hD2 (i j : Fin 4) : MemLp (D i j) 2 μ₀ := by
    have hfun : D i j = (fun z => fderiv ℝ (r j) z (e i) + diff i j z) :=
      funext (hDval i j)
    rw [hfun]
    exact (hRefD i j).add (hPhysicalD i j)
  have hWeakActual : OriginalNativeAffineWeakRows K₀ Oweak A D := by
    refine ⟨fun j => (hRefL 2 j).add (hPhysical j), hD2, ?_⟩
    intro φ hφ hcpt hSupp i j
    let δ := fun z => fderiv ℝ φ z (e i)
    have hδ : Continuous δ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsK : tsupport φ ⊆ K₀ := hSupp.trans hOK
    have htK : tsupport δ ⊆ K₀ :=
      (tsupport_fderiv_apply_subset ℝ (e i)).trans hsK
    have hSmooth := actual_recovered_smooth_row_scalar_weak hΩ (hr j) (e i) φ hφ hcpt (hsK.trans hKΩ)
    have hW := weak_pair_rows_are_same_vector_test_on_compact hK hOK hKΩ (hPhysical j)
      (hPhysicalD i j) i (hOrd j i) φ hφ hcpt hSupp
    have hEqμ (u : Model 4 → ℝ) (g : Model 4 → V) (hs : tsupport u ⊆ K₀) :
        (∫ z, u z • g z ∂μ₀) = ∫ z, u z • g z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h),zero_smul]
    have hSmooth' : (∫ z, φ z • fderiv ℝ (r j) z (e i) ∂μ₀) =
        -(∫ z, δ z • r j z ∂μ₀) := by
      rw [hEqμ φ _ hsK,hEqμ δ _ htK]
      exact hSmooth
    change (∫ z, φ z • D i j z ∂μ₀) = -(∫ z, δ z • A j z ∂μ₀)
    simp only [hDval,A,smul_add]
    rw [integral_add (integrable_restricted_scalar_test hK (hRefD i j) hφ.continuous)
      (integrable_restricted_scalar_test hK (hPhysicalD i j) hφ.continuous),
      integral_add (integrable_restricted_scalar_test hK (hRefL 2 j) hδ)
      (integrable_restricted_scalar_test hK (hPhysical j) hδ), hSmooth',hW]
    abel

  exact ⟨a,da,Fref,BC,L,ha,hda,hRef,hFact,hBC,hLeft,hRec,hWeakActual,hA4,hD2⟩


def ExpectedB2839SameNativeIntrinsicCurvatureCertificate : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let J := S.adjoint;
    let V := ASDAdjoint.AdjointModel;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let R₀ := S.reference.val.val;
    let D₀ := S.nativeAdjoint;
    let e := S4StereographicMetric.basis;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference D₀ S.order x F →
      ∀ (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let Ω := Metric.ball c R;
        let α := S.metricData.normalConnections s;
        let B := S.metricData.surfaceMetrics s;
        let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s);
        let gram := CovariantSobolev.metricGram gC;
        let Γ := originalCoverChristoffelLinear gC;
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ U →
        ∀ (K₀ Oweak Uplateau : Set (Model 4)) (θ : Model 4 → ℝ),
          IsCompact K₀ → K₀ ⊆ Ω → IsOpen Oweak → Oweak ⊆ K₀ → Uplateau ⊆ Oweak →
          Continuous θ → (∀ z ∈ K₀, 0 ≤ θ z ∧ θ z ≤ 1) →
          (∀ z ∈ Uplateau, θ z = 1) →
          let μ₀ := (volume : Measure (Model 4)).restrict K₀;
          ∀ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
            (Fref : ASDClosedGraph.TwoForm E)
            (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
            (L : (V →L[ℝ] V) →L[ℝ] V),
            let ad := originalModelCommutatorBilinear;
            let r := fun i z => L (BC z (e i));
            let h := originalActualOffAxisCoverTensor E J C 1 a;
            let k := originalActualOffAxisCoverTensor E J C 2 da;
            let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i];
            let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
              fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l];
            ASDClosedGraph.CurvatureRepresents E R₀ Fref →
            ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F →
            ASDAdjoint.CoverConnectionCondition E C J R₀ D₀ BC →
            Function.LeftInverse L ad →
            (∀ z ∈ U, ∀ w : Model 4, ad (L (BC z w)) = BC z w) →
            (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
              let y : U₀ := ⟨z,hz⟩;
              let q := ASDAdjoint.coverPoint ν C.chart y;
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
                C.fiberIsometry y (F q ![ASDAdjoint.coverTangent ν C.chart y (e i),
                  ASDAdjoint.coverTangent ν C.chart y (e j)]))


theorem the_same_original_native_coefficient_rows_read_the_actual_intrinsic_curvature :
    ExpectedB2839SameNativeIntrinsicCurvatureCertificate := by
  classical
  intro Knot disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  intro E J V
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ R₀ D₀ e hG x F hRep s c R C U U₀ Ω α B gC gram Γ hc hR hClosed
    K₀ Oweak Uplateau θ hK hKΩ hO hOK hPlateau hθ hθbounds hθone μ₀
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro a da Fref BC L
  intro ad r aCover daCover A D hRef hFact hBC hLeft hRec
  have hΩU : Ω ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  let ρ := actualNormalizedCoverDensity ν B α
  let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
    (fun z => ENNReal.ofReal (ρ z))
  let W : Set P := {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
  obtain ⟨hOff,hρ,hρPos,hW,q,hq,hqMap,hqA⟩ :=
    MeasureSupport.the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
      S hG s c R hc hR hClosed
  have hGMetric (z : U₀) (v w : Model 4) :
      gC.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w) :=
    (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z v w).symm
  obtain ⟨M,hM,hFlatLe⟩ :=
    flat_of_same_positive_ball_density c R hR ρ hρ.continuous.continuousOn
      (fun z _ => hρPos z)
  have hFlatAC : (volume.restrict Ω : Measure (Model 4)) ≪ μρ :=
    Measure.absolutelyContinuous_of_le_smul hFlatLe
  let h : Fin 4 → Model 4 → V := fun j z => aCover z ![e j]
  let b : Fin 4 → Fin 4 → Model 4 → V := fun i j z => daCover z ![e i,e j]
  let gcCoeff (i j l : Fin 4) (z : Model 4) : ℝ := (Γ z (e i) (e j)).ofLp l
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hMeasure : μ₀ ≤ (volume : Measure (Model 4)).restrict Ω :=
    Measure.restrict_mono hKΩ le_rfl
  have hμEvent : ∀ᵐ z ∂μρ, ∀ (u v : TangentSpace (𝓡 4) (q z)) (y : E.Fiber (q z)),
      ASDAdjoint.AdjointFiber.toEnd _ (F (q z) ![u,v]) y =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref (q z) ![u,v]) y +
        ASDAdjoint.AdjointFiber.toEnd _ (da (q z) ![u,v] - da (q z) ![v,u]) y +
        ASDAdjoint.AdjointFiber.toEnd _ (a (q z) ![u])
          (ASDAdjoint.AdjointFiber.toEnd _ (a (q z) ![v]) y) -
        ASDAdjoint.AdjointFiber.toEnd _ (a (q z) ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (a (q z) ![u]) y) := by
    have hDominated : ((μ : Measure P).restrict W) ≪ (μ : Measure P) :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have hMap := hDominated.ae_le hFact
    rw [← hqMap] at hMap
    exact (ae_of_ae_map hq.aemeasurable) hMap
  have hPairActual : ∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
      let y : U₀ := ⟨z,hz⟩
      let p := ASDAdjoint.coverPoint ν C.chart y
      curvatureRow (fun n => A n z) (fun i j => D i j z) i j =
        C.fiberIsometry y (F p ![ASDAdjoint.coverTangent ν C.chart y (e i),
          ASDAdjoint.coverTangent ν C.chart y (e j)]) := by
    have hAC : μ₀ ≪ μρ := (Measure.absolutelyContinuous_of_le hMeasure).trans hFlatAC
    filter_upwards [hAC.ae_le hqA, hAC.ae_le hμEvent,
        ae_restrict_mem hK.isClosed.measurableSet] with z hz hFz hzK
    obtain ⟨hOff,hzB,hqrep⟩ := hz
    refine ⟨hOff, ?_⟩
    intro i j y p
    let vi := ASDAdjoint.coverTangent ν C.chart y (e i)
    let vj := ASDAdjoint.coverTangent ν C.chart y (e j)
    let φ := C.fiberIsometry y
    let Fij := φ (Fref p ![vi,vj])
    have hRefRow : curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) i j = Fij := by
      apply hLeft.injective
      rw [ReferenceCartanSupport.the_recovered_actual_reference_rows_have_their_same_cartan_coefficient
        Ω hΩ BC (hBC.1.mono hΩU) L (fun z hz => hRec z (hΩU hz)) z (hKΩ hzK) i j]
      exact cover_curvature_action_is_adjoint_curvature E J g gC S.reference D₀ Fref hRef
        C BC hBC hGMetric y (e i) (e j)
    have hArgs1 (m : Fin 4) :
        (fun l : Fin 1 => ASDAdjoint.coverTangent ν C.chart y (![e m] l)) =
          ![ASDAdjoint.coverTangent ν C.chart y (e m)] := by
      funext l
      fin_cases l <;> rfl
    have hArgs2 (m n : Fin 4) :
        (fun l : Fin 2 => ASDAdjoint.coverTangent ν C.chart y (![e m,e n] l)) =
          ![ASDAdjoint.coverTangent ν C.chart y (e m),ASDAdjoint.coverTangent ν C.chart y (e n)] := by
      funext l
      fin_cases l <;> rfl
    have hi : h i z = φ (a p ![vi]) := by
      have hv := original_actual_off_axis_cover_tensor_full_value E J C 1 a y ![e i]
      rw [hArgs1 i] at hv
      exact hv
    have hj : h j z = φ (a p ![vj]) := by
      have hv := original_actual_off_axis_cover_tensor_full_value E J C 1 a y ![e j]
      rw [hArgs1 j] at hv
      exact hv
    have hij : b i j z = φ (da p ![vi,vj]) := by
      have hv := original_actual_off_axis_cover_tensor_full_value E J C 2 da y ![e i,e j]
      rw [hArgs2 i j] at hv
      exact hv
    have hji : b j i z = φ (da p ![vj,vi]) := by
      have hv := original_actual_off_axis_cover_tensor_full_value E J C 2 da y ![e j,e i]
      rw [hArgs2 j i] at hv
      exact hv
    have hCurvNative :
        F p ![vi,vj] = Fref p ![vi,vj] +
          (da p ![vi,vj] - da p ![vj,vi]) + originalAdjointCommutator (E.Fiber p)
            (a p ![vi]) (a p ![vj]) := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      have h := hFz
      have hqrep' : q z = p := hqrep
      rw [hqrep'] at h
      have hh := h vi vj t
      change ASDAdjoint.AdjointFiber.toEnd _ (F p ![vi,vj]) t = _
      refine hh.trans ?_
      change _ =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref p ![vi,vj]) t +
        ASDAdjoint.AdjointFiber.toEnd _ (da p ![vi,vj] - da p ![vj,vi]) t +
        ASDAdjoint.AdjointFiber.toEnd _ (originalAdjointCommutator (E.Fiber p)
           (a p ![vi]) (a p ![vj])) t
      change _ = ASDAdjoint.AdjointFiber.toEnd _ (Fref p ![vi,vj]) t +
        ASDAdjoint.AdjointFiber.toEnd _ (da p ![vi,vj] - da p ![vj,vi]) t +
          (ASDAdjoint.AdjointFiber.toEnd _ (a p ![vi])
            (ASDAdjoint.AdjointFiber.toEnd _ (a p ![vj]) t) -
           ASDAdjoint.AdjointFiber.toEnd _ (a p ![vj])
            (ASDAdjoint.AdjointFiber.toEnd _ (a p ![vi]) t))
      abel
    have hTarget : φ (F p ![vi,vj]) = Fij + (b i j z - b j i z) +
        originalModelCommutatorBilinear (h i z) (h j z) := by
      rw [hCurvNative,map_add,map_add,map_sub,cover_bracket, hi,hj,hij,hji]
    have hConnI : BC z (e i) = originalModelCommutatorBilinear (r i z) :=
      (hRec z (hΩU (hKΩ hzK)) (e i)).symm
    have hConnJ : BC z (e j) = originalModelCommutatorBilinear (r j z) :=
      (hRec z (hΩU (hKΩ hzK)) (e j)).symm
    have hGamma : (∑ l : Fin 4, gcCoeff i j l z • h l z) =
        ∑ l : Fin 4, gcCoeff j i l z • h l z := by
      exact congrArg (fun X : Model 4 => ∑ l : Fin 4, X.ofLp l • h l z)
        (actual_metric_christoffel_lower_indices gC z (e i) (e j))
    have hAValue (m : Fin 4) : A m z = r m z + h m z := rfl
    have hDValue (m n : Fin 4) :
        D m n z = fderiv ℝ (r n) z (e m) + b m n z - BC z (e m) (h n z) +
          ∑ l : Fin 4, gcCoeff m n l z • h l z := rfl
    calc
      _ = curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) i j +
          (b i j z - b j i z) + originalModelCommutatorBilinear (h i z) (h j z) := by
        simp only [curvatureRow,hAValue,hDValue,bracket,map_add,ContinuousLinearMap.add_apply,hConnI,hConnJ,hGamma]
        rw [actual_original_bracket_swap (h i z) (r j z)]
        abel
      _ = _ := by rw [hRefRow, ← hTarget]
  exact hPairActual



def ExpectedB2839ActualCenteredCoverWeakRowsNativeFrozenWholeLiteral : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let J := S.adjoint;
    let V := ASDAdjoint.AdjointModel;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let R₀ := S.reference.val.val;
    let D₀ := S.nativeAdjoint;
    let e := S4StereographicMetric.basis;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference D₀ S.order x F →
      ∀ (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let Ω := Metric.ball c R;
        let α := S.metricData.normalConnections s;
        let B := S.metricData.surfaceMetrics s;
        let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s);
        let gram := CovariantSobolev.metricGram gC;
        let Γ := originalCoverChristoffelLinear gC;
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ U →
        ∀ (K₀ Oweak Uplateau : Set (Model 4)) (θ : Model 4 → ℝ),
          IsCompact K₀ → K₀ ⊆ Ω → IsOpen Oweak → Oweak ⊆ K₀ → Uplateau ⊆ Oweak →
          Continuous θ → (∀ z ∈ K₀, 0 ≤ θ z ∧ θ z ≤ 1) →
          (∀ z ∈ Uplateau, θ z = 1) →
          let μ₀ := (volume : Measure (Model 4)).restrict K₀;
          ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
            (Fref : ASDClosedGraph.TwoForm E)
            (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
            (L : (V →L[ℝ] V) →L[ℝ] V),
            let ad := originalModelCommutatorBilinear;
            let r := fun i z => L (BC z (e i));
            let h := originalActualOffAxisCoverTensor E J C 1 a;
            let k := originalActualOffAxisCoverTensor E J C 2 da;
            let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i];
            let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
              fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l];
            let raw := nativeObservedEnergyDensity gram A D;
            let cutoff := nativeCutoffEnergyDensity K₀ θ gram A D;
            ASDDomains.PhysicalRealization E J S.atlas g μ R₀ D₀ 1 (S.order-1) (fun _ => 1) x a ∧
            CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis a da ∧
            ASDClosedGraph.CurvatureRepresents E R₀ Fref ∧
            ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ∧
            ASDAdjoint.CoverConnectionCondition E C J R₀ D₀ BC ∧ Function.LeftInverse L ad ∧
            (∀ i z, z ∈ Ω → ad (r i z) = BC z (e i)) ∧
            OriginalNativeAffineWeakRows K₀ Oweak A D ∧
            (∀ i, MemLp (A i) 4 μ₀) ∧ (∀ i j, MemLp (D i j) 2 μ₀) ∧
            (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
              let y : U₀ := ⟨z,hz⟩;
              let q := ASDAdjoint.coverPoint ν C.chart y;
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
                C.fiberIsometry y (F q ![ASDAdjoint.coverTangent ν C.chart y (e i),
                  ASDAdjoint.coverTangent ν C.chart y (e j)])) ∧
            IntegrableOn raw K₀ (volume : Measure (Model 4)) ∧
            Integrable cutoff (volume : Measure (Model 4)) ∧
            (∀ z, 0 ≤ cutoff z) ∧ (∀ z ∉ K₀, cutoff z = 0) ∧
            EqOn cutoff raw Uplateau ∧ (∫ z, cutoff z) ≤ (∫ z in K₀, raw z)
theorem the_same_original_completed_configuration_supplies_its_actual_centered_cover_weak_rows :
    ExpectedB2839ActualCenteredCoverWeakRowsNativeFrozenWholeLiteral := by
  classical
  intro Knot disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  intro E J V
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ R₀ D₀ e hG x F hRep s c R C U U₀ Ω α B gC gram Γ hc hR hClosed
    K₀ Oweak Uplateau θ hK hKΩ hO hOK hPlateau hθ hθbounds hθone μ₀
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E

  obtain ⟨a,da,Fref,BC,L,ha,hda,hRef,hFact,hBC,hLeft,hRec,hWeakActual,hA4,hD2⟩ :=
    the_same_completed_configuration_supplies_its_actual_native_flat_weak_core
      S hG x F hRep s c R hc hR hClosed K₀ Oweak Uplateau θ hK hKΩ hO hOK hPlateau hθ hθbounds hθone
  have hPairActual :=
    the_same_original_native_coefficient_rows_read_the_actual_intrinsic_curvature
      S hG x F hRep s c R hc hR hClosed K₀ Oweak Uplateau θ hK hKΩ hO hOK hPlateau hθ hθbounds hθone
      a da Fref BC L hRef hFact hBC hLeft hRec
  let r := fun (i : Fin 4) (z : Model 4) => L (BC z (e i))
  let aCover := originalActualOffAxisCoverTensor E J C 1 a
  let daCover := originalActualOffAxisCoverTensor E J C 2 da
  let A : Fin 4 → Model 4 → V := fun i z => r i z + aCover z ![e i]
  let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
    fderiv ℝ (r j) z (e i) + daCover z ![e i,e j] - BC z (e i) (aCover z ![e j]) +
      ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • aCover z ![e l]
  have hΩU : Ω ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hGram : ∀ i j, ContinuousOn (fun z => gram z i j) K₀ := by
    intro i j
    have h := original_cover_metric_pairing_smooth gC (e i) (e j)
    have he : (fun z => gram z i j) = (fun z => gC.tensor z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e j))) := by
      funext z
      have hm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
        (cover_gram_is_metric_gram gC z)
      exact hm.symm
    rw [he]
    exact h.continuous.continuousOn
  have hPosDef : ∀ z ∈ K₀, (gram z).PosDef :=
    fun z _ => CFCMetricReadout.metricGram_posDef gC z
  have hCut := OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
      K₀ Uplateau θ gram A D hK (hPlateau.trans hOK) hθ hθbounds hθone hGram hPosDef hA4 hD2
  exact ⟨a,da,Fref,BC,L,ha,hda,hRef,hFact,hBC,hLeft,
    fun i z hz => hRec z (hΩU hz) (e i),hWeakActual,hA4,hD2,hPairActual,hCut⟩


theorem IndependentlyFrozenB2839OriginalCenteredCoverWeakRowsApplication :
∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let J := S.adjoint;
    let V := ASDAdjoint.AdjointModel;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let R₀ := S.reference.val.val;
    let D₀ := S.nativeAdjoint;
    let e := S4StereographicMetric.basis;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference D₀ S.order x F →
      ∀ (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let Ω := Metric.ball c R;
        let α := S.metricData.normalConnections s;
        let B := S.metricData.surfaceMetrics s;
        let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s);
        let gram := CovariantSobolev.metricGram gC;
        let Γ := originalCoverChristoffelLinear gC;
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ U →
        ∀ (K₀ Oweak Uplateau : Set (Model 4)) (θ : Model 4 → ℝ),
          IsCompact K₀ → K₀ ⊆ Ω → IsOpen Oweak → Oweak ⊆ K₀ → Uplateau ⊆ Oweak →
          Continuous θ → (∀ z ∈ K₀, 0 ≤ θ z ∧ θ z ≤ 1) →
          (∀ z ∈ Uplateau, θ z = 1) →
          let μ₀ := (volume : Measure (Model 4)).restrict K₀;
          ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
            (Fref : ASDClosedGraph.TwoForm E)
            (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
            (L : (V →L[ℝ] V) →L[ℝ] V),
            let ad := originalModelCommutatorBilinear;
            let r := fun i z => L (BC z (e i));
            let h := originalActualOffAxisCoverTensor E J C 1 a;
            let k := originalActualOffAxisCoverTensor E J C 2 da;
            let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i];
            let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
              fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l];
            let raw := nativeObservedEnergyDensity gram A D;
            let cutoff := nativeCutoffEnergyDensity K₀ θ gram A D;
            ASDDomains.PhysicalRealization E J S.atlas g μ R₀ D₀ 1 (S.order-1) (fun _ => 1) x a ∧
            CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis a da ∧
            ASDClosedGraph.CurvatureRepresents E R₀ Fref ∧
            ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ∧
            ASDAdjoint.CoverConnectionCondition E C J R₀ D₀ BC ∧ Function.LeftInverse L ad ∧
            (∀ i z, z ∈ Ω → ad (r i z) = BC z (e i)) ∧
            OriginalNativeAffineWeakRows K₀ Oweak A D ∧
            (∀ i, MemLp (A i) 4 μ₀) ∧ (∀ i j, MemLp (D i j) 2 μ₀) ∧
            (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
              let y : U₀ := ⟨z,hz⟩;
              let q := ASDAdjoint.coverPoint ν C.chart y;
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
                C.fiberIsometry y (F q ![ASDAdjoint.coverTangent ν C.chart y (e i),
                  ASDAdjoint.coverTangent ν C.chart y (e j)])) ∧
            IntegrableOn raw K₀ (volume : Measure (Model 4)) ∧
            Integrable cutoff (volume : Measure (Model 4)) ∧
            (∀ z, 0 ≤ cutoff z) ∧ (∀ z ∉ K₀, cutoff z = 0) ∧
            EqOn cutoff raw Uplateau ∧ (∫ z, cutoff z) ≤ (∫ z in K₀, raw z)
  := the_same_original_completed_configuration_supplies_its_actual_centered_cover_weak_rows


open Lean Elab Command in
private partial def auditB2839WholeSaturatedSpine (targets : List Name) (e : Expr) :
    StateM (Std.HashSet Expr × Std.HashMap Name Nat) Unit := do
  let (seen, out) ← get
  if seen.contains e then return ()
  let out := if e.isApp then
    match e.getAppFn with
    | .const n _ =>
      if targets.contains n then out.insert n (max (out.getD n 0) e.getAppNumArgs) else out
    | _ => out
    else out
  set (seen.insert e, out)
  match e with
  | .app f a =>
    auditB2839WholeSaturatedSpine targets f
    auditB2839WholeSaturatedSpine targets a
  | .forallE _ a b _ | .lam _ a b _ =>
    auditB2839WholeSaturatedSpine targets a
    auditB2839WholeSaturatedSpine targets b
  | .letE _ a v b _ =>
    auditB2839WholeSaturatedSpine targets a
    auditB2839WholeSaturatedSpine targets v
    auditB2839WholeSaturatedSpine targets b
  | .mdata _ a | .proj _ _ a =>
    auditB2839WholeSaturatedSpine targets a
  | _ => pure ()


open Lean Elab Command in
run_cmd do
  let original := ``the_same_original_completed_configuration_supplies_its_actual_centered_cover_weak_rows
  let weak := ``the_same_completed_configuration_supplies_its_actual_native_flat_weak_core
  let cartan := ``the_same_original_native_coefficient_rows_read_the_actual_intrinsic_curvature
  let ordered := ``ActualOrderedWitnessSupport.the_same_original_completed_configuration_has_its_ordered_weak_cover_input
  let measureRow := ``MeasureSupport.the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
  let critical := ``CriticalOriginalSupport.the_same_actual_unweighted_completed_configuration_read_has_its_l4
  let tests : List (Name × List (Name × Nat)) :=
    [(original, [(weak,27),(cartan,37),
       (``KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy,15)]),
     (weak, [(ordered,9),(``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover.the_same_physical_weak_adjoint_jets_have_their_actual_cover_tests_and_l2,29)]),
     (cartan, [(measureRow,12),(``ReferenceCartanSupport.the_recovered_actual_reference_rows_have_their_same_cartan_coefficient,10),
       (``cover_curvature_action_is_adjoint_curvature,20),(``cover_bracket,10)]),
     (ordered, [(``KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets,9),
       (``KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration,23)]),
     (measureRow, [(``KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality,7),
       (``KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure.the_original_axis_centered_windows_keep_their_actual_physical_cover_measure,9)]),
     (critical, [(``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_raw_global_Sobolev_zeroJet_L4_bound,7)])]
  let env ← getEnv
  for (caller, rows) in tests do
    let some info := env.find? caller | throwError "missing actual original B2839 caller {caller}"
    let some value := info.value? (allowOpaque := true) | throwError "missing actual B2839 kernel proof value {caller}"
    let (_, (_, observed)) := (auditB2839WholeSaturatedSpine (rows.map Prod.fst) value).run ({}, {})
    for (head, arity) in rows do
      let found := observed.getD head 0
      unless found == arity do
        throwError "B2839 original caller/head {caller} {head}: maximal occurrence {found}, expected {arity}"
      logInfo m!"B2839_ORIGINAL_WHOLE_REAL_NATIVE {caller} {head} argc={found}"

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
