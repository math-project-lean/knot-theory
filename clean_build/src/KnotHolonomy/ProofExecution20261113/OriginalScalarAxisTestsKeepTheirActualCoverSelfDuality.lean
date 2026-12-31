import KnotHolonomy.ProofExecution20261113.OriginalASDAxisWindowsKeepTheirActualCompactLowerNativeSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
universe u

def ExpectedWholeB2304 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let E := Model 4;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := (volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z));
    let μd := Measure.comap (fun z : D => z.val) μc;
    let V : Set P := {q | q.val ∈ C.chart.target};
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let gram := CovariantSobolev.metricGram gc;
    let axis : Set E := {z | ASDGeometry.normalProjection z = 0};
    D = U \ axis ∧ closure D = closure U ∧ μc axis = 0 ∧
    ContDiff ℝ ∞ ρ ∧ (∀ z : E, 0 < ρ z) ∧ MeasurePreserving φ μd (μ.restrict V) ∧
    ∃ σ : E → ℝ,
      ContDiffOn ℝ ∞ σ U ∧ (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
      (∀ z : D, σ z.val =
        if 0 < ASDGeometry.orientationForm G (φ z)
          (fun i => ASDAdjoint.coverTangent ν C z (b i)) then (1 : ℝ) else -1) ∧
      ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        ContDiffOn ℝ ∞ lift U →
        (∀ z : D, ∀ v : Fin 2 → E, lift z.val v =
          β (φ z) (fun i => ASDAdjoint.coverTangent ν C z (v i))) →
        (∀ q : P, ASDGeometry.hodgeAt G g q (β q) = β q) →
        ∀ z ∈ U, ∀ i : Fin 6,
          lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)] =
            σ z * ∑ j : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i j *
                lift z ![b (ASDGeometry.pairFirst j), b (ASDGeometry.pairSecond j)]


open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise
open private actual_uniformizing_orientation_has_smooth_sign physical_hodge_coeff_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private cover_gram_is_metric_gram
  from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

namespace HodgeAxes
open private axis from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem axis_eq_basis (i : Fin 4) : axis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  simp only [axis, EuclideanSpace.basisFun_apply]
end HodgeAxes

namespace MetricAxes
open private axis from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

private theorem axis_eq_basis (i : Fin 4) : axis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  simp only [axis, EuclideanSpace.basisFun_apply]
end MetricAxes

/-- Agreement on the dense off-axis source extends inside its original open chart. -/
private theorem continuous_reads_agree_on_open_source
    {U D : Set (Model 4)} {f g : Model 4 → ℝ} (hOpen : IsOpen U)
    (hDense : U ⊆ closure D) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hEq : EqOn f g D) : EqOn f g U := by
  intro z hz
  let _ : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp (hDense hz)
  have hfAt := (hf z hz).continuousAt (hOpen.mem_nhds hz)
  have hgAt := (hg z hz).continuousAt (hOpen.mem_nhds hz)
  exact tendsto_nhds_unique_of_eventuallyEq hfAt.continuousWithinAt
    hgAt.continuousWithinAt (eventually_nhdsWithin_of_forall hEq)

private theorem complement_has_a_point_on_the_original_inner_end
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    Nonempty (ASDGeometry.Complement G) := by
  obtain ⟨p⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
    (ASDGeometry.endKnot (K := K) false)
  let z : UnitS3 × Completion.PositiveTime :=
    ⟨p.val, ⟨2, by change (0 : ℝ) < 2; norm_num⟩⟩
  refine ⟨⟨Completion.innerOpenEnd disk z, ?_⟩⟩
  change Completion.innerOpenEnd disk z ∉ Set.range (Completion.surfaceMap disk)
  intro hz
  change z ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hz
  rw [G.innerOpenEnd_surface_preimage] at hz
  exact p.property hz

set_option linter.style.haveILetI false in
/-- The original off-axis measures and self-dual equations extend in the same full cover. -/
theorem the_original_scalar_axis_tests_keep_their_actual_cover_self_duality :
    ExpectedWholeB2304.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro g μ E b F hG s C U D φ ρ μc μd V gc gram axis
  have hNu : 0 < ν := hG.metric.1
  have hOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  obtain ⟨hOff, hClose, _, _, _, _, _, _, _, _⟩ :=
    OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density S hG s
  have hDense : U ⊆ closure D := by
    rw [hClose]
    exact subset_closure
  have hNull : μc axis = 0 :=
    withDensity_absolutelyContinuous _ _ original_normal_axis_volume_zero
  have hρSmooth : ContDiff ℝ ∞ ρ :=
    actual_normalized_cover_density_smooth ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  have hρPositive (z : E) : 0 < ρ z :=
    actual_normalized_cover_density_pos ν hNu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z
  have hMeasure : MeasurePreserving φ μd (μ.restrict V) := by
    let hP := complement_has_a_point_on_the_original_inner_end G
    have h : MeasurePreserving φ μd (μ.restrict (actualNativeNormalCoordinates G C hP).source) :=
      actual_raw_original_cover_point_measurePreserving S hG hP s
    rw [actual_native_normal_coordinates_source] at h
    exact h
  obtain ⟨σ, hσ, hSignRaw⟩ := actual_uniformizing_orientation_has_smooth_sign C ν hNu
  have hSign (z : D) : σ z.val =
      if 0 < ASDGeometry.orientationForm G (φ z)
        (fun i => ASDAdjoint.coverTangent ν C z (b i)) then (1 : ℝ) else -1 := by
    simpa only [HodgeAxes.axis_eq_basis] using hSignRaw z
  have hSignSq : EqOn (fun z : E => σ z ^ 2) (fun _ => 1) D := by
    intro z hz
    change σ z ^ 2 = 1
    have h := hSign ⟨z, hz⟩
    change σ z = _ at h
    rw [h]
    split <;> norm_num
  have hSignAll (z : E) (hz : z ∈ U) : σ z = 1 ∨ σ z = -1 := by
    have hSq := continuous_reads_agree_on_open_source hOpen hDense
      (hσ.continuousOn.pow 2) continuousOn_const hSignSq hz
    change σ z ^ 2 = 1 at hSq
    have hFact : (σ z - 1) * (σ z + 1) = 0 := by nlinarith only [hSq]
    rcases mul_eq_zero.mp hFact with hOne | hNeg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨hOff, hClose, hNull, hρSmooth, hρPositive, hMeasure, σ, hσ, hSignAll, hSign, ?_⟩
  intro β lift hLiftSmooth hLift hSelf
  let pair (i : Fin 6) : Fin 2 → E :=
    ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]
  let dir (z : D) (i : Fin 4) := ASDAdjoint.coverTangent ν C z (b i)
  let nativeGram (z : D) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    g.tensor (φ z) (dir z i) (dir z j)
  have gramValue (z : E) (i j : Fin 4) :
      originalCoverMetricLinear gc z (b i) (b j) = gram z i j := by
    simpa only [MetricAxes.axis_eq_basis] using congrFun (congrFun (cover_gram_is_metric_gram gc z) i) j
  have hGramSmooth : ContDiffOn ℝ ∞ gram U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simpa only [gramValue] using
      (original_cover_metric_pairing_smooth gc (b i) (b j)).contDiffOn (s := U)
  have hGramPos (z : E) (_ : z ∈ U) : (gram z).PosDef :=
    CFCMetricReadout.metricGram_posDef gc z
  have hNativeGram (z : D) : nativeGram z = gram z.val := by
    funext i j
    rw [← gramValue]
    change g.tensor (φ z) (dir z i) (dir z j) = originalCoverMetricLinear gc z.val _ _
    rw [original_cover_metric_linear_value]
    exact actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z (b i) (b j)
  have hAffineGram (z : D) :
      affineCoverGram (gram z.val) (ContinuousLinearEquiv.refl ℝ E) = gram z.val := by
    have hh := same_actual_affine_cover_axes_have_the_retained_pullback_gram
      S hG s z (ContinuousLinearEquiv.refl ℝ E)
    simp only [← EuclideanSpace.basisFun_apply] at hh
    change nativeGram z = affineCoverGram (gram z.val) (ContinuousLinearEquiv.refl ℝ E) at hh
    exact hh.symm.trans (hNativeGram z)
  let read (i : Fin 6) (z : E) := lift z (pair i)
  let hodgeRead (i : Fin 6) (z : E) := σ z * ∑ j : Fin 6,
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i j * read j z
  have hReadSmooth (i : Fin 6) : ContDiffOn ℝ ∞ (read i) U := by
    let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ (pair i)).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    exact ev.contDiff.comp_contDiffOn hLiftSmooth
  have hHodgeReadSmooth (i : Fin 6) : ContDiffOn ℝ ∞ (hodgeRead i) U := by
    apply hσ.mul
    apply ContDiffOn.sum
    intro j _
    exact (physical_hodge_coeff_smooth hGramSmooth hGramPos i j).mul (hReadSmooth j)
  have hOffRead (z : D) (i : Fin 6) :
      read i z.val = β (φ z) ![dir z (ASDGeometry.pairFirst i), dir z (ASDGeometry.pairSecond i)] := by
    change lift z.val (pair i) = _
    rw [hLift z (pair i)]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hAgree (i : Fin 6) : EqOn (read i) (hodgeRead i) D := by
    intro z hz
    let x : D := ⟨z, hz⟩
    have h := same_original_hodge_has_its_actual_affine_cover_row S hG s x
      (ContinuousLinearEquiv.refl ℝ E) (β (φ x)) i
    simp only [← EuclideanSpace.basisFun_apply] at h
    change ASDGeometry.hodgeAt G g (φ x) (β (φ x))
        ![dir x (ASDGeometry.pairFirst i), dir x (ASDGeometry.pairSecond i)] =
      (if 0 < ASDGeometry.orientationForm G (φ x) (dir x) then (1 : ℝ) else -1) •
        ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
          (affineCoverGram (gram x.val) (ContinuousLinearEquiv.refl ℝ E)) i j •
        β (φ x) ![dir x (ASDGeometry.pairFirst j), dir x (ASDGeometry.pairSecond j)] at h
    rw [hSelf (φ x), hAffineGram x, ← hSign x] at h
    simpa only [hodgeRead, smul_eq_mul, ← hOffRead] using h
  intro z hz i
  exact continuous_reads_agree_on_open_source hOpen hDense
    (hReadSmooth i).continuousOn (hHodgeReadSmooth i).continuousOn (hAgree i) hz

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
