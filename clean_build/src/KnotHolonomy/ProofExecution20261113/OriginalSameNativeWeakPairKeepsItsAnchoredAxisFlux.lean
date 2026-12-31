import KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
import KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
universe u
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private metricOrientationSign_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private actual_full_vector_signed_kappa_has_L1_limit from
  KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private smooth_kappa_agrees from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open private inverse_sqrt_gram evaluated_top_form_basis_det from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

section PhysicalDensity
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

/-- This is the original signed normalized integrand in the same physical measure:
two weak curvature reads, and the actual Lefschetz contraction of the B2836 relative
three-form with the fixed tangent differential, retaining the metric orientation sign. -/
def originalWeakSameNativeTubeDensity
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (ψ : P → ℝ) (q : P) : ℝ :=
  ψ q * (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fa q -
    ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fb q) +
  metricOrientationSign G q * ∑ i : Fin 4,
    ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) ψ q
      (CovariantSobolev.metricFrame S.metricData.metric q i)) *
        originalWeakNativeMetricTripleRead S a b Fa Fb (i.succAbove 0)
          (i.succAbove 1) (i.succAbove 2) q

private theorem normalized_lateral_on_same_native_metric_rows
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (ψ : P → ℝ) (q : P) :
    nativeRelativeDerivativeDensity S A B ψ q =
      metricOrientationSign G q * ∑ i : Fin 4,
        ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) ψ q
          (CovariantSobolev.metricFrame S.metricData.metric q i)) *
          originalSmoothNativeMetricTripleRead S A B (i.succAbove 0)
            (i.succAbove 1) (i.succAbove 2) q := by
  let g := S.metricData.metric
  let w := ASDGeometry.tangentFrame G q
  let U := CovariantSobolev.metricFrame g q
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates G q).symm.toLinearEquiv
  let Bm := CovariantSobolev.metricGram g q
  let Q := (CFC.sqrt Bm)⁻¹
  let σ := metricOrientationSign G q
  let V := ASDGeometry.volumeCoefficient G g q
  let D := nativeDifferentialWedgedWithRelative S A B ψ q
  have hB (j : Fin 4) : b j = w j := rfl
  have hU (j : Fin 4) : U j = ∑ i : Fin 4, Q i j • b i := by
    simp only [hB,U,CovariantSobolev.metricFrame,Q,Bm,w]
    rfl
  have hmat : b.toMatrix U = Q := by
    ext i j
    rw [Basis.toMatrix_apply,hU]
    simp [map_sum, map_smul, Finsupp.single_apply]
  have hdet : b.det U = Q.det := by
    rw [Basis.det_apply,hmat]
  have hQ : Real.sqrt Bm.det * Q.det = 1 :=
    (inverse_sqrt_gram Bm (CFCMetricReadout.metricGram_posDef g q)).2
  have hV : V * b.det U = σ := by
    rw [hdet]
    change (σ * Real.sqrt Bm.det) * Q.det = σ
    rw [mul_assoc, hQ, mul_one]
  have hσ : σ * σ = 1 := by
    unfold σ metricOrientationSign
    split <;> norm_num
  have hV₀ : V ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hV
    rw [← hV,zero_mul] at hσ
    exact zero_ne_one hσ
  have hEval : D U = D w * b.det U := by
    have hb : (b : Fin 4 → TangentSpace (𝓡 4) q) = w := funext hB
    rw [evaluated_top_form_basis_det b D U, hb]
  have hDiv : D w / V = σ * D U := by
    apply (div_eq_iff hV₀).2
    rw [hEval]
    calc
      D w = D w * (σ*σ) := by rw [hσ,mul_one]
      _ = D w * (σ*(V * b.det U)) := by rw [hV]
      _ = (σ * (D w * b.det U)) * V := by ring
  rw [show nativeRelativeDerivativeDensity S A B ψ q = D w / V from rfl,hDiv]
  rw [show D U = ∑ i : Fin 4, ((-1 : ℤ)^i.val) •
      (mvfderiv (𝓡 4) ψ q (U i) • originalGlobalNativeRelativeThreeForm
        S.bundle A B q (i.removeNth U)) from native_differential_wedge_apply S A B ψ q U]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ht : i.removeNth U = ![U (i.succAbove 0), U (i.succAbove 1), U (i.succAbove 2)] := by
    funext j
    fin_cases j <;> rfl
  rw [ht]
  change ((-1 : ℤ)^i.val) • (mvfderiv (𝓡 4) ψ q (U i) *
    originalSmoothNativeMetricTripleRead S A B (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) q) = _
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]

end PhysicalDensity
private theorem normIntegralTendstoZeroFromOne {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (𝓝 (0 : ℝ≥0∞))) :
    Tendsto (fun n => ∫ q, ‖f n q‖ ∂μ) atTop (𝓝 0) := by
  have hN (n : ℕ) : (∫ q, ‖f n q‖ ∂μ) = (eLpNorm (f n) 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_enorm (hf n).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm (hf n).aestronglyMeasurable]
  exact (by simpa only [ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).tendsto.comp h :
      Tendsto (fun n => (eLpNorm (f n) 1 μ).toReal) atTop (𝓝 0)).congr
    (fun n => (hN n).symm)

private theorem integralAbsFixedFiniteNativeWeights
    {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι] {μ : Measure X}
    (M : ℝ) (hM : 0 ≤ M) (w : ι → X → ℝ)
    (hW : ∀ᵐ q ∂μ, ∀ i, |w i q| ≤ M)
    (v : ℕ → ι → X → ℝ) (v₀ : ι → X → ℝ)
    (hn : ∀ n i, Integrable (v n i) μ) (hi : ∀ i, Integrable (v₀ i) μ)
    (hl : ∀ i, Tendsto (fun n => eLpNorm (v n i - v₀ i) 1 μ) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (fun q => ∑ i, w i q * v n i q) μ) :
    let J := fun n q => ∑ i, w i q * v n i q
    let J₀ := fun q => ∑ i, w i q * v₀ i q
    (∀ n, Integrable (J n) μ) ∧ Integrable J₀ μ ∧
    Tendsto (fun n => ∫ q, |J n q - J₀ q| ∂μ) atTop (𝓝 0) := by
  classical
  let J := fun n q => ∑ i, w i q * v n i q
  let J₀ := fun q => ∑ i, w i q * v₀ i q
  let d := fun n i q => ‖v n i q - v₀ i q‖
  let D := fun n q => ∑ i, d n i q
  have hJm (n : ℕ) : AEStronglyMeasurable (J n) μ := hm n
  have hd (n : ℕ) (i : ι) : Integrable (d n i) μ := ((hn n i).sub (hi i)).norm
  have hD (n : ℕ) : Integrable (D n) μ := by
    apply integrable_finset_sum
    exact fun i _ => hd n i
  have hp (n : ℕ) (q : X) : 0 ≤ D n q :=
    Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hDnorm : Tendsto (fun n => eLpNorm (D n) 1 μ) atTop (𝓝 0) := by
    have hS : Tendsto (fun n => ∑ i, eLpNorm (d n i) 1 μ) atTop (𝓝 0) := by
      have hv (i : ι) : Tendsto (fun n => eLpNorm (d n i) 1 μ) atTop (𝓝 0) := by
        have he (n : ℕ) : eLpNorm (d n i) 1 μ = eLpNorm (v n i-v₀ i) 1 μ := by
          apply eLpNorm_congr_norm_ae
          all_goals first
            | exact (hd n i).aestronglyMeasurable
            | exact ((hn n i).sub (hi i)).aestronglyMeasurable
            | exact Eventually.of_forall (fun q => Real.norm_of_nonneg (norm_nonneg (v n i q-v₀ i q)))
        exact (hl i).congr (fun n => (he n).symm)
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hv i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => zero_le) ?_
    intro n
    have hDsum : D n = ∑ i, d n i := by
      funext q
      let ev : (X → ℝ) →+ ℝ := { toFun := fun f => f q, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact (map_sum ev (d n) Finset.univ).symm
    change eLpNorm (D n) 1 μ ≤ ∑ i, eLpNorm (d n i) 1 μ
    rw [hDsum]
    exact eLpNorm_sum_le (μ := μ) (p := (1 : ℝ≥0∞)) (s := Finset.univ)
      (f := d n) (by norm_num)
  have hDmeas : TendstoInMeasure μ D atTop (fun _ => (0 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ℝ≥0∞))
    all_goals first
      | exact fun n => (hD n).aestronglyMeasurable
      | exact aestronglyMeasurable_const
      | rw [show (fun _ : X => (0:ℝ)) = 0 from rfl]; simpa only [sub_zero] using hDnorm
      | norm_num
  obtain ⟨k,hk,hkAE⟩ := hDmeas.exists_seq_tendsto_ae
  have hbound : ∀ᵐ q ∂μ, ∀ n, ‖J n q - J₀ q‖ ≤ M * D n q := by
    filter_upwards [hW] with q hw n
    change ‖(∑ i, w i q * v n i q) - ∑ i, w i q * v₀ i q‖ ≤ M * ∑ i, d n i q
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
  have hLim : ∀ᵐ q ∂μ, Tendsto (fun n => J (k n) q) atTop (𝓝 (J₀ q)) := by
    filter_upwards [hkAE,hbound] with q hq hb
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun n => M * D (k n) q) atTop (𝓝 0) := by
      simpa only [mul_zero] using hq.const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => norm_nonneg _) (fun n => hb (k n))
  have hJ₀m : AEStronglyMeasurable J₀ μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    all_goals first
      | infer_instance
      | exact fun n => hJm (k n)
      | exact Eventually.of_forall (fun n => hJm (k n))
      | exact hLim
  have intWeighted (e : ι → X → ℝ) (he : ∀ i, Integrable (e i) μ)
      (hEm : AEStronglyMeasurable (fun q => ∑ i, w i q * e i q) μ) :
      Integrable (fun q => ∑ i, w i q * e i q) μ := by
    have hB : Integrable (fun q => M * ∑ i, ‖e i q‖) μ := by
      apply Integrable.const_mul
      apply integrable_finset_sum
      exact fun i _ => (he i).norm
    refine hB.mono' hEm ?_
    filter_upwards [hW] with q hq
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq i) (norm_nonneg _)
  have hJn (n : ℕ) : Integrable (J n) μ := intWeighted (v n) (hn n) (hJm n)
  have hJ₀ : Integrable J₀ μ := intWeighted v₀ hi hJ₀m
  have hDI : Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) := by
    apply (normIntegralTendstoZeroFromOne hD hDnorm).congr
    intro n
    exact integral_congr_ae (Eventually.of_forall fun q => Real.norm_of_nonneg (hp n q))
  refine ⟨hJn,hJ₀,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hDI.const_mul M) ?_ ?_
  · exact fun n => integral_nonneg fun _ => abs_nonneg _
  · intro n
    change (∫ q, |J n q - J₀ q| ∂μ) ≤ M * (∫ q, D n q ∂μ)
    rw [← integral_const_mul]
    refine integral_mono_ae (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hJn n).sub hJ₀).norm)
      ((hD n).const_mul M) ?_
    filter_upwards [hbound] with q hq
    simpa only [Real.norm_eq_abs] using hq n
section ActualPinnedTube
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

open OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private dyadic_positive dyadic_below from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

private theorem smooth_real_physical_stages_measurable_over_all_positive_native_radii
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F H : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F)
    (hH : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val H)
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ) (hlo : lo ≤ hi)
    (hR : 0 < R) (hC : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ)
    (hTan : actualAdaptedTangentialSupport C lo hi ψ) :
    AEStronglyMeasurable (originalAxisTraceNativePhysicalIntegrand S A B ψ)
      (S.measure.restrict (actualNativePuncturedPositiveTube C lo hi R)) := by
  let r := fun n : ℕ => originalPhysicalDyadicRadius (R/2) n
  let E := fun n => actualOpenRadialAnnulusOnSameTangentialWindow C lo hi (r n) R
  have hE (n : ℕ) : MeasurableSet (E n) ∧
      IntegrableOn (originalAxisTraceNativePhysicalIntegrand S A B ψ) (E n) S.measure := by
    have hhalf : 0 < R/2 := by linarith
    have hr : 0 < r n := dyadic_positive (R/2) hhalf n
    have hlt : r n < R := (dyadic_below (R/2) hhalf.le n).trans_lt (by linarith)
    obtain ⟨_,_,hme,hrow,_,_,_,_,hκ,hJ,_,_⟩ :=
      the_same_original_positive_native_annulus_has_its_sharp_relative_stokes
        S hS A B F H hF hH C lo hi (r n) R hlo hr hlt hC ψ hψ hTan
    have hsubset : E n ⊆ actualAdaptedClosedShell C lo hi (r n) R :=
      fun p hp => ((hrow p).1 hp).1
    exact ⟨hme,(hκ.add hJ).mono_set hsubset⟩
  rw [show actualNativePuncturedPositiveTube C lo hi R = ⋃ n : ℕ, E n from
    same_actual_punctured_tube_is_exhausted_by_true_positive_inner_radii C lo hi R hR hC]
  exact aestronglyMeasurable_iUnion_iff.2 (fun n => (hE n).2.aestronglyMeasurable)

private theorem same_native_bounded_signed_read_approximation
    (ψ : P → ℝ) (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ)
    (Mψ Md : ℝ) (hMψ : 0 ≤ Mψ) (hMd : 0 ≤ Md)
    (hb : ∀ p, |ψ p| ≤ Mψ)
    (hd : ∀ p ∈ actualNativePuncturedPositiveTube C lo hi R,
      ∀ i : Fin 4, |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ Md)
    (ht : MeasurableSet (actualNativePuncturedPositiveTube C lo hi R))
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle)
    (A B : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (F H : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hF : ∀ n, ASDClosedGraph.CurvatureRepresents S.bundle (A n).val.val (F n))
    (hH : ∀ n, ASDClosedGraph.CurvatureRepresents S.bundle (B n).val.val (H n))
    (hν : 0 < ν) (hS : S.GeometryConditions)
    (hσ : Measurable (metricOrientationSign G))
    (iFn : ∀ n, MemLp (readOriginalFullCurvature S (F n)) 2 S.measure)
    (iHn : ∀ n, MemLp (readOriginalFullCurvature S (H n)) 2 S.measure)
    (iFa : MemLp (readOriginalFullCurvature S Fa) 2 S.measure)
    (iFb : MemLp (readOriginalFullCurvature S Fb) 2 S.measure)
    (lF : Tendsto (fun n => eLpNorm (readOriginalFullCurvature S (F n) -
      readOriginalFullCurvature S Fa) 2 S.measure) atTop (𝓝 0))
    (lH : Tendsto (fun n => eLpNorm (readOriginalFullCurvature S (H n) -
      readOriginalFullCurvature S Fb) 2 S.measure) atTop (𝓝 0))
    (hα : ∀ i j k : Fin 4,
      let αₙ := fun n => originalSmoothNativeMetricTripleRead S (A n) (B n) i j k
      let α := originalWeakNativeMetricTripleRead S a b Fa Fb i j k
      (∀ n, Integrable (αₙ n) S.measure) ∧ Integrable α S.measure ∧
      Tendsto (fun n => eLpNorm (αₙ n - α) 1 S.measure) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (originalAxisTraceNativePhysicalIntegrand S (A n) (B n) ψ)
      (S.measure.restrict (actualNativePuncturedPositiveTube C lo hi R))) :
    let T := actualNativePuncturedPositiveTube C lo hi R
    let g := originalWeakSameNativeTubeDensity S a b Fa Fb ψ
    let gn := fun n => originalAxisTraceNativePhysicalIntegrand S (A n) (B n) ψ
    (∀ n, IntegrableOn (gn n) T S.measure) ∧ IntegrableOn g T S.measure ∧
    Tendsto (fun n => ∫ q in T, |gn n q - g q| ∂S.measure) atTop (𝓝 0) := by
  classical
  let T := actualNativePuncturedPositiveTube C lo hi R
  let μ := S.measure.restrict T
  let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
  let w : Sum Bool (Fin 4) → P → ℝ := fun i q =>
    match i with
    | .inl false => ψ q
    | .inl true => -ψ q
    | .inr j => metricOrientationSign G q *
      ((-1 : ℝ)^j.val * mvfderiv (𝓡 4) ψ q (CovariantSobolev.metricFrame S.metricData.metric q j))
  let v : ℕ → Sum Bool (Fin 4) → P → ℝ := fun n i =>
    match i with
    | .inl false => κ (F n)
    | .inl true => κ (H n)
    | .inr j => originalSmoothNativeMetricTripleRead S (A n) (B n)
      (j.succAbove 0) (j.succAbove 1) (j.succAbove 2)
  let v₀ : Sum Bool (Fin 4) → P → ℝ := fun i =>
    match i with
    | .inl false => κ Fa
    | .inl true => κ Fb
    | .inr j => originalWeakNativeMetricTripleRead S a b Fa Fb
      (j.succAbove 0) (j.succAbove 1) (j.succAbove 2)
  have horig (n : ℕ) (q : P) : originalAxisTraceNativePhysicalIntegrand S (A n) (B n) ψ q =
      ∑ i, w i q * v n i q := by
    rw [originalAxisTraceNativePhysicalIntegrand,normalized_lateral_on_same_native_metric_rows,
      nativeSignedCurvatureDifference,Fintype.sum_sum_type,Fintype.sum_bool,Finset.mul_sum]
    simp only [w,v,κ,← smooth_kappa_agrees S.bundle S.metricData.metric (A n) (F n) (hF n) q,
      ← smooth_kappa_agrees S.bundle S.metricData.metric (B n) (H n) (hH n) q,mul_assoc]
    ring
  have h₀ (q : P) : originalWeakSameNativeTubeDensity S a b Fa Fb ψ q = ∑ i, w i q * v₀ i q := by
    rw [originalWeakSameNativeTubeDensity,Fintype.sum_sum_type,Fintype.sum_bool,Finset.mul_sum]
    simp only [w,v₀,κ,mul_assoc]
    ring
  have hw : ∀ᵐ q ∂μ, ∀ i, |w i q| ≤ Mψ+Md := by
    filter_upwards [ae_restrict_mem ht] with q hq i
    rcases i with (i|j)
    · cases i <;> simpa [w] using (hb q).trans (le_add_of_nonneg_right hMd)
    · have hs : |metricOrientationSign G q| = 1 := by
        unfold metricOrientationSign
        split <;> norm_num
      rw [show w (.inr j) q = _ from rfl,abs_mul,hs,one_mul,abs_mul,abs_pow]
      norm_num only [abs_neg,abs_one,one_pow,one_mul]
      exact (hd q hq j).trans (le_add_of_nonneg_left hMψ)
  have hMeas (n : ℕ) :
      AEStronglyMeasurable (fun q => ∑ i, w i q * v n i q) μ :=
    (hm n).congr (Eventually.of_forall (horig n))
  obtain ⟨hIF,hIa,hLF⟩ := actual_full_vector_signed_kappa_has_L1_limit
    S hν hS F Fa hσ iFn iFa lF
  obtain ⟨hIH,hIb,hLH⟩ := actual_full_vector_signed_kappa_has_L1_limit
    S hν hS H Fb hσ iHn iFb lH
  have hI (n : ℕ) (i : Sum Bool (Fin 4)) : Integrable (v n i) μ := by
    rcases i with (i|j)
    · cases i
      · exact (hIF n).integrableOn
      · exact (hIH n).integrableOn
    · exact ((hα (j.succAbove 0) (j.succAbove 1) (j.succAbove 2)).1 n).integrableOn
  have hI₀ (i : Sum Bool (Fin 4)) : Integrable (v₀ i) μ := by
    rcases i with (i|j)
    · cases i
      · exact hIa.integrableOn
      · exact hIb.integrableOn
    · exact (hα (j.succAbove 0) (j.succAbove 1) (j.succAbove 2)).2.1.integrableOn
  have hLR (i : Sum Bool (Fin 4)) : Tendsto (fun n => eLpNorm (v n i-v₀ i) 1 S.measure)
      atTop (𝓝 0) := by
    rcases i with (i|j)
    · cases i
      · exact hLF
      · exact hLH
    · exact (hα (j.succAbove 0) (j.succAbove 1) (j.succAbove 2)).2.2
  have hLm (i : Sum Bool (Fin 4)) : Tendsto (fun n => eLpNorm (v n i-v₀ i) 1 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLR i)
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  obtain ⟨hfin,hlim,htr⟩ := integralAbsFixedFiniteNativeWeights (Mψ+Md) (add_nonneg hMψ hMd)
    w hw v v₀ hI hI₀ hLm hMeas
  exact ⟨fun n => (hfin n).congr (Eventually.of_forall fun q => (horig n q).symm),
    hlim.congr (Eventually.of_forall fun q => (h₀ q).symm), htr.congr (fun n =>
      integral_congr_ae (Eventually.of_forall (fun q => by
        change |(∑ i, w i q * v n i q) - ∑ i, w i q * v₀ i q| =
          |originalAxisTraceNativePhysicalIntegrand S (A n) (B n) ψ q -
             originalWeakSameNativeTubeDensity S a b Fa Fb ψ q|
        rw [horig n q,h₀ q])))⟩

end ActualPinnedTube

/-- The reference pair is on one original carrier. Uniformity is over true
positive radius cuts of the fixed physical tube, not over weak slice representatives. -/
def ExpectedB2840OriginalSameNativeWeakPairAxisFlux : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Z := Model 4
    (∀ a : P,
      @Measurable P (Z →L[ℝ] Z) (borel P) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
    ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1),
    originalPairOneRealization S x a → originalPairOneRealization S y b →
    ∀ (surface : Completion.Surface d) (lo hi : Z2) (R : ℝ),
    let C := S.metricData.normalCharts surface
    lo ≤ hi → 0 < R → originalCoordinateTube lo hi R ⊆ C.chart.source →
    ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
    actualAdaptedTangentialSupport C lo hi ψ →
    ∀ (Mψ Md : ℝ), 0 ≤ Mψ → 0 ≤ Md →
    (∀ p, |ψ p| ≤ Mψ) →
    let T := actualNativePuncturedPositiveTube C lo hi R
    (∀ p ∈ T, ∀ i : Fin 4, |mvfderiv (𝓡 4) ψ p
      (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ Md) →
    ∀ p₀ : P,
    let L := actualLowNativeTubeTail C lo hi R
    let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
    let g := originalWeakSameNativeTubeDensity S a b Fa Fb ψ
    let Q := fun r : ℝ => ε * (∫ p in L r, g p ∂S.measure)
    ∃ (an bn : ℕ → ActualCore S)
      (A B : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
      (F H : ℕ → ASDClosedGraph.TwoForm S.bundle),
    let gₙ := fun n => originalAxisTraceNativePhysicalIntegrand S (A n) (B n) ψ
    let Ψ := fun n => originalSharpNativeAngularFlux S (A n) (B n) C p₀ lo hi ψ
    let E := fun n => ∫ p in T, |gₙ n p - g p| ∂S.measure
    Tendsto (fun n => actualCoreOf S (an n)) atTop (𝓝 x) ∧
    Tendsto (fun n => actualCoreOf S (bn n)) atTop (𝓝 y) ∧
    (∀ n, sameNativeSmoothPrototype S (an n) (A n) (F n) ∧
      sameNativeSmoothPrototype S (bn n) (B n) (H n)) ∧
    (∀ n, IntegrableOn (gₙ n) T S.measure) ∧ IntegrableOn g T S.measure ∧
    Tendsto E atTop (𝓝 0) ∧
    (∀ n, originalNativePositiveTubeRelativeTrace S (A n) (B n) C p₀ lo hi R ψ = 0) ∧
    (∀ n r, r ∈ Ioo 0 R → Ψ n r = ε * (∫ p in L r, gₙ n p ∂S.measure)) ∧
    (∀ n r, r ∈ Ioo 0 R → |Ψ n r - Q r| ≤ E n) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ r ∈ Ioo 0 R, |Ψ n r - Q r| < η) ∧
    Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0)

theorem the_same_original_native_weak_pair_has_its_anchored_uniform_axis_flux :
    ExpectedB2840OriginalSameNativeWeakPairAxisFlux.{u} := by
  classical
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Tan Z hBorel hFref iFref hx hy a b ha hb surface lo hi R C hlo hR hC
    ψ hψ hTan Mψ Md hMψ hMd hψb T hDb p₀ L ε g Q
  obtain ⟨an,bn,A,B,F,H,hxCore,hyCore,hCore,_hOne,hCoreInt,hFaInt,hFbInt,hFL,hHL,_hPoint,hα⟩ :=
    the_same_original_reference_pair_has_its_strong_native_rank_two_transgression
      S hν hS x y Fref Fa Fb hFref iFref hx hy a b ha hb
  let gn := fun n => originalAxisTraceNativePhysicalIntegrand S (A n) (B n) ψ
  let Ψ := fun n => originalSharpNativeAngularFlux S (A n) (B n) C p₀ lo hi ψ
  have hF (n : ℕ) : ASDClosedGraph.CurvatureRepresents S.bundle (A n).val.val (F n) := (hCore n).1.2.1
  have hH (n : ℕ) : ASDClosedGraph.CurvatureRepresents S.bundle (B n).val.val (H n) := (hCore n).2.2.1
  have hσ := metricOrientationSign_measurable G hBorel
  have ht := (actual_original_punctured_tube_has_finite_same_native_volume
    S hS C lo hi R hR hC p₀).1
  obtain ⟨hGn,hG,hE⟩ := same_native_bounded_signed_read_approximation
    S ψ C lo hi R Mψ Md hMψ hMd hψb hDb ht a b Fa Fb A B F H
    hF hH hν hS hσ (fun n => (hCoreInt n).1) (fun n => (hCoreInt n).2) hFaInt hFbInt hFL hHL
    (fun i j k => ⟨(hα i j k).1,(hα i j k).2.1,(hα i j k).2.2.1⟩)
    (fun n => smooth_real_physical_stages_measurable_over_all_positive_native_radii
      S hS (A n) (B n) (F n) (H n) (hF n) (hH n) C lo hi R hlo hR hC ψ hψ hTan)
  have nativeStage (n : ℕ) : Tendsto (Ψ n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    obtain ⟨_,hBnd⟩ :=
      the_same_original_native_core_pair_has_its_common_smooth_uniformizer_and_relative_axis_rate
        S hS (an n) (bn n) (A n) (B n) (F n) (H n) (hCore n).1.1
        (hCore n).2.1 (hF n) (hH n) surface
    obtain ⟨Mα,_,_,hψrow⟩ := hBnd lo hi R hlo hR hC
    exact (hψrow ψ hψ hTan Mψ hMψ (fun x hx hMem hz => hψb _) p₀).2.2
  have anchored (n : ℕ) :
      originalNativePositiveTubeRelativeTrace S (A n) (B n) C p₀ lo hi R ψ = 0 ∧
      ∀ r ∈ Ioo 0 R, Ψ n r = ε * (∫ q in L r, gn n q ∂S.measure) := by
    obtain ⟨_,_,hLim,_,hExact,_⟩ :=
      the_same_original_native_puncture_has_its_relative_axis_trace
        S hS (A n) (B n) (F n) (H n) (hF n) (hH n) C lo hi R hlo hR hC ψ hψ hTan p₀ (hGn n)
    have hz := tendsto_nhds_unique hLim (nativeStage n)
    exact ⟨hz,fun r hr => by simpa [hz,sub_zero,Ψ,ε,L,gn] using (hExact r hr).1⟩
  have uniformBound (n : ℕ) (r : ℝ) (hr : r ∈ Ioo 0 R) :
      |Ψ n r-Q r| ≤ ∫ q in T, |gn n q-g q| ∂S.measure := by
    have hs : L r ⊆ T := Set.diff_subset
    have hpos : |ε| = 1 := by
      dsimp only [ε,nativeOrientationSign]
      split <;> norm_num
    have hIntN : IntegrableOn (gn n) (L r) S.measure := (hGn n).mono_set hs
    have hInt : IntegrableOn g (L r) S.measure := hG.mono_set hs
    rw [(anchored n).2 r hr]
    change |ε*(∫ q in L r, gn n q ∂S.measure) -
      ε*(∫ q in L r, g q ∂S.measure)| ≤ _
    rw [← mul_sub, ← integral_sub hIntN hInt, abs_mul, hpos, one_mul]
    have hn : |(∫ q in L r, (gn n - g) q ∂S.measure)| ≤
        ∫ q in L r, |gn n q - g q| ∂S.measure := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := S.measure.restrict (L r)) (fun q => gn n q - g q))
    refine hn.trans ?_
    apply integral_mono_measure
    · exact Measure.restrict_mono hs le_rfl
    · exact Eventually.of_forall (fun q => abs_nonneg _)
    · exact ((hGn n).sub hG).abs
  refine ⟨an,bn,A,B,F,H,hxCore,hyCore,hCore,hGn,hG,hE,fun n => (anchored n).1,
    fun n => (anchored n).2,uniformBound,?_,?_⟩
  · intro η hη
    filter_upwards [hE.eventually (gt_mem_nhds hη)] with n hn r hr
    exact (uniformBound n r hr).trans_lt hn
  · have hh := actual_original_absolute_integrable_density_has_vanishing_native_small_radius_tails
      S hS C lo hi R hR hC p₀ g hG
    simpa only [Q, mul_zero] using hh.const_mul ε


section ExactOriginalModelConversions
local notation "E2" => Model 2
local notation "E4" => Model 4
local notation "I2" => 𝓘(ℝ, E2)
local notation "I4" => 𝓘(ℝ, E4)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem actual_surface_model_chart_frame_is_native_identification
    (z : E2) (i : Fin 2) :
    (chartFrame (0 : E2) z i : E2) = EuclideanSpace.basisFun (Fin 2) ℝ i := by
  unfold chartFrame
  rw [extChartAt_model_space_eq_id]
  change (mfderiv I2 I2 (id : E2 → E2) z : E2 →L[ℝ] E2)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
  have hm : (mfderiv I2 I2 (id : E2 → E2) z : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [mfderiv_id] <;> rfl
  rw [hm] <;> rfl

private theorem actual_surface_metric_coordinate_pair_is_continuous
    (b : SmoothMetric (n := 2) E2) (i j : Fin 2) :
    Continuous (fun z : E2 => b.tensor z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  have h := (b.coefficients_smooth (0 : E2) i j).continuousOn
  rw [extChartAt_model_space_eq_id] at h
  apply continuousOn_univ.mp
  refine h.congr ?_
  intro z hz
  change b.tensor z (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j) =
    b.tensor z (chartFrame (0:E2) z i) (chartFrame (0:E2) z j)
  have hi := actual_surface_model_chart_frame_is_native_identification z i
  have hj := actual_surface_model_chart_frame_is_native_identification z j
  exact congrArg₂ (fun v w : E2 => b.tensor z v w) hi.symm hj.symm

private theorem actual_surface_bilinear_positive_scale
    (b : SmoothMetric (n := 2) E2) (z v : E2) (h : v ≠ 0) :
    let u := ‖v‖⁻¹ • v
    b.tensor z u u * ‖v‖^2 = b.tensor z v v := by
  intro u
  let Bz : E2 →L[ℝ] E2 →L[ℝ] ℝ := b.tensor z
  have hn := norm_pos_iff.mpr h
  have hv : v = ‖v‖ • u := by simp [u,smul_smul,ne_of_gt hn]
  have hm : Bz (‖v‖ • u) = ‖v‖ • Bz u := Bz.map_smul _ _
  change Bz u u * ‖v‖^2 = Bz v v
  have hin : ‖v‖ * (Bz u) u = (Bz u) (‖v‖ • u) := by
    exact ((Bz u).map_smul ‖v‖ u).symm
  have hout := congrArg (fun D : E2 →L[ℝ] ℝ => D (‖v‖ • u)) hm
  calc
    _ = ‖v‖ * (‖v‖ * (Bz u) u) := by ring
    _ = ‖v‖ * (Bz u) (‖v‖ • u) := congrArg (fun t : ℝ => ‖v‖ * t) hin
    _ = Bz (‖v‖ • u) (‖v‖ • u) := hout.symm
    _ = _ := congrArg₂ (fun x y : E2 => Bz x y) hv.symm hv.symm

private theorem same_native_normal_model_vector_has_actual_ambient_derivative
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (z : E4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (ASDGeometry.normalChartVector S.completion C z hz hn u : E4) =
      (mfderiv I4 (𝓡 4) C.chart z : E4 →L[ℝ] E4) u := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := ASDGeometry.normalChartPoint S.completion C z hz hn
  let L : E4 →L[ℝ] E4 := mfderiv I4 (𝓡 4) C.chart z
  change ASDGeometry.inclusionDerivativeInverse S.completion p (L u) = L u
  exact OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative.original_complement_inclusion_inverse_is_identity
      S.completion p (L u)

private theorem actual_model_manifold_derivative_is_fixed_real_germ_derivative
    (f : E4 → ℝ) (A : E4 →L[ℝ] ℝ) (z : E4)
    (h : HasFDerivAt f A z) :
    (mfderiv I4 IR f z : E4 →L[ℝ] ℝ) = A := by
  rw [mfderiv_eq_fderiv]
  ext u
  change fderiv ℝ f z u = A u
  exact congrArg (fun D : E4 →L[ℝ] ℝ => D u) h.fderiv

end ExactOriginalModelConversions

section OriginalPhysicalTestGeometry
open OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open private tube_membership coordinate_tube_compact coordinate_tubes_mono same_chart_normal_radius_positive from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private normal_proj_eq norm_model2 from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
  (original_complement_inclusion_inverse_is_identity)

local notation "E2" => Model 2
local notation "E4" => Model 4
local notation "I4" => 𝓘(ℝ, E4)
local notation "I2" => 𝓘(ℝ, E2)
local notation "IR" => 𝓘(ℝ, ℝ)

private def nativeBaseCoordsLinear : E4 →L[ℝ] E2 :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem nativeBaseCoordsLinear_apply (z : E4) :
    nativeBaseCoordsLinear z = ASDGeometry.baseCoordinates z := by
  simp [nativeBaseCoordsLinear, ASDGeometry.baseCoordinates, EuclideanSpace.basisFun_apply]

private theorem original_tangential_rectangle_coordinates (z : E4) :
    (ASDGeometry.baseCoordinates z).ofLp = tangentPart (bulkCoord₄ z) := by
  ext i
  fin_cases i <;> simp [ASDGeometry.baseCoordinates,tangentPart,bulkCoord₄,EuclideanSpace.basisFun_apply]

private theorem original_normal_norm_square_is_smooth :
    ContDiff ℝ ∞ (fun z : E4 => ‖ASDGeometry.normalProjection z‖^2) := by
  have h (z : E4) : ‖ASDGeometry.normalProjection z‖^2 = z 2 ^ 2 + z 3 ^ 2 := by
    rw [normal_proj_eq,norm_model2]
    simp [PiLp.single_apply]
  let p₂ : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2
  let p₃ : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 3
  simp_rw [h]
  exact ((p₂.contDiff (n := ∞)).pow 2).add ((p₃.contDiff (n := ∞)).pow 2)

private def originalSquaredRadiusPlateau (R R₁ : ℝ) (z : E4) : ℝ :=
  Real.smoothTransition ((R₁^2 - ‖ASDGeometry.normalProjection z‖^2)/(R₁^2 - R^2))

private theorem original_plateau_is_smooth (R R₁ : ℝ) :
    ContDiff ℝ ∞ (originalSquaredRadiusPlateau R R₁) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub original_normal_norm_square_is_smooth).div_const _)

private theorem original_plateau_positive_bounds (R R₁ : ℝ) (z : E4) :
    0 ≤ originalSquaredRadiusPlateau R R₁ z ∧ originalSquaredRadiusPlateau R R₁ z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem original_plateau_eq_zero_outer {R R₁ : ℝ} (hR : 0 < R) (hRR : R < R₁)
    {z : E4} (h : R₁ ≤ ‖ASDGeometry.normalProjection z‖) :
    originalSquaredRadiusPlateau R R₁ z = 0 := by
  have hsum : 0 < R₁+R := by linarith
  have hprod := mul_pos (sub_pos.mpr hRR) hsum
  have hh : 0 < R₁^2-R^2 := by nlinarith only [hprod]
  have ha : 0 ≤ ‖ASDGeometry.normalProjection z‖+R₁ := by linarith [norm_nonneg (ASDGeometry.normalProjection z)]
  have hneg : R₁^2 - ‖ASDGeometry.normalProjection z‖^2 ≤ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) ha]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hneg hh.le)

private theorem original_plateau_eq_one_inner {R R₁ : ℝ} (hR : 0 < R) (hRR : R < R₁)
    {z : E4} (h : ‖ASDGeometry.normalProjection z‖ ≤ R) :
    originalSquaredRadiusPlateau R R₁ z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsum : 0 < R₁+R := by linarith
  have hprod := mul_pos (sub_pos.mpr hRR) hsum
  have hh : 0 < R₁^2-R^2 := by nlinarith only [hprod]
  have ha : 0 ≤ ‖ASDGeometry.normalProjection z‖+R := by linarith [norm_nonneg (ASDGeometry.normalProjection z)]
  apply (le_div_iff₀ hh).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) ha]

private theorem chart_surface_metric_quadratic_is_continuous
    (b : SmoothMetric (n := 2) E2) :
    Continuous (fun t : E2 × E2 => b.tensor t.1 t.2 t.2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd (i j : Fin 2) : Continuous (fun z : E2 => b.tensor z (e i) (e j)) := by
    exact actual_surface_metric_coordinate_pair_is_continuous b i j
  have he (z v : E2) : b.tensor z v v =
      ∑ i : Fin 2, ∑ j : Fin 2, (v.ofLp i * v.ofLp j) * b.tensor z (e i) (e j) := by
    let t := fun i : Fin 2 => v.ofLp i • e i
    have ht : ∑ i, t i = v := by
      simpa only [t,e,EuclideanSpace.basisFun_repr] using e.sum_repr v
    let Bz : E2 →L[ℝ] E2 →L[ℝ] ℝ := b.tensor z
    let T : E2 := ∑ j, t j
    have hT : T = v := ht
    let ev : E2 →+ ℝ := { toFun := fun x => Bz x T
                          map_zero' := by rw [Bz.map_zero,ContinuousLinearMap.zero_apply]
                          map_add' := fun x y => by rw [Bz.map_add,ContinuousLinearMap.add_apply] }
    calc
      _ = Bz T T := congrArg (fun y : E2 => Bz y y) hT.symm
      _ = ∑ i, Bz (t i) T := map_sum ev t Finset.univ
      _ = _ := Finset.sum_congr rfl fun i _ => by
        calc
          Bz (t i) T = ∑ j, Bz (t i) (t j) := map_sum (Bz (t i)) t Finset.univ
          _ = _ := Finset.sum_congr rfl fun j _ => by
            change Bz (v.ofLp i • e i) (v.ofLp j • e j) = (v.ofLp i * v.ofLp j) * Bz (e i) (e j)
            rw [Bz.map_smul,ContinuousLinearMap.smul_apply,(Bz (e i)).map_smul,smul_eq_mul,smul_eq_mul]
            ring
  have hv (i : Fin 2) : Continuous (fun t : E2 × E2 => t.2.ofLp i) := by
    let c : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact c.continuous.comp continuous_snd
  simp_rw [he]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((hv i).mul (hv j)).mul ((hd i j).comp continuous_fst)

private theorem compact_original_surface_metric_controls_base_vectors
    (b : SmoothMetric (n := 2) E2) (Q : Set E2) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Q, ∀ v : E2, c * ‖v‖^2 ≤ b.tensor z v v := by
  classical
  by_cases hN : Q.Nonempty
  · let X := Q ×ˢ Metric.sphere (0 : E2) 1
    have hK : IsCompact X := hQ.prod (isCompact_sphere _ _)
    have hX : X.Nonempty := hN.prod ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, by
      rw [Metric.mem_sphere,dist_zero_right]
      simp⟩
    let f : E2 × E2 → ℝ := fun t => b.tensor t.1 t.2 t.2
    obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn hX (chart_surface_metric_quadratic_is_continuous b).continuousOn
    have hw₁ : ‖w.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hw.2
    have hw₀ : w.2 ≠ 0 := by intro hz; simp [hz] at hw₁
    refine ⟨f w,b.positive _ _ hw₀,?_⟩
    intro z hz v
    by_cases hv : v = 0
    · let Bz : E2 →L[ℝ] E2 →L[ℝ] ℝ := b.tensor z
      change f w * ‖v‖^2 ≤ Bz v v
      rw [hv,Bz.map_zero,ContinuousLinearMap.zero_apply]
      simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t := ‖v‖⁻¹ • v
      have htt : ‖t‖ = 1 := by simp [t,norm_smul,abs_of_pos hn,ne_of_gt hn]
      have hXt : (z,t) ∈ X := ⟨hz,by simpa only [Metric.mem_sphere,dist_zero_right] using htt⟩
      have ht := mul_le_mul_of_nonneg_right (hmin hXt) (sq_nonneg ‖v‖)
      calc
        f w * ‖v‖^2 ≤ f (z,t) * ‖v‖^2 := ht
        _ = b.tensor z v v := actual_surface_bilinear_positive_scale b z v hv
  · exact ⟨1,zero_lt_one,fun z hz => (hN ⟨z,hz⟩).elim⟩

section NativeSupportedMultiplier
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G

private theorem original_adapted_chart_vectors_exhaust_the_native_tangent
    (C : ASDGeometry.AdaptedNormalChart G) (z : E4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    Function.Surjective (ASDGeometry.normalChartVector G C z hz hn) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := ASDGeometry.normalChartPoint G C z hz hn
  let U := nativePositiveAdaptedDomain C
  let F := nativeAdaptedPhysicalPoint C p
  let R := fun q : P => C.chart.symm q.val
  have hzU : z ∈ U := ⟨hz,(same_chart_normal_radius_positive C hz).mp p.property⟩
  have hFz : F z = p := Subtype.ext (native_adapted_physical_point_original_value C p z hzU)
  have hg : p.val ∈ C.chart.target := C.chart.map_source hz
  have hR : ContMDiffAt I4 I4 ∞ R p := by
    have h := (C.smooth_inverse p.val hg).contMDiffAt (C.chart.open_target.mem_nhds hg)
    exact h.comp p (contMDiff_subtype_val (I := I4) (U := S.completion.complementOpen) (n := ∞)).contMDiffAt
  have hRz : R p = z := C.chart.left_inv hz
  have hF : ContMDiffAt I4 I4 ∞ F (R p) := by
    rw [hRz]
    exact native_adapted_physical_point_smooth_at C p z hzU
  have hRU : ∀ᶠ q in 𝓝 p, R q ∈ U := by
    apply hR.continuousAt.eventually
    rw [hRz]
    exact (native_positive_adapted_domain_open C).mem_nhds hzU
  have hTarget : ∀ᶠ q : P in 𝓝 p, q.val ∈ C.chart.target :=
    continuous_subtype_val.continuousAt.eventually (C.chart.open_target.mem_nhds hg)
  have heq : (F ∘ R) =ᶠ[𝓝 p] (id : P → P) := by
    filter_upwards [hRU,hTarget] with q hq ht
    apply Subtype.ext
    exact (native_adapted_physical_point_original_value C p (R q) hq).trans (C.chart.right_inv ht)
  have hD := mfderiv_comp p (hF.mdifferentiableAt (by simp)) (hR.mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq,mfderiv_id] at hD
  intro v
  let u := mfderiv I4 I4 R p v
  refine ⟨u,?_⟩
  have hv := congrArg (fun L : E4 →L[ℝ] E4 => L v) hD
  change v = mfderiv I4 I4 F (R p) u at hv
  rw [hRz] at hv
  rw [original_native_adapted_chart_differential_reads_true_ambient C p z hzU] at hv
  exact (same_native_normal_model_vector_has_actual_ambient_derivative S C z hz hn u).trans hv.symm

private theorem native_unit_metric_frame_has_own_sq_norm_one (q : P) (i : Fin 4) :
    S.metricData.metric.tensor q (CovariantSobolev.metricFrame S.metricData.metric q i)
      (CovariantSobolev.metricFrame S.metricData.metric q i) = 1 := by
  let g := S.metricData.metric
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let b := CFCMetricReadout.originalMetricONB g q
  have hQ : e.symm (CovariantSobolev.metricFrame g q i) = b i :=
    (congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i).symm
  rw [← PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
  change ‖e.symm (CovariantSobolev.metricFrame g q i)‖ ^ 2 = 1
  rw [hQ]
  simp

end NativeSupportedMultiplier

/-- A genuine tangential bump survives the axis and is smooth on the original
regular complement: it is not a compactly-supported test on the punctured space. -/
def ExpectedB2840OriginalPhysicalTangentialBump : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (surface : Completion.Surface d) (lo hi : Z2) (R R₁ : ℝ),
    let C := S.metricData.normalCharts surface
    lo ≤ hi → 0 < R → R < R₁ → originalCoordinateTube lo hi R₁ ⊆ C.chart.source →
    ∀ (η : Model 2 → ℝ), ContDiff ℝ ∞ η →
    tsupport η ⊆ (WithLp.ofLp : Model 2 → Z2) ⁻¹' Set.Icc lo hi →
    ∃ (ψ : P → ℝ) (Mψ Md : ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
      actualAdaptedTangentialSupport C lo hi ψ ∧
      0 ≤ Mψ ∧ 0 ≤ Md ∧ (∀ p, |ψ p| ≤ Mψ) ∧
      (∀ p ∈ actualNativePuncturedPositiveTube C lo hi R, ∀ i : Fin 4,
        |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ Md) ∧
      (∀ z : Model 4, z ∈ originalCoordinateTube lo hi R →
        ∀ (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        ψ (ASDGeometry.normalChartPoint G C z hz hn) = η (ASDGeometry.baseCoordinates z))

theorem the_original_closed_native_tube_supplies_its_own_tangential_bump_with_bounded_metric_derivative :
    ExpectedB2840OriginalPhysicalTangentialBump.{u} := by
  classical
  intro K d ν omega S hS G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro surface lo hi R R₁ C hlo hR hRR hC₁ η hη hsupp
  let I := (WithLp.ofLp : E2 → Z2) ⁻¹' Set.Icc lo hi
  let qι : P → Completion.Ambient d := Subtype.val
  let zφ : P → E4 := C.chart.symm ∘ qι
  let w : E4 → ℝ := fun z => η (ASDGeometry.baseCoordinates z) * originalSquaredRadiusPlateau R R₁ z
  let V : Set P := actualAdaptedRegularChart C
  let ψ : P → ℝ := V.indicator (w ∘ zφ)
  let Q := originalCoordinateTube lo hi R₁
  let H : Set P := qι ⁻¹' (C.chart '' Q)
  have hC : originalCoordinateTube lo hi R ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hRR.le).trans hC₁
  have hcI : IsCompact I := by
    have hI : I = sourceCoord₂.symm '' Set.Icc lo hi := by
      ext z
      exact (sourceCoord₂.image_symm_eq_preimage _).symm ▸ Iff.rfl
    rw [hI]
    exact isCompact_Icc.image sourceCoord₂.symm.continuous
  have hH : IsClosed H := by
    have hA := (coordinate_tube_compact lo hi R₁).image_of_continuousOn (C.chart.continuousOn.mono hC₁)
    letI := G.ambientT2
    exact hA.isClosed.preimage continuous_subtype_val
  have hV : IsOpen V := C.chart.open_target.preimage continuous_subtype_val
  have hηk {y : E2} (h : η y ≠ 0) : y ∈ I := hsupp (subset_closure h)
  have hin (p : P) (hp : p ∈ V) : ψ p = w (zφ p) := Set.indicator_of_mem hp _
  have hout (p : P) (hp : p ∉ V) : ψ p = 0 := Set.indicator_of_notMem hp _
  have hNonzero (p : P) (hp : ψ p ≠ 0) :
      p ∈ V ∧ zφ p ∈ Q := by
    have hv : p ∈ V := by
      by_contra hg
      exact hp (hout p hg)
    rw [hin p hv] at hp
    have he : η (ASDGeometry.baseCoordinates (zφ p)) ≠ 0 := fun e => hp (by simp [w,e])
    have hr : ‖ASDGeometry.normalProjection (zφ p)‖ ≤ R₁ := by
      by_contra h
      exact hp (by simp [w,original_plateau_eq_zero_outer hR hRR (le_of_lt (lt_of_not_ge h))])
    refine ⟨hv,(tube_membership lo hi R₁ (zφ p)).2 ⟨?_,hr⟩⟩
    simpa only [I,mem_preimage,original_tangential_rectangle_coordinates] using hηk he
  have hT : actualAdaptedTangentialSupport C lo hi ψ := fun p hp =>
    ⟨(hNonzero p hp).1,((tube_membership lo hi R₁ (zφ p)).1 (hNonzero p hp).2).1⟩
  have hOutH (p : P) (hp : p ∉ H) : ψ p = 0 := by
    by_contra h
    obtain ⟨hv,hm⟩ := hNonzero p h
    exact hp ⟨zφ p,hm,C.chart.right_inv hv⟩
  have hHV : H ⊆ V := by
    intro p hp
    rcases hp with ⟨z,hz,hp⟩
    change qι p ∈ C.chart.target
    rw [← hp]
    exact C.chart.map_source (hC₁ hz)
  have hw : ContDiff ℝ ∞ w := by
    apply ContDiff.mul
    · simpa only [Function.comp_def,nativeBaseCoordsLinear_apply] using hη.comp nativeBaseCoordsLinear.contDiff
    · exact original_plateau_is_smooth R R₁
  have hψ : ContMDiff I4 IR ∞ ψ := by
    intro p
    by_cases h : p ∈ V
    · have hz : ContMDiffAt I4 I4 ∞ zφ p :=
        ((C.smooth_inverse p.val h).contMDiffAt (C.chart.open_target.mem_nhds h)).comp p
          (contMDiff_subtype_val (I := I4) (U := G.complementOpen) (n := ∞)).contMDiffAt
      have hh : ψ =ᶠ[𝓝 p] w ∘ zφ := by
        filter_upwards [hV.mem_nhds h] with q hq
        exact hin q hq
      exact (hw.contMDiff.contMDiffAt.comp p hz).congr_of_eventuallyEq hh
    · have hh : ψ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        have hOut : p ∈ Hᶜ := fun hp => h (hHV hp)
        filter_upwards [hH.isOpen_compl.mem_nhds hOut] with q hq
        exact hOutH q hq
      exact (contMDiffAt_const : ContMDiffAt I4 IR ∞ (fun _ : P => (0 : ℝ)) p).congr_of_eventuallyEq hh
  have hRead (z : E4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (hr : ‖ASDGeometry.normalProjection z‖ ≤ R) :
      ψ (ASDGeometry.normalChartPoint G C z hz hn) = η (ASDGeometry.baseCoordinates z) := by
    rw [hin _ (C.chart.map_source hz)]
    change w (C.chart.symm (C.chart z)) = _
    rw [C.chart.left_inv hz]
    simp [w,original_plateau_eq_one_inner hR hRR hr]
  obtain ⟨Mη,hMη⟩ := hcI.bddAbove_image hη.continuous.abs.continuousOn
  have hηAll (y : E2) : |η y| ≤ max 0 Mη := by
    by_cases h : η y = 0
    · simpa [h] using le_max_left (0:ℝ) Mη
    · exact (hMη ⟨y,hηk h,rfl⟩).trans (le_max_right _ _)
  have hbψ (p : P) : |ψ p| ≤ max 0 Mη := by
    by_cases h : p ∈ V
    · rw [hin p h,show w (zφ p) = _ from rfl,abs_mul]
      obtain ⟨ha,hb⟩ := original_plateau_positive_bounds R R₁ (zφ p)
      rw [abs_of_nonneg ha]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (hηAll _)
    · rw [hout p h,abs_zero]
      exact le_max_left _ _
  let b := S.metricData.surfaceMetrics surface
  obtain ⟨c,hc,hcV⟩ := compact_original_surface_metric_controls_base_vectors b I hcI
  obtain ⟨MD,hMD⟩ := hcI.bddAbove_image
    (hη.continuous_fderiv (by simp)).norm.continuousOn
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  let Kd := (max 0 MD) / Real.sqrt c
  have hKd : 0 ≤ Kd := div_nonneg (le_max_left _ _) hsqrt.le
  refine ⟨ψ,max 0 Mη,Kd,hψ,hT,le_max_left _ _,hKd,hbψ,?_,?_⟩
  · intro p hp i
    have hh := (actual_punctured_positive_tube_has_its_original_chart_and_radius C lo hi R hR hC p).1 hp
    obtain ⟨hreg,hcoords,hp0,hpR⟩ := hh
    let z := zφ p
    have hz : z ∈ C.chart.source := C.chart.map_target hreg
    have hr : ‖ASDGeometry.normalProjection z‖ < R := hpR
    have hzpos : 0 < ‖ASDGeometry.normalProjection z‖ := hp0
    have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := by
      rintro ⟨h₂,h₃⟩
      rw [normal_proj_eq,h₂,h₃,zero_smul,zero_smul,add_zero,norm_zero] at hzpos
      exact lt_irrefl _ hzpos
    have hpz : ASDGeometry.normalChartPoint G C z hz hn = p :=
      Subtype.ext (C.chart.right_inv hreg)
    rw [← hpz]
    let p' := ASDGeometry.normalChartPoint G C z hz hn
    let U := CovariantSobolev.metricFrame S.metricData.metric p' i
    obtain ⟨u,hu⟩ := original_adapted_chart_vectors_exhaust_the_native_tangent S C z hz hn U
    have hI : ASDGeometry.baseCoordinates z ∈ I := by
      change tangentPart (bulkCoord₄ z) ∈ Icc lo hi at hcoords
      change (ASDGeometry.baseCoordinates z).ofLp ∈ Icc lo hi
      rw [original_tangential_rectangle_coordinates]
      exact hcoords
    have hG := hS.metric.2.1.2.2 surface z hz hn u u
    rw [hu,native_unit_metric_frame_has_own_sq_norm_one S p' i] at hG
    let v := ASDGeometry.baseCoordinates u
    have hcomp : b.tensor (ASDGeometry.baseCoordinates z) v v ≤ 1 := by
      rw [hG]
      unfold ASDGeometry.coneTensor
      let Rterm := ASDGeometry.radialCoefficient z u
      let Nterm := ASDGeometry.angularCoefficient z u +
        S.metricData.normalConnections surface (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)
      let W := (ASDGeometry.normalRadius z)^2 / (ν : ℝ)^2
      change b.tensor (ASDGeometry.baseCoordinates z) v v ≤
        b.tensor (ASDGeometry.baseCoordinates z) v v + Rterm*Rterm + W*Nterm*Nterm
      refine (le_add_of_nonneg_right (mul_self_nonneg Rterm)).trans (le_add_of_nonneg_right ?_)
      rw [mul_assoc]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_self_nonneg Nterm)
    have hnv : ‖v‖ ≤ 1 / Real.sqrt c := by
      apply (le_div_iff₀ hsqrt).2
      have h := Real.sqrt_le_sqrt ((hcV _ hI v).trans hcomp)
      simpa only [Real.sqrt_mul hc.le,Real.sqrt_sq (norm_nonneg v),Real.sqrt_one,mul_comm] using h
    let F := nativeAdaptedPhysicalPoint C p'
    have hzdom : z ∈ nativePositiveAdaptedDomain C := ⟨hz,hzpos⟩
    have hFp : F z = p' := Subtype.ext (native_adapted_physical_point_original_value C p' z hzdom)
    have hF := (native_adapted_physical_point_smooth_at C p' z hzdom).mdifferentiableAt (by simp)
    have hLoc : (ψ ∘ F) =ᶠ[𝓝 z] η ∘ nativeBaseCoordsLinear := by
      have hbelow := (isOpen_lt ASDGeometry.normalProjection.continuous.norm continuous_const).mem_nhds hr
      filter_upwards [(native_positive_adapted_domain_open C).mem_nhds hzdom,hbelow] with a ha hb'
      have hnone : ¬ (a 2 = 0 ∧ a 3 = 0) := by
        rintro ⟨h₂,h₃⟩
        have hx : 0 < ‖ASDGeometry.normalProjection a‖ := ha.2
        rw [normal_proj_eq,h₂,h₃,zero_smul,zero_smul,add_zero,norm_zero] at hx
        exact lt_irrefl _ hx
      have eqP : F a = ASDGeometry.normalChartPoint G C a ha.1 hnone :=
        Subtype.ext (native_adapted_physical_point_original_value C p' a ha)
      change ψ (F a) = η (nativeBaseCoordsLinear a)
      rw [eqP,hRead a ha.1 hnone hb'.le,nativeBaseCoordsLinear_apply]
    have hChain := mfderiv_comp z ((hψ (F z)).mdifferentiableAt (by simp)) hF
    have hηf := ((hη.differentiable (by simp)) (nativeBaseCoordsLinear z)).hasFDerivAt
    have hf : HasFDerivAt (ψ ∘ F)
        ((fderiv ℝ η (nativeBaseCoordsLinear z)).comp nativeBaseCoordsLinear) z := by
      have hOld := hηf.comp z nativeBaseCoordsLinear.hasFDerivAt
      first | exact hOld.congr_of_eventuallyEq hLoc | exact hOld.congr_of_eventuallyEq hLoc.symm
    have hlmf : mfderiv I4 IR (ψ ∘ F) z =
        (fderiv ℝ η (nativeBaseCoordsLinear z)).comp nativeBaseCoordsLinear := by
      exact actual_model_manifold_derivative_is_fixed_real_germ_derivative (ψ ∘ F) _ z hf
    rw [hlmf] at hChain
    have hApply := congrArg (fun L : E4 →L[ℝ] ℝ => L u) hChain
    have hFL : mfderiv I4 I4 F z u = U := by
      have hN := congrArg (fun L : E4 →L[ℝ] E4 => L u)
        (original_native_adapted_chart_differential_reads_true_ambient C p' z hzdom)
      exact hN.trans ((same_native_normal_model_vector_has_actual_ambient_derivative S C z hz hn u).symm.trans hu)
    have hDer : mvfderiv I4 ψ p' U = fderiv ℝ η (ASDGeometry.baseCoordinates z) v := by
      let J : P → (E4 →L[ℝ] ℝ) := fun p => mvfderiv I4 ψ p
      have hCal : J (F z) = J p' := congrArg J hFp
      have heq : J (F z) (mfderiv I4 I4 F z u) = J p' U :=
        congrArg₂ (fun L : E4 →L[ℝ] ℝ => fun q : E4 => L q) hCal hFL
      change fderiv ℝ η (nativeBaseCoordsLinear z) (nativeBaseCoordsLinear u) =
        J (F z) (mfderiv I4 I4 F z u) at hApply
      have hh := hApply.trans heq
      rw [nativeBaseCoordsLinear_apply,nativeBaseCoordsLinear_apply] at hh
      exact hh.symm
    rw [hDer,← Real.norm_eq_abs]
    refine ((fderiv ℝ η (ASDGeometry.baseCoordinates z)).le_opNorm v).trans ?_
    have huD : ‖fderiv ℝ η (ASDGeometry.baseCoordinates z)‖ ≤ max 0 MD :=
      (hMD ⟨_,hI,rfl⟩).trans (le_max_right _ _)
    exact (mul_le_mul huD hnv (norm_nonneg _) (le_max_left _ _)).trans_eq (by simp [Kd,div_eq_mul_inv])
  · intro z hz hSource hn
    exact hRead z hSource hn ((tube_membership lo hi R z).1 hz).2

end OriginalPhysicalTestGeometry

end KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
