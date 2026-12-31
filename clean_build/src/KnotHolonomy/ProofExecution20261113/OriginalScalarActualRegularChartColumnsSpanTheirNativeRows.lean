import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsHaveTheirActualGlobalForms

noncomputable section
open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarActualRegularChartColumnsSpanTheirNativeRows
universe u

def ExpectedWholeB2299 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := Model 4;
  let B := E [⋀^Fin 2]→L[ℝ] ℝ;
  let V := EuclideanSpace ℝ (Fin 6);
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame S.metricData.metric q i;
  ∃ b : Fin 6 → B,
    (∀ i k : Fin 6,
      b i ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
        EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)] =
        if i = k then 1 else 0) ∧
    ∀ p : P,
      let chart := extChartAt (𝓡 4) p;
      let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,E) (fun x : P => chart x) q;
      let column := fun (i : Fin 6) (q : P) =>
        (WithLp.toLp 2 (fun k : Fin 6 =>
          b i ![j q (e q (ASDGeometry.pairFirst k)), j q (e q (ASDGeometry.pairSecond k))]) : V);
      (∀ q : P, q ∈ chart.source → Submodule.span ℝ (range (fun i => column i q)) = ⊤) ∧
      ∀ (f : P → ℝ) (i : Fin 6),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ((⊤ : ENat) : WithTop ENat) f →
        HasCompactSupport f → tsupport f ⊆ chart.source →
        ∃ a : E → B,
          ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ chart '' tsupport f ∧
          tsupport a ⊆ chart.target ∧
          ∀ z : E, z ∈ chart.target → a z = f (chart.symm z) • b i


set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open KnotHolonomy.ProofExecution20261113
open scoped Matrix MatrixOrder

open private modelTwoFormBasis modelTwoFormBasis_read axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private alternating_pair_expansion pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
open private actual_chart_derivative_on_its_frame from
  KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsHaveTheirActualGlobalForms

set_option linter.style.haveILetI false

private abbrev Four := Model 4
private abbrev Six := EuclideanSpace ℝ (Fin 6)
private abbrev TwoForm := Four [⋀^Fin 2]→L[ℝ] ℝ
private abbrev pair (v : Fin 4 → Four) (i : Fin 6) : Fin 2 → Four :=
  ![v (ASDGeometry.pairFirst i), v (ASDGeometry.pairSecond i)]

private theorem model_axis_eq (i : Fin 4) : EuclideanSpace.basisFun (Fin 4) ℝ i = axis i := by
  simp only [axis, EuclideanSpace.basisFun_apply]

private def model_form_of_rows (r : Fin 6 → ℝ) : TwoForm :=
  ∑ i : Fin 6, r i • modelTwoFormBasis i

private theorem model_form_of_rows_read (r : Fin 6 → ℝ) (k : Fin 6) :
    model_form_of_rows r (pair axis k) = r k := by
  simp only [model_form_of_rows, pair, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, modelTwoFormBasis_read, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem model_form_reconstruct (T : TwoForm) :
    model_form_of_rows (fun k => T (pair axis k)) = T := by
  let C := model_form_of_rows (fun k => T (pair axis k))
  have hRow (k : Fin 6) : C (pair axis k) = T (pair axis k) :=
    model_form_of_rows_read _ k
  have hAll (i j : Fin 4) : C ![axis i, axis j] = T ![axis i, axis j] := by
    rw [alternating_pair_expansion C axis i j, alternating_pair_expansion T axis i j]
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun t : ℝ => pairSign i j k • t) (hRow k))
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
  intro a
  change C (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)) =
    T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))
  have h : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (a j)) =
      ![axis (a 0), axis (a 1)] := by
    funext j
    fin_cases j
    · exact model_axis_eq _
    · exact model_axis_eq _
  rw [h]
  exact hAll _ _

private theorem model_columns_span (v : Module.Basis (Fin 4) ℝ Four) :
    Submodule.span ℝ (range (fun i : Fin 6 =>
      (WithLp.toLp 2 (fun k : Fin 6 => modelTwoFormBasis i (pair v k)) : Six))) = ⊤ := by
  let L : Four ≃L[ℝ] Four :=
    (v.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Equiv.refl (Fin 4))).toContinuousLinearEquiv
  have hL (i : Fin 4) : L (v i) = axis i := by
    change v.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Equiv.refl (Fin 4)) (v i) = _
    rw [Module.Basis.equiv_apply]
    exact model_axis_eq i
  let read : TwoForm →ₗ[ℝ] Six :=
    (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi (fun k : Fin 6 =>
        (ContinuousAlternatingMap.apply ℝ Four ℝ (pair v k)).toLinearMap))
  apply top_unique
  intro r _
  let T : TwoForm := (model_form_of_rows (fun i => r i)).compContinuousLinearMap L.toContinuousLinearMap
  have hT : read T = r := by
    apply PiLp.ext
    intro k
    change T (pair v k) = r k
    change (model_form_of_rows (fun i => r i)).compContinuousLinearMap L.toContinuousLinearMap (pair v k) = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have he : (L.toContinuousLinearMap : Four → Four) ∘ pair v k = pair axis k := by
      funext j
      fin_cases j
      · exact hL _
      · exact hL _
    rw [he]
    exact model_form_of_rows_read _ k
  rw [← hT, ← model_form_reconstruct T]
  change read (∑ i : Fin 6, T (pair axis i) • modelTwoFormBasis i) ∈ _
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i, rfl⟩

section RegularChart

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Four M] [IsManifold (𝓡 4) ∞ M]

private theorem actual_chart_differential_isInvertible (p q : M)
    (hq : q ∈ (extChartAt (𝓡 4) p).source) :
    (mfderiv (𝓡 4) 𝓘(ℝ,Four) (fun x : M => extChartAt (𝓡 4) p x) q).IsInvertible := by
  let chart := extChartAt (𝓡 4) p
  let z := chart q
  have hz : z ∈ chart.target := chart.map_source hq
  have hLeft : chart.symm z = q := chart.left_inv hq
  let J : Four →L[ℝ] Four := mfderiv (𝓡 4) 𝓘(ℝ,Four) (fun x : M => chart x) (chart.symm z)
  have hFrame (i : Fin 4) : J (chartFrame p z i) = EuclideanSpace.basisFun (Fin 4) ℝ i :=
    actual_chart_derivative_on_its_frame p z hz i
  have hSurj : Function.Surjective J := by
    intro y
    refine ⟨∑ i : Fin 4, y i • chartFrame p z i, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hFrame]
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
  have hInj : Function.Injective J :=
    (LinearMap.injective_iff_surjective (f := J.toLinearMap)).2 hSurj
  let Q := (LinearEquiv.ofBijective J.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv
  refine ⟨Q, ?_⟩
  change Q.toContinuousLinearMap = mfderiv (𝓡 4) 𝓘(ℝ,Four) (fun x : M => chart x) q
  rw [← hLeft]
  rfl

private theorem chart_supported_probe (p : M) (b : TwoForm) (f : M → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ((⊤ : ENat) : WithTop ENat) f)
    (hfCompact : HasCompactSupport f) (hfSource : tsupport f ⊆ (extChartAt (𝓡 4) p).source) :
    let chart := extChartAt (𝓡 4) p
    ∃ a : Four → TwoForm, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      tsupport a ⊆ chart '' tsupport f ∧ tsupport a ⊆ chart.target ∧
      ∀ z : Four, z ∈ chart.target → a z = f (chart.symm z) • b := by
  classical
  intro chart
  let C := chart '' tsupport f
  let a (z : Four) : TwoForm := if z ∈ chart.target then f (chart.symm z) • b else 0
  have hChart : ContinuousOn chart chart.source := continuousOn_extChartAt (I := 𝓡 4) p
  have hC : IsCompact C := hfCompact.image_of_continuousOn (hChart.mono hfSource)
  have hCTarget : C ⊆ chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact chart.map_source (hfSource hx)
  have hOn (z : Four) (hz : z ∈ chart.target) : a z = f (chart.symm z) • b := ite_eq_left hz
  have hOff (z : Four) (hz : z ∉ C) : a z = 0 := by
    by_cases hTarget : z ∈ chart.target
    · have h : chart.symm z ∉ tsupport f :=
        fun hs => hz ⟨chart.symm z, hs, chart.right_inv hTarget⟩
      rw [hOn z hTarget, image_eq_zero_of_notMem_tsupport h, zero_smul]
    · exact ite_eq_right hTarget
  have hSupp : tsupport a ⊆ C :=
    closure_minimal (fun z hz => by by_contra h; exact hz (hOff z h)) hC.isClosed
  have hCompact : HasCompactSupport a := hC.of_isClosed_subset isClosed_closure hSupp
  have hTargetOpen : IsOpen chart.target := isOpen_extChartAt_target p
  have hSmoothTarget : ContDiffOn ℝ ∞ a chart.target := by
    have hSmooth : ContDiffOn ℝ ∞ (fun z : Four => f (chart.symm z)) chart.target :=
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
    exact (hSmooth.smul_const b).congr hOn
  refine ⟨a, contDiff_iff_contDiffAt.mpr ?_, hCompact, hSupp, hSupp.trans hCTarget, hOn⟩
  intro z
  by_cases hz : z ∈ chart.target
  · exact (hSmoothTarget z hz).contDiffAt (hTargetOpen.mem_nhds hz)
  · have hzC : z ∉ C := fun ht => hz (hCTarget ht)
    apply (contDiffAt_const (c := (0 : TwoForm))).congr_of_eventuallyEq
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hzC] with x hx
    exact hOff x hx

end RegularChart

/-- The original six scalar coordinate wedges span the actual metric-frame
readouts, and compact scalar bumps give the same global chart probes. -/
theorem the_original_scalar_actual_regular_chart_columns_span_their_native_rows :
    ExpectedWholeB2299.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E B V e
  refine ⟨modelTwoFormBasis, ?_, ?_⟩
  · intro i k
    rw [model_axis_eq, model_axis_eq]
    exact modelTwoFormBasis_read i k
  · intro p chart j column
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨J, hJ⟩ := actual_chart_differential_isInvertible p q hq
      let metricBasis : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
        (CFCMetricReadout.originalMetricONB S.metricData.metric q).toBasis.map
          (PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q)
      let v : Module.Basis (Fin 4) ℝ Four := metricBasis.map J.toLinearEquiv
      have hv (i : Fin 4) : v i = j q (e q i) := by
        change J (PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q
          (CFCMetricReadout.originalMetricONB S.metricData.metric q i)) = _
        rw [congrFun (CFCMetricReadout.originalMetricONB_full_value S.metricData.metric q) i,
          LinearEquiv.apply_symm_apply]
        exact DFunLike.congr_fun hJ _
      change Submodule.span ℝ (range (fun i : Fin 6 =>
        (WithLp.toLp 2 (fun k : Fin 6 => modelTwoFormBasis i
          ![j q (e q (ASDGeometry.pairFirst k)), j q (e q (ASDGeometry.pairSecond k))]) : Six))) = ⊤
      simp_rw [← hv]
      exact model_columns_span v
    · intro f i hf hc hs
      exact chart_supported_probe p (modelTwoFormBasis i) f hf hc hs


end KnotHolonomy.ProofExecution20261113.OriginalScalarActualRegularChartColumnsSpanTheirNativeRows
