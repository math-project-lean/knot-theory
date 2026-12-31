import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation

universe u

#eval IO.eprintln "B1036:START:NOT_PASS"

open scoped InnerProductSpace Matrix
open CovariantSobolev
open ChartMetricCoefficients ChartLeviCivita

private abbrev E := Model 4
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev b := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev dir (f : E → ℝ) (j : Fin 4) (z : E) : ℝ := fderiv ℝ f z (b j)

private def determinantRows : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin 4 → ℝ) ℝ :=
  ⟨(Matrix.detRowAlternating : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ).toMultilinearMap, by
    change Continuous (fun A : Fin 4 → Fin 4 → ℝ => Matrix.det A)
    simp_rw [Matrix.det_apply']
    fun_prop⟩

private theorem det_rows_to_trace (A D : Mat) (hA : A⁻¹ * A = 1) :
    (∑ i : Fin 4, (A.updateRow i (D i)).det) = A.det * Matrix.trace (A⁻¹ * D) := by
  have hDA : D = (D * A⁻¹) * A := by rw [Matrix.mul_assoc, hA, mul_one]
  have hRow (i : Fin 4) : D i = ∑ j : Fin 4, (D * A⁻¹) i j • A j := by
    funext k
    have h := congrArg (fun M : Mat => M i k) hDA
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  calc
    _ = ∑ i : Fin 4, (D * A⁻¹) i i * A.det := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hRow i]
      exact Matrix.det_updateRow_sum A i (fun j => (D * A⁻¹) i j)
    _ = A.det * Matrix.trace (A⁻¹ * D) := by
      rw [← Matrix.trace_mul_comm D A⁻¹, ← Finset.sum_mul, Matrix.trace, mul_comm]
      rfl

private theorem derivative_of_determinant (G : E → Mat) (z : E)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) z)
    (hInv : (G z)⁻¹ * G z = 1) :
    DifferentiableAt ℝ (fun y => (G y).det) z ∧
      ∀ v : E, fderiv ℝ (fun y => (G y).det) z v =
        (G z).det * Matrix.trace
          ((G z)⁻¹ * Matrix.of (fun i j => fderiv ℝ (fun y => G y i j) z v)) := by
  let D (i : Fin 4) : E →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun j => fderiv ℝ (fun y => G y i j) z
  have hRows (i : Fin 4) : HasFDerivAt (fun y j => G y i j) (D i) z :=
    hasFDerivAt_pi.mpr fun j => (hG i j).hasFDerivAt
  have hDet := HasFDerivAt.multilinear_comp determinantRows hRows
  change HasFDerivAt (fun y => (G y).det)
    (∑ i : Fin 4, (determinantRows.toContinuousLinearMap (G z) i).comp (D i)) z at hDet
  refine ⟨hDet.differentiableAt, fun v => ?_⟩
  rw [hDet.fderiv, sum_apply]
  change (∑ i : Fin 4, ((G z).updateRow i (D i v)).det) = _
  exact det_rows_to_trace (G z) (Matrix.of (fun i j => fderiv ℝ (fun y => G y i j) z v)) hInv

private theorem trace_of_christoffel_expression (I : Mat) (D : Fin 4 → Mat)
    (hI : ∀ i l, I i l = I l i) (hD : ∀ j i l, D j i l = D j l i) (j : Fin 4) :
    (∑ i : Fin 4, (1 / 2 : ℝ) * ∑ l : Fin 4,
      I i l * (D i l j + D j i l - D l i j)) =
      (1 / 2 : ℝ) * Matrix.trace (I * D j) := by
  have hCancel :
      (∑ i : Fin 4, ∑ l : Fin 4, I i l * D l i j) =
        ∑ i : Fin 4, ∑ l : Fin 4, I i l * D i l j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    rw [hI l i]
  rw [← Finset.mul_sum]
  apply congrArg ((1 / 2 : ℝ) * ·)
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hCancel,
    add_sub_cancel_left, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [hD j i l]

#eval IO.eprintln "B1036:JACOBI_AND_CHRISTOFFEL_TRACE:NOT_PASS"

private theorem density_directional :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk},
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (z : E),
        z ∈ (extChartAt (𝓡 4) a).target → ∀ j : Fin 4,
        dir (AdjointCoordinateDensity.density G g a) j z =
          AdjointCoordinateDensity.density G g a z * ∑ i : Fin 4, christoffel g a z i i j := by
  intro K disk G
  let := G.ambientCharts
  let := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a z hz j
  let M := chartMetric g a
  let D (j : Fin 4) : Mat := Matrix.of (fun i l => dir (fun y => M y i l) j z)
  have hD (j i l : Fin 4) : D j i l = D j l i := by
    have hEq : (fun y => M y i l) = (fun y => M y l i) := funext fun y =>
      chartMetric_symmetric g a y i l
    change dir (fun y => M y i l) j z = dir (fun y => M y l i) j z
    rw [hEq]
  have hInvSym (i l : Fin 4) : (M z)⁻¹ i l = (M z)⁻¹ l i := by
    have hT : (M z).transpose = M z := by ext i l; exact chartMetric_symmetric g a z l i
    have h := (Matrix.transpose_nonsing_inv (M z)).trans (congrArg Inv.inv hT)
    exact (congrArg (fun A : Mat => A l i) h)
  have hΓ : (∑ i : Fin 4, christoffel g a z i i j) =
      (1 / 2 : ℝ) * Matrix.trace ((M z)⁻¹ * D j) :=
    trace_of_christoffel_expression (M z)⁻¹ D hInvSym hD j
  have hDiff : ∀ i l, DifferentiableAt ℝ (fun y => M y i l) z := by
    intro i l
    exact (((chartMetric_smooth g a i l) z hz).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hDet := derivative_of_determinant M z hDiff (chartMetric_inverse_mul g a z hz)
  have hPos : 0 < (M z).det := (chartMetric_posDef g a z hz).det_pos
  have hRoot := hDet.1.hasFDerivAt.sqrt hPos.ne'
  rw [AdjointCoordinateDensity.density_full_value, AdjointCoordinateDensity.chartMetricGram_eq_chartMetric]
  change fderiv ℝ (fun y => Real.sqrt (M y).det) z (b j) =
    Real.sqrt (M z).det * ∑ i : Fin 4, christoffel g a z i i j
  rw [hRoot.fderiv, smul_apply, smul_eq_mul, hDet.2, hΓ]
  change (1 / (2 * Real.sqrt (M z).det)) * ((M z).det * Matrix.trace ((M z)⁻¹ * D j)) =
    Real.sqrt (M z).det * (1 / 2 * Matrix.trace ((M z)⁻¹ * D j))
  have hSqrtPos := Real.sqrt_pos.2 hPos
  field_simp [hSqrtPos.ne']
  calc
    _ = (Real.sqrt (M z).det)^2 * Matrix.trace ((M z)⁻¹ * D j) := by rw [Real.sq_sqrt hPos.le]
    _ = _ := by ring

#eval IO.eprintln "B1036:SAME_DENSITY_DERIVATIVE:NOT_PASS"


private abbrev divExpression (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (v : E → E) (z : E) : ℝ :=
  ∑ i : Fin 4, (dir (fun y => v y i) i z + ∑ j : Fin 4, Γ z i i j * v z j)

private theorem weighted_pointwise {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} {v : E → E} {Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ U) (hv : ContDiffOn ℝ ∞ v U)
    (hTrace : ∀ z ∈ U, ∀ j, dir ρ j z = ρ z * ∑ i : Fin 4, Γ z i i j)
    {z : E} (hz : z ∈ U) :
    ρ z * divExpression Γ v z = ∑ i : Fin 4, dir (fun y => ρ y * v y i) i z := by
  have hp (i : Fin 4) :
      dir (fun y => ρ y * v y i) i z = ρ z * dir (fun y => v y i) i z + dir ρ i z * v z i := by
    have hρd := ((hρ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hvd := ((hv z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hc := (EuclideanSpace.proj i).differentiableAt.comp z hvd
    change DifferentiableAt ℝ (fun y => v y i) z at hc
    change fderiv ℝ (fun y => ρ y * v y i) z (b i) = _
    have hmul := (hρd.hasFDerivAt.mul hc.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => ρ y * v y i) z = _ at hmul
    rw [hmul]
    simp only [dir, add_apply, smul_apply, smul_eq_mul]
    ring
  have hSwap :
      (∑ i : Fin 4, ∑ j : Fin 4, Γ z i i j * v z j) =
        ∑ j : Fin 4, (∑ i : Fin 4, Γ z i i j) * v z j := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  calc
    _ = ρ z * (∑ i : Fin 4, dir (fun y => v y i) i z) +
        ρ z * (∑ i : Fin 4, ∑ j : Fin 4, Γ z i i j * v z j) := by
      rw [divExpression, Finset.sum_add_distrib, mul_add]
    _ = ρ z * (∑ i : Fin 4, dir (fun y => v y i) i z) +
        ρ z * (∑ j : Fin 4, (∑ i : Fin 4, Γ z i i j) * v z j) := by rw [hSwap]
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hp, hTrace z hz i]
      ring

private theorem coordinate_of_density_extension {U : Set E} {ρ : E → ℝ} {v : E → E}
    (hU : IsOpen U) {z : E} (hz : z ∈ U) (i : Fin 4) :
    dir (fun y => (U.indicator (fun r => ρ r • v r) y) i) i z =
      dir (fun y => ρ y * v y i) i z := by
  have hEq : (fun y => (U.indicator (fun r => ρ r • v r) y) i) =ᶠ[𝓝 z]
      (fun y => ρ y * v y i) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [indicator_of_mem hy]
    rfl
  exact congrArg (fun L : E →L[ℝ] ℝ => L (b i)) (hEq.fderiv_eq (𝕜 := ℝ))

private theorem smooth_density_extension {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {ρ : E → ℝ} {v : E → E} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hv : ContDiffOn ℝ ∞ v U) (hZero : ∀ z ∈ U, z ∉ K → v z = 0) :
    ContDiff ℝ ∞ (U.indicator (fun z => ρ z • v z)) ∧
      tsupport (U.indicator (fun z => ρ z • v z)) ⊆ K := by
  classical
  let F := U.indicator (fun z => ρ z • v z)
  have hOff (z : E) (hz : z ∉ K) : F z = 0 := by
    by_cases h : z ∈ U
    · rw [show F z = ρ z • v z from indicator_of_mem h _, hZero z h hz, smul_zero]
    · exact indicator_of_notMem h _
  have hSupp : tsupport F ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    by_contra hn
    exact hz (hOff z hn)
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hSupp⟩
  by_cases hz : z ∈ U
  · apply ((hρ.smul hv) z hz).contDiffAt (hU.mem_nhds hz) |>.congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 z, y ∈ U := hU.mem_nhds hz
    exact hNear.mono fun _ hy => indicator_of_mem hy _
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : E)) z).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 z, y ∉ K :=
      hK.isClosed.isOpen_compl.mem_nhds (fun h => hz (hKU h))
    exact hNear.mono fun y hy => hOff y hy

private abbrev flatDiv (F : E → E) (z : E) : ℝ :=
  ∑ i : Fin 4, (fderiv ℝ F z (b i)) i

private theorem flatDiv_coordinates {F : E → E} {z : E} (hF : DifferentiableAt ℝ F z) :
    flatDiv F z = ∑ i : Fin 4, dir (fun y => F y i) i z := by
  apply Finset.sum_congr rfl
  intro i _
  let pr : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have he := (pr.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => F y i) z = _ at he
  change (fderiv ℝ F z (b i)) i = fderiv ℝ (fun y => F y i) z (b i)
  rw [he]
  rfl

private theorem flatDiv_compact_integral {F : E → E} (hF : ContDiff ℝ ∞ F)
    {K : Set E} (hK : IsCompact K) (hSupp : tsupport F ⊆ K) :
    Integrable (flatDiv F) (volume : Measure E) ∧
      (∀ z ∉ K, flatDiv F z = 0) ∧ (∫ z, flatDiv F z ∂(volume : Measure E)) = 0 := by
  have hFDer : Continuous (fderiv ℝ F) := (hF.fderiv_right (m := 0) (by simp)).continuous
  have hCon : Continuous (flatDiv F) := by
    apply continuous_finsetSum
    intro i _
    exact (EuclideanSpace.proj i).continuous.comp (hFDer.clm_apply continuous_const)
  have hVanish (z : E) (hz : z ∉ K) : flatDiv F z = 0 := by
    have he := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := F) (x := z) fun h => hz (hSupp h)
    simp [flatDiv, he]
  have hCompact : HasCompactSupport (flatDiv F) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro z hz
    by_contra hn
    exact hz (hVanish z hn)
  refine ⟨hCon.integrable_of_hasCompactSupport hCompact, hVanish, ?_⟩
  have hFcompact : HasCompactSupport F := hK.of_isClosed_subset (isClosed_tsupport F) hSupp
  have hZero := S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
    F (hF.of_le (by simp)) hFcompact
  simpa only [flatDiv, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using hZero

#eval IO.eprintln "B1036:ACTUAL_COMPACT_CHART_DIVERGENCE:NOT_PASS"


theorem same_original_chart_native_divergence_integrates_to_zero_in_its_metric_volume :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let d := fun (f : Model 4 → ℝ) (j : Fin 4) z => fderiv ℝ f z (b j);
  S.GeometryConditions →
  ∀ a : P,
    let c := extChartAt (𝓡 4) a;
    let ρ := AdjointCoordinateDensity.density G g a;
    let Γ := CovariantSobolev.christoffel g a;
    (∀ z ∈ c.target, ∀ j : Fin 4, d ρ j z = ρ z * ∑ i : Fin 4, Γ z i i j) ∧
    ∀ (X : CovariantSobolev.VectorField (n := 4) (M := P)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) P)) →
      (let K := closure {q : P | X q ≠ 0};
        IsCompact K ∧ K ⊆ c.source) →
      let v := CovariantSobolev.chartVector a X;
      let div := fun z => ∑ i : Fin 4, (d (fun y => v y i) i z +
        ∑ j : Fin 4, Γ z i i j * v z j);
      (∀ z ∈ c.target, ρ z * div z =
        ∑ i : Fin 4, d (fun y => ρ y * v y i) i z) ∧
      Integrable (div ∘ c) (S.measure.restrict c.source) ∧
      (∫ q : P, div (c q) ∂(S.measure.restrict c.source)) = 0
:= by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g _basis _direction hGeom a c ρ Γ
  have hU : IsOpen c.target := isOpen_extChartAt_target a
  have hTrace : ∀ z ∈ c.target, ∀ j : Fin 4, dir ρ j z =
      ρ z * ∑ i : Fin 4, Γ z i i j :=
    fun z hz j => density_directional (G := G) g a z hz j
  refine ⟨hTrace, ?_⟩
  intro X hX hSupport v div
  let Kc := closure {q : P | X q ≠ 0}
  change IsCompact Kc ∧ Kc ⊆ c.source at hSupport
  let J := c '' Kc
  have hJ : IsCompact J :=
    hSupport.1.image_of_continuousOn ((continuousOn_extChartAt (I := 𝓡 4) a).mono hSupport.2)
  have hJU : J ⊆ c.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact c.map_source (hSupport.2 hq)
  have hρ : ContDiffOn ℝ ∞ ρ c.target :=
    AdjointCoordinateDensity.density_contDiffOn (G := G) g a
  have hv : ContDiffOn ℝ ∞ v c.target := by
    intro z hz
    exact (LeviCivitaSmooth.chartVector_smoothAt a X univ isOpen_univ
      hX.contMDiffOn hz (mem_univ _)).contDiffWithinAt
  have hZeroV (z : E) (hz : z ∈ c.target) (hn : z ∉ J) : v z = 0 := by
    have hZeroX : X (c.symm z) = 0 := by
      by_contra hnot
      exact hn ⟨c.symm z, subset_closure hnot, c.right_inv hz⟩
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z)))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) c (c.symm z) (X (c.symm z))) = 0
    rw [hZeroX, map_zero, map_zero]
  have hProd : ∀ z ∈ c.target, ρ z * div z =
      ∑ i : Fin 4, dir (fun y => ρ y * v y i) i z :=
    fun z hz => weighted_pointwise hU hρ hv hTrace hz
  refine ⟨hProd, ?_⟩
  let F := c.target.indicator (fun z => ρ z • v z)
  obtain ⟨hF, hFJ⟩ := smooth_density_extension hU hJ hJU hρ hv hZeroV
  obtain ⟨hFlatInt, hFlatOff, hFlatZero⟩ := flatDiv_compact_integral hF hJ hFJ
  have hFlat (z : E) (hz : z ∈ c.target) : flatDiv F z = ρ z * div z := by
    rw [flatDiv_coordinates ((hF.differentiable (by simp)).differentiableAt), hProd z hz]
    exact Finset.sum_congr rfl fun i _ => coordinate_of_density_extension hU hz i
  let η := (volume : Measure E).restrict c.target
  let weight : E → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  let targetMeasure := η.withDensity weight
  have hWeight : AEMeasurable weight η :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hρ.continuousOn.aemeasurable hU.measurableSet)
  have hWeightFinite : ∀ᵐ z ∂η, weight z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hWeighted : (fun z => (weight z).toReal • div z) =ᵐ[η] flatDiv F := by
    filter_upwards [ae_restrict_mem hU.measurableSet (μ := volume)] with z hz
    have hPos := AdjointCoordinateDensity.density_pos (G := G) g a z hz
    change (ENNReal.ofReal (ρ z)).toReal * div z = flatDiv F z
    rw [ENNReal.toReal_ofReal hPos.le, hFlat z hz]
  have hDivInt : Integrable div targetMeasure :=
    (integrable_withDensity_iff_integrable_smul₀' hWeight hWeightFinite).mpr
      ((hFlatInt.mono_measure Measure.restrict_le_self).congr hWeighted.symm)
  have hLoc : c.source ∩ c ⁻¹' c.target = c.source :=
    inter_eq_left.mpr fun _ h => c.map_source h
  have hMap : Measure.map c (S.measure.restrict c.source) = targetMeasure := by
    have h := MetricVolumeChartRestriction.metricVolume_map_restrict_open (G := G)
      g a S.measure hGeom.volume c.target hU Subset.rfl
    change Measure.map c (S.measure.restrict (c.source ∩ c ⁻¹' c.target)) = targetMeasure at h
    rwa [hLoc] at h
  have hChartMeas : AEMeasurable c (S.measure.restrict c.source) :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a S.measure
  have hMapInt : Integrable div (Measure.map c (S.measure.restrict c.source)) := hMap.symm ▸ hDivInt
  have hPhysical : Integrable (div ∘ c) (S.measure.restrict c.source) :=
    hMapInt.comp_aemeasurable hChartMeas
  refine ⟨hPhysical, ?_⟩
  have hTransfer := MetricVolumeChartRestriction.integral_metricVolume_chart_restrict_open
    (G := G) g a S.measure hGeom.volume c.target hU Subset.rfl div hDivInt.aestronglyMeasurable
  change (∫ q : P, div (c q) ∂(S.measure.restrict (c.source ∩ c ⁻¹' c.target))) =
    ∫ z : E, div z ∂targetMeasure at hTransfer
  rw [hLoc] at hTransfer
  calc
    _ = ∫ z : E, div z ∂targetMeasure := hTransfer
    _ = ∫ z : E, (weight z).toReal • div z ∂η :=
      integral_withDensity_eq_integral_toReal_smul₀ hWeight hWeightFinite div
    _ = ∫ z : E, flatDiv F z ∂η := integral_congr_ae hWeighted
    _ = ∫ z : E, flatDiv F z ∂(volume : Measure E) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hFlatOff z (fun h => hz (hJU h))
    _ = 0 := hFlatZero

#eval IO.eprintln "B1036:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
