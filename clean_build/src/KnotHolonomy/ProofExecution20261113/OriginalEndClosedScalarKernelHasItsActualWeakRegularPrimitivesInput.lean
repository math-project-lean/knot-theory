import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauHasItsActualCompactValueCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput

set_option linter.unusedVariables false in
def ExpectedWholeB2404 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let value := fun (x : X) => (WithLp.ofLp x.val).1
    let jet := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) =>
      (![v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ x : X, (∀ᵐ p ∂μ, ∀ i : Fin 3, curl (jet x p) i = 0) →
      ∀ (q : P) (C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q),
        let O := Metric.ball (0 : L) (C.r / 2)
        let U₀ := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.regularDomain q C.L (C.r / 2)
        let U := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.regularDomain q C.L C.r
        let ν := (volume : Measure L).restrict O
        let chart := extChartAt (𝓡 3) q
        let z := fun w : L => chart q + C.L w
        let point := fun w : L => chart.symm (z w)
        IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
        ∃ (u : Lp L 2 ν) (d : Lp V 2 ν),
          (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
            value x (point w) j * g.tensor (point w)
              (mfderiv 𝓘(ℝ,L) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) ∧
          (∀ᵐ w ∂ν, ∀ i j : Fin 3, d w (i,j) = d w (j,i)) ∧
          ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            ∀ i j : Fin 3,
              (∫ w, u w j * fderiv ℝ φ w (basis i) ∂ν) =
                -(∫ w, d w (i,j) * φ w ∂ν)


open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CovariantSobolev
open OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)
open OriginalEndRegularPlateauHasItsActualCompactValueCoordinates
  (the_same_original_end_regular_plateau_has_its_actual_compact_value_coordinates)
open OriginalEndScalarOneFormCurlIsItsActualChartDerivative
  (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative)
open private point_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
open private norm_toLp_of_measure_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy
open private chartRead Gamma actual_jet_of_fixed_chart_directions from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev J3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Form (K : Representative) :=
  (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] ℝ
private abbrev tensorOf {K : Representative} (a : Form K) (p : Complement K) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)

private theorem cauchy_of_pair_bound {A B C : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup C] {u : ℕ → A} {v : ℕ → B} {w : ℕ → C}
    (hu : CauchySeq u) (hv : CauchySeq v) {M : ℝ} (hM : 0 < M)
    (h : ∀ k l, ‖w k - w l‖ ≤ M * (‖u k - u l‖ + ‖v k - v l‖)) :
    CauchySeq w := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  let δ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hM)
  obtain ⟨Nu, hNu⟩ := Metric.cauchySeq_iff.mp hu δ hδ
  obtain ⟨Nv, hNv⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨max Nu Nv, fun k hk l hl => ?_⟩
  have hU := hNu k ((le_max_left _ _).trans hk) l ((le_max_left _ _).trans hl)
  have hV := hNv k ((le_max_right _ _).trans hk) l ((le_max_right _ _).trans hl)
  rw [dist_eq_norm] at hU hV ⊢
  refine (h k l).trans_lt ((mul_lt_mul_of_pos_left (add_lt_add hU hV) hM).trans_le ?_)
  dsimp only [δ]
  field_simp
  ring_nf
  exact le_rfl

private theorem inverse_chart_preserves_ae {P E : Type*} [MeasurableSpace P] [MeasurableSpace E]
    (μ : Measure P) (flatMeasure : Measure E) {U : Set P} {B O : Set E}
    {coord : P → E} {point : E → P} {ρ : E → ℝ} {m : ℝ}
    (hU : MeasurableSet U) (hB : MeasurableSet B) (hOB : O ⊆ B) (hm : 0 < m)
    (hCoord : AEMeasurable coord (μ.restrict U))
    (hPoint : AEMeasurable point (flatMeasure.restrict B))
    (hInv : ∀ p ∈ U, point (coord p) = p)
    (hρ : ∀ w ∈ B, m ≤ ρ w)
    (hMap : Measure.map coord (μ.restrict U) =
      (flatMeasure.restrict B).withDensity (fun w => ENNReal.ofReal (ρ w))) :
    Tendsto point (ae (flatMeasure.restrict O)) (ae μ) := by
  let μmap := Measure.map coord (μ.restrict U)
  have hLower : ENNReal.ofReal m • flatMeasure.restrict B ≤ μmap := by
    dsimp only [μmap]
    rw [hMap, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hB).mono fun w hw =>
      ENNReal.ofReal_le_ofReal (hρ w hw))
  have hSmall : flatMeasure.restrict O ≪ μmap :=
    (Measure.absolutelyContinuous_of_le (flatMeasure.restrict_mono_set hOB)).trans
      ((Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr hm)).trans
        (Measure.absolutelyContinuous_of_le hLower))
  have hAC : μmap ≪ flatMeasure.restrict B := by
    dsimp only [μmap]
    rw [hMap]
    exact withDensity_absolutelyContinuous _ _
  have hAEM : AEMeasurable point μmap := hPoint.mono_ac hAC
  have hMapBack : Measure.map point μmap = μ.restrict U := by
    rw [show μmap = Measure.map coord (μ.restrict U) from rfl,
      AEMeasurable.map_map_of_aemeasurable hAEM hCoord]
    have hComp : point ∘ coord =ᵐ[μ.restrict U] id :=
      (ae_restrict_mem hU).mono fun p hp => hInv p hp
    rw [Measure.map_congr hComp, Measure.map_id]
  intro s hs
  have hRestrict : μ.restrict U ≪ μ :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hsMap : s ∈ ae (Measure.map point μmap) := hMapBack.symm ▸ hRestrict.ae_le hs
  have hPre : point ⁻¹' s ∈ ae μmap := Measure.tendsto_ae_map hAEM hsMap
  exact hSmall.ae_le hPre

private theorem common_ae_subsequence {P Q A B C D : Type*}
    [MeasurableSpace P] [MeasurableSpace Q]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] [NormedAddCommGroup D]
    {μ : Measure P} {ν : Measure Q}
    {a : ℕ → Lp A 2 μ} {b : ℕ → Lp B 2 μ} {c : ℕ → Lp C 2 ν} {d : ℕ → Lp D 2 ν}
    {A₀ : Lp A 2 μ} {B₀ : Lp B 2 μ} {C₀ : Lp C 2 ν} {D₀ : Lp D 2 ν}
    (ha : Tendsto a atTop (𝓝 A₀)) (hb : Tendsto b atTop (𝓝 B₀))
    (hc : Tendsto c atTop (𝓝 C₀)) (hd : Tendsto d atTop (𝓝 D₀)) :
    ∃ s : ℕ → ℕ,
      (∀ᵐ p ∂μ, Tendsto (fun n => a (s n) p) atTop (𝓝 (A₀ p)) ∧
        Tendsto (fun n => b (s n) p) atTop (𝓝 (B₀ p))) ∧
      (∀ᵐ q ∂ν, Tendsto (fun n => c (s n) q) atTop (𝓝 (C₀ q)) ∧
        Tendsto (fun n => d (s n) q) atTop (𝓝 (D₀ q))) := by
  obtain ⟨s, hs, hA⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨t, ht, hB⟩ := (tendstoInMeasure_of_tendsto_Lp (hb.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have hst := hs.tendsto_atTop.comp ht.tendsto_atTop
  obtain ⟨r, hr, hC⟩ := (tendstoInMeasure_of_tendsto_Lp (hc.comp hst)).exists_seq_tendsto_ae
  have hstr := hst.comp hr.tendsto_atTop
  obtain ⟨j, hj, hD⟩ := (tendstoInMeasure_of_tendsto_Lp (hd.comp hstr)).exists_seq_tendsto_ae
  refine ⟨fun n => s (t (r (j n))), ?_, ?_⟩
  · filter_upwards [hA, hB] with p hAp hBp
    exact ⟨hAp.comp (ht.tendsto_atTop.comp (hr.tendsto_atTop.comp hj.tendsto_atTop)),
      hBp.comp (hr.tendsto_atTop.comp hj.tendsto_atTop)⟩
  · filter_upwards [hC, hD] with p hCp hDp
    exact ⟨hCp.comp hj.tendsto_atTop, hDp⟩

private theorem tendsto_integral_coordinate {P Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {μ : Measure P}
    (A : Z →L[ℝ] ℝ) {u : ℕ → Lp Z 2 μ} {v : Lp Z 2 μ} (h : Tendsto u atTop (𝓝 v))
    (φ : P → ℝ) (hφ : MemLp φ 2 μ) :
    Tendsto (fun n => ∫ p, A (u n p) * φ p ∂μ) atTop
      (𝓝 (∫ p, A (v p) * φ p ∂μ)) := by
  let T := A.compLpL 2 μ
  let tester := hφ.toLp φ
  let Λ : Lp Z 2 μ →L[ℝ] ℝ := (innerSL ℝ tester).comp T
  have hEq (f : Lp Z 2 μ) : Λ f = ∫ p, A (f p) * φ p ∂μ := by
    change ⟪tester, T f⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp, A.coeFn_compLpL f] with p hp hA
    rw [show tester p = φ p from hp, show T f p = A (f p) from hA, Real.inner_apply, mul_comm]
  have ht := (Λ.continuous.tendsto v).comp h
  rw [hEq] at ht
  exact ht.congr fun n => hEq (u n)

private theorem smooth_test_ibp
    (f φ : E3 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {O : Set E3}
    (hφO : tsupport φ ⊆ O) (v : E3) :
    (∫ w, f w * fderiv ℝ φ w v ∂(volume.restrict O)) =
      -(∫ w, fderiv ℝ f w v * φ w ∂(volume.restrict O)) := by
  have hs (w : E3) (hw : w ∉ O) : φ w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hp => hw (hφO hp))
  have hd (w : E3) (hw : w ∉ O) : fderiv ℝ φ w v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hp => hw (hφO hp)), _root_.zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by rw [hd w hw, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by rw [hs w hw, mul_zero])]
  have hdf : Continuous (fun w => fderiv ℝ f w v) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hdφ : Continuous (fun w => fderiv ℝ φ w v) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
  · exact (hdf.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact (hf.continuous.mul hdφ).integrable_of_hasCompactSupport hfc.mul_right
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact fun w _ => hf.differentiable (by simp) w
  · exact fun w _ => hφ.differentiable (by simp) w

private theorem weak_limit_ibp
    {O : Set E3} (v : E3) (A : E3 →L[ℝ] ℝ) (B : J3 →L[ℝ] ℝ)
    {u : ℕ → Lp E3 2 (volume.restrict O)} {d : ℕ → Lp J3 2 (volume.restrict O)}
    {U : Lp E3 2 (volume.restrict O)} {D : Lp J3 2 (volume.restrict O)}
    (hu : Tendsto u atTop (𝓝 U)) (hd : Tendsto d atTop (𝓝 D))
    (f : ℕ → E3 → ℝ) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n))
    (hA : ∀ n, ∀ᵐ w ∂(volume.restrict O), A (u n w) = f n w)
    (hB : ∀ n, ∀ᵐ w ∂(volume.restrict O), B (d n w) = fderiv ℝ (f n) w v)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
    (∫ w, A (U w) * fderiv ℝ φ w v ∂(volume.restrict O)) =
      -(∫ w, B (D w) * φ w ∂(volume.restrict O)) := by
  let μ := (volume : Measure E3).restrict O
  let ψ := fun w => fderiv ℝ φ w v
  have hψ : MemLp ψ 2 μ :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ v)
  have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hLeft := tendsto_integral_coordinate A hu ψ hψ
  have hRight := (tendsto_integral_coordinate B hd φ hφLp).neg
  refine tendsto_nhds_unique hLeft (hRight.congr fun n => ?_)
  have hEqL : (∫ w, A (u n w) * ψ w ∂μ) = ∫ w, f n w * ψ w ∂μ :=
    integral_congr_ae ((hA n).mono fun w hw => congrArg (· * ψ w) hw)
  have hEqR : (∫ w, B (d n w) * φ w ∂μ) = ∫ w, fderiv ℝ (f n) w v * φ w ∂μ :=
    integral_congr_ae ((hB n).mono fun w hw => congrArg (· * φ w) hw)
  rw [hEqL, hEqR]
  exact (smooth_test_ibp (f n) φ (hf n) (hfc n) hφ hφc hφO v).symm

private theorem gamma_symm {K : Representative} (g : SmoothMetric (n := 3) (Complement K))
    (q : Complement K) (y u v : E3) : Gamma g q y u v = Gamma g q y v u := by
  apply WithLp.ofLp_injective 2
  funext o
  change (∑ i : Fin 3, ∑ j : Fin 3, christoffel g q y o i j * u i * v j) =
    ∑ i : Fin 3, ∑ j : Fin 3, christoffel g q y o i j * v i * u j
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ChartLeviCivita.christoffel_lower_symmetric g q y o i j]
  ring

private theorem normalized_jet_alternation {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : Complement K) (L : E3 ≃L[ℝ] E3) (a : Form K) (ha : SmoothTensor ℝ (tensorOf a))
    (w v u : E3) (hw : extChartAt (𝓡 3) q q + L w ∈ (extChartAt (𝓡 3) q).target) :
    let c := extChartAt (𝓡 3) q
    let z := fun w' : E3 => c q + L w'
    let p := c.symm (z w)
    let P := mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm (z w)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
    fderiv ℝ (fun w' => chartRead a q (z w') (L v)) w u -
      fderiv ℝ (fun w' => chartRead a q (z w') (L u)) w v =
    jetAt ℝ g D (tensorOf a) 1 p ![P (L u),P (L v)] -
      jetAt ℝ g D (tensorOf a) 1 p ![P (L v),P (L u)] := by
  intro c z p P g D
  have hBase : ContDiffOn ℝ ∞ (chartRead a q) c.target :=
    (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative K n hn a ha q).1
  have hz : HasFDerivAt z L.toContinuousLinearMap w :=
    L.toContinuousLinearMap.hasFDerivAt.const_add (c q)
  have hNear : c.target ∈ 𝓝 (z w) := (isOpen_extChartAt_target q).mem_nhds hw
  have hChain (u v : E3) :
      fderiv ℝ (fun w' => chartRead a q (z w') (L v)) w u =
        fderiv ℝ (fun y => chartRead a q y (L v)) (z w) (L u) := by
    have h := hBase.clm_apply (g := fun _ : E3 => L v) contDiffOn_const
    have hDiff : DifferentiableAt ℝ (fun y => chartRead a q y (L v)) (z w) :=
      ((h (z w) hw).contDiffAt hNear).differentiableAt (by simp)
    exact DFunLike.congr_fun (hDiff.hasFDerivAt.comp w hz).fderiv u
  rw [hChain u v, hChain v u]
  have hUV := actual_jet_of_fixed_chart_directions g a ha q (z w) (L u) (L v) hw
  have hVU := actual_jet_of_fixed_chart_directions g a ha q (z w) (L v) (L u) hw
  change jetAt ℝ g D (tensorOf a) 1 p ![P (L u),P (L v)] =
    fderiv ℝ (fun y => chartRead a q y (L v)) (z w) (L u) -
      chartRead a q (z w) (Gamma g q (z w) (L u) (L v)) at hUV
  change jetAt ℝ g D (tensorOf a) 1 p ![P (L v),P (L u)] =
    fderiv ℝ (fun y => chartRead a q y (L u)) (z w) (L v) -
      chartRead a q (z w) (Gamma g q (z w) (L v) (L u)) at hVU
  rw [hUV, hVU, gamma_symm g q (z w) (L v) (L u)]
  ring

private def readBilinear (J : J3) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * J (i,j)

private theorem readBilinear_symm {J : J3}
    (h : ∀ i j, J (i,j) = J (j,i)) (u v : Fin 3 → ℝ) :
    readBilinear J u v = readBilinear J v u := by
  unfold readBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [h i j, mul_comm (u i) (v j)]

private theorem readBilinear_continuous (u v : Fin 3 → ℝ) :
    Continuous (fun J => readBilinear J u v) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (i,j)).continuous

private theorem tensor_jet_expansion {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Form K) (ha : SmoothTensor ℝ (tensorOf a)) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    let k := patchedConeCoframe K (n : ℝ) 1 p
    let J := (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      jetAt ℝ g D (tensorOf a) 1 p ![e p ij.1,e p ij.2]) : J3)
    jetAt ℝ g D (tensorOf a) 1 p ![u,v] =
      readBilinear J (fun i => k i u) (fun i => k i v) := by
  intro g D e k J
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E3) ℝ :=
    FirstCovariantTensor.firstTensor ℝ g D (tensorOf a) ha p
  let linearize : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E3) ℝ ≃L[ℝ] (E3 →L[ℝ] ℝ) :=
    (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ E3 (0 : Fin 1)).symm.toContinuousLinearEquiv
  let A : E3 →L[ℝ] E3 →L[ℝ] ℝ := linearize.toContinuousLinearMap.comp M.curryLeft
  have hA (s t : E3) : A s t = jetAt ℝ g D (tensorOf a) 1 p ![s,t] := by
    have hCons : Fin.cons s (fun _ : Fin 1 => t) = ![s,t] := by
      funext i
      fin_cases i
      · rfl
      · rfl
    change M (Fin.cons s (fun _ : Fin 1 => t)) = _
    rw [hCons]
    exact congrFun (FirstCovariantTensor.firstTensor_full_value ℝ g D (tensorOf a) ha p) ![s,t]
  have hu := patchedConeFrame_expansion K hn 1 p u
  have hv := patchedConeFrame_expansion K hn 1 p v
  rw [← hA]
  calc
    A u v = A (∑ i : Fin 3, k i u • e p i) (∑ j : Fin 3, k j v • e p j) :=
      congrArg₂ (fun s t => A s t) hu.symm hv.symm
    _ = readBilinear J (fun i => k i u) (fun i => k i v) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, readBilinear]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change k i v * (k j u * A (e p j) (e p i)) = k j u * k i v * J (j,i)
      have hJ : A (e p j) (e p i) = J (j,i) := hA _ _
      rw [hJ]
      ring

private theorem native_value_expansion {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (v : TangentSpace (𝓡 3) p) :
    a v = ∑ j : Fin 3, a (patchedConeFrame K (n : ℝ) 1 p j) *
      (BoundaryConeMetric.metric K (n : ℝ) hn).tensor p v (patchedConeFrame K (n : ℝ) 1 p j) := by
  have h := congrArg a (patchedConeFrame_expansion K hn 1 p v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm]
  congr 1
  rw [patchedConeCoframe, patchedConeFlat_apply, BoundaryConeMetric.metric_tensor_apply]
  exact patchedConeInner_symmetric K (n : ℝ) p _ _

private theorem curl_entries_symmetric (J : J3)
    (h : ∀ i : Fin 3, (![J (1,2) - J (2,1), J (2,0) - J (0,2), J (0,1) - J (1,0)] : Fin 3 → ℝ) i = 0) :
    ∀ i j : Fin 3, J (i,j) = J (j,i) := by
  have h0 : J (1,2) = J (2,1) := sub_eq_zero.mp (h 0)
  have h1 : J (2,0) = J (0,2) := sub_eq_zero.mp (h 1)
  have h2 : J (0,1) = J (1,0) := sub_eq_zero.mp (h 2)
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | assumption | symm; assumption


/-- The actual closed-graph curl kernel has weakly closed values on the same regular chart. -/
theorem the_same_original_end_closed_scalar_kernel_has_its_actual_weak_regular_primitives_input :
    ExpectedWholeB2404 := by
  intro K n hnpos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X
    value jet curl basis x hx q C O U₀ U ν chart z point hU₀ hCompact hClosure
  obtain ⟨_, hAdd, hSmul, _, _, hApprox, _⟩ :=
    the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hnpos hn
  obtain ⟨a, hGraph⟩ := hApprox x
  let vPhys (k : ℕ) : H := (a k).property.2.2.1.toLp (readZero (a k).val)
  let dPhys (k : ℕ) : H₁ := (a k).property.2.2.2.toLp (readJet (a k).val)
  have hVPhys : Tendsto vPhys atTop (𝓝 (value x)) :=
    ((WithLp.continuous_fst 2 H H₁).tendsto x.val).comp hGraph
  have hDPhys : Tendsto dPhys atTop (𝓝 (jet x)) :=
    ((WithLp.continuous_snd 2 H H₁).tendsto x.val).comp hGraph
  obtain ⟨χ, M, _, _, _, hOne, hM, hEstimate⟩ :=
    the_same_original_end_regular_plateau_has_its_actual_compact_value_coordinates K n hnpos hn
      q C hU₀ hCompact hClosure
  let B := Metric.ball (0 : L) C.r
  let coord : P → L := fun p => C.L.symm (chart p - chart q)
  let dir (w : L) (i : Fin 3) : TangentSpace (𝓡 3) (point w) :=
    mfderiv 𝓘(ℝ,L) (𝓡 3) chart.symm (z w) (C.L (basis i))
  let coef (b : F) (i : Fin 3) (w : L) : ℝ :=
    if w ∈ B then (χ (point w) • b (point w)) (dir w i) else 0
  let val (b : F) (w : L) : L := WithLp.toLp 2 (fun i => coef b i w)
  let der (b : F) (w : L) : V := WithLp.toLp 2 (fun ij => fderiv ℝ (coef b ij.2) w (basis ij.1))
  have hEst (b : Core) :
      (∀ i, ContDiff ℝ ∞ (coef b.val i) ∧ support (coef b.val i) ⊆ Metric.closedBall 0 C.r) ∧
        ∃ (hv : MemLp (val b.val) 2 (volume : Measure L)) (hd : MemLp (der b.val) 2 (volume : Measure L)),
          ‖hv.toLp (val b.val)‖ + ‖hd.toLp (der b.val)‖ ≤ M *
            (‖b.property.2.2.1.toLp (readZero b.val)‖ +
              ‖b.property.2.2.2.toLp (readJet b.val)‖) := by
    obtain ⟨hs, _, hE⟩ := hEstimate b.val b.property.1 b.property.2.2.1 b.property.2.2.2
    exact ⟨hs, hE⟩
  choose hv hd hNorm using fun b : Core => (hEst b).2
  let hvO (b : Core) : MemLp (val b.val) 2 ν := (hv b).restrict O
  let hdO (b : Core) : MemLp (der b.val) 2 ν := (hd b).restrict O
  let flatVal (b : Core) : Lp L 2 ν := (hvO b).toLp (val b.val)
  let flatDer (b : Core) : Lp V 2 ν := (hdO b).toLp (der b.val)
  have hLocalNorm (b : Core) : ‖flatVal b‖ + ‖flatDer b‖ ≤ M *
      (‖b.property.2.2.1.toLp (readZero b.val)‖ + ‖b.property.2.2.2.toLp (readJet b.val)‖) :=
    (add_le_add
      (norm_toLp_of_measure_le Measure.restrict_le_self (hv b) (hvO b))
      (norm_toLp_of_measure_le Measure.restrict_le_self (hd b) (hdO b))).trans (hNorm b)
  have hDiffBound (k l : ℕ) : ‖flatVal (a k) - flatVal (a l)‖ +
      ‖flatDer (a k) - flatDer (a l)‖ ≤ M * (‖vPhys k - vPhys l‖ + ‖dPhys k - dPhys l‖) := by
    obtain ⟨neg, hNeg, hNegGraph⟩ := hSmul (-1) (a l)
    obtain ⟨b, hb, hbGraph⟩ := hAdd (a k) neg
    have hSub : b.val = (a k).val - (a l).val := by
      rw [hb, hNeg]
      funext p
      apply ContinuousLinearMap.ext
      intro v
      change (a k).val p v + (-1 : ℝ) * (a l).val p v =
        (a k).val p v - (a l).val p v
      ring
    have hAddGraph : graph b = graph (a k) + graph neg := hbGraph
    have hNegGraph' : graph neg = (-1 : ℝ) • graph (a l) := hNegGraph
    have hSubGraph : graph b = graph (a k) - graph (a l) :=
      hAddGraph.trans ((congrArg (graph (a k) + ·)
        (hNegGraph'.trans (neg_one_smul ℝ (graph (a l))))).trans
          (sub_eq_add_neg _ _).symm)
    have hCoef (i : Fin 3) : coef b.val i = coef (a k).val i - coef (a l).val i := by
      funext w
      by_cases hw : w ∈ B
      · simp only [coef, hw, ↓reduceIte, hSub, Pi.sub_apply, smul_sub, _root_.sub_apply]
      · simp only [coef, hw, ↓reduceIte, Pi.sub_apply, sub_zero]
    have hValSub : val b.val = val (a k).val - val (a l).val := by
      funext w
      apply WithLp.ofLp_injective 2
      funext i
      exact congrFun (hCoef i) w
    have hDerSub : der b.val = der (a k).val - der (a l).val := by
      funext w
      apply WithLp.ofLp_injective 2
      funext ij
      change fderiv ℝ (coef b.val ij.2) w (basis ij.1) =
        fderiv ℝ (coef (a k).val ij.2) w (basis ij.1) -
        fderiv ℝ (coef (a l).val ij.2) w (basis ij.1)
      rw [hCoef, fderiv_sub (((hEst (a k)).1 ij.2).1.differentiable (by simp) w)
        (((hEst (a l)).1 ij.2).1.differentiable (by simp) w)]
      rfl
    have hFlatVal : flatVal b = flatVal (a k) - flatVal (a l) :=
      ((hvO b).toLp_congr ((hvO (a k)).sub (hvO (a l)))
        (Eventually.of_forall (congrFun hValSub))).trans ((hvO (a k)).toLp_sub (hvO (a l)))
    have hFlatDer : flatDer b = flatDer (a k) - flatDer (a l) :=
      ((hdO b).toLp_congr ((hdO (a k)).sub (hdO (a l)))
        (Eventually.of_forall (congrFun hDerSub))).trans ((hdO (a k)).toLp_sub (hdO (a l)))
    have hvSub : b.property.2.2.1.toLp (readZero b.val) = vPhys k - vPhys l :=
      congrArg (fun z : WithLp 2 (H × H₁) => (WithLp.ofLp z).1) hSubGraph
    have hdSub : b.property.2.2.2.toLp (readJet b.val) = dPhys k - dPhys l :=
      congrArg (fun z : WithLp 2 (H × H₁) => (WithLp.ofLp z).2) hSubGraph
    simpa only [hFlatVal, hFlatDer, hvSub, hdSub] using hLocalNorm b
  let uSeq (k : ℕ) := flatVal (a k)
  let dSeq (k : ℕ) := flatDer (a k)
  have hCU : CauchySeq uSeq :=
    cauchy_of_pair_bound hVPhys.cauchySeq hDPhys.cauchySeq hM fun k l =>
      (le_add_of_nonneg_right (norm_nonneg (dSeq k - dSeq l))).trans (hDiffBound k l)
  have hCD : CauchySeq dSeq :=
    cauchy_of_pair_bound hVPhys.cauchySeq hDPhys.cauchySeq hM fun k l =>
      (le_add_of_nonneg_left (norm_nonneg (uSeq k - uSeq l))).trans (hDiffBound k l)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hCU
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hCD

  obtain ⟨hr, hm, _, _, _, hDensity, hMap, _⟩ := C.estimate
  let oldCoordinates := fun w : L => SourceCoordinateDensity.coordinates K 1 (point w)
  let ρ := fun w : L => |(fderiv ℝ oldCoordinates w).toLinearMap.det| *
    SourceCoordinateDensity.density K (n : ℝ) 1 (oldCoordinates w)
  have hOB : O ⊆ B := Metric.ball_subset_ball (by linarith)
  have hO : MeasurableSet O := Metric.isOpen_ball.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have ht (w : L) (hw : w ∈ B) : z w ∈ chart.target :=
    (hDensity w (Metric.ball_subset_closedBall hw)).1
  have hLower (w : L) (hw : w ∈ B) : C.m ≤ ρ w :=
    (hDensity w (Metric.ball_subset_closedBall hw)).2.1
  have hCoordOn : ContinuousOn coord chart.source :=
    C.L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)
  have hU : MeasurableSet U :=
    (hCoordOn.isOpen_inter_preimage (isOpen_extChartAt_source q) Metric.isOpen_ball).measurableSet
  have hCoord : AEMeasurable coord (μ.restrict U) :=
    (hCoordOn.mono inter_subset_left).aemeasurable hU
  have hzCont : Continuous z := continuous_const.add C.L.continuous
  have hPointCont : ContinuousOn point B :=
    (continuousOn_extChartAt_symm q).comp hzCont.continuousOn ht
  have hPointAE : Tendsto point (ae ν) (ae μ) :=
    inverse_chart_preserves_ae μ volume hU hB hOB hm hCoord
      (hPointCont.aemeasurable hB) (fun _ hp => point_inverse q C.L hp.1) hLower hMap
  have hPlateau (w : L) (hw : w ∈ O) : point w ∈ U₀ := by
    have hTarget := ht w (hOB hw)
    refine ⟨chart.map_target hTarget, ?_⟩
    change C.L.symm (chart (chart.symm (z w)) - chart q) ∈ O
    rw [chart.right_inv hTarget]
    change C.L.symm (chart q + C.L w - chart q) ∈ O
    rw [add_sub_cancel_left, C.L.symm_apply_apply]
    exact hw
  have hPlateauCoef (b : Core) (i : Fin 3) (w : L) (hw : w ∈ O) :
      coef b.val i w = b.val (point w) (dir w i) := by
    simp only [coef, hOB hw, ↓reduceIte, hOne (point w) (hPlateau w hw), one_smul]
  have hPlateauGerm (b : Core) (i : Fin 3) (w : L) (hw : w ∈ O) :
      coef b.val i =ᶠ[𝓝 w] fun w' => chartRead b.val q (z w') (C.L (basis i)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with w' hw'
    exact hPlateauCoef b i w' hw'
  have hFlatAE : ∀ᵐ w ∂ν, ∀ k,
      uSeq k w = val (a k).val w ∧ dSeq k w = der (a k).val w := by
    rw [ae_all_iff]
    intro k
    exact ((hvO (a k)).coeFn_toLp).and ((hdO (a k)).coeFn_toLp)
  have hPhysAE : ∀ᵐ p ∂μ, ∀ k,
      vPhys k p = readZero (a k).val p ∧ dPhys k p = readJet (a k).val p := by
    rw [ae_all_iff]
    intro k
    exact (((a k).property.2.2.1).coeFn_toLp).and (((a k).property.2.2.2).coeFn_toLp)
  obtain ⟨s, hNatLim, hFlatLim⟩ := common_ae_subsequence hVPhys hDPhys hu hd
  refine ⟨u, d, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hO, hPointAE.eventually hPhysAE,
      hPointAE.eventually hNatLim, hFlatLim, hFlatAE] with w hw hp hpn hf hff
    intro i
    let A : L →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    let S (v : L) : ℝ := ∑ j : Fin 3, v j * g.tensor (point w) (dir w i) (e (point w) j)
    have hS : Continuous S := continuous_finsetSum _ fun j _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul continuous_const
    have hu' := (A.continuous.tendsto (u w)).comp hf.1
    have hp' := (hS.tendsto (value x (point w))).comp hpn.1
    change A (u w) = S (value x (point w))
    apply tendsto_nhds_unique hu'
    apply hp'.congr
    intro k
    change S (vPhys (s k) (point w)) = uSeq (s k) w i
    rw [(hp (s k)).1, (hff (s k)).1]
    change S (readZero (a (s k)).val (point w)) = coef (a (s k)).val i w
    rw [hPlateauCoef _ _ _ hw]
    exact (native_value_expansion n hn (point w) ((a (s k)).val (point w)) (dir w i)).symm
  · filter_upwards [ae_restrict_mem hO, hPointAE.eventually hPhysAE,
      hPointAE.eventually hNatLim, hPointAE.eventually hx, hFlatLim, hFlatAE]
      with w hw hp hpn hcurl hf hff
    intro i j
    let ker (i : Fin 3) (k : Fin 3) := patchedConeCoframe K (n : ℝ) 1 (point w) k (dir w i)
    have hSym := curl_entries_symmetric (jet x (point w)) hcurl
    let A : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (i,j)
    let B' : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (j,i)
    have hFlatDiff := ((A.continuous.tendsto (d w)).comp hf.2).sub
      ((B'.continuous.tendsto (d w)).comp hf.2)
    have hTrans := (((readBilinear_continuous (ker i) (ker j)).tendsto _).comp hpn.2).sub
      (((readBilinear_continuous (ker j) (ker i)).tendsto _).comp hpn.2)
    rw [readBilinear_symm hSym (ker i) (ker j), sub_self] at hTrans
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique hFlatDiff (hTrans.congr fun k => ?_)
    let b := a (s k)
    change readBilinear (dPhys (s k) (point w)) (ker i) (ker j) -
      readBilinear (dPhys (s k) (point w)) (ker j) (ker i) =
      dSeq (s k) w (i,j) - dSeq (s k) w (j,i)
    rw [(hp (s k)).2, (hff (s k)).2]
    change readBilinear (readJet b.val (point w)) (ker i) (ker j) -
      readBilinear (readJet b.val (point w)) (ker j) (ker i) =
      fderiv ℝ (coef b.val j) w (basis i) - fderiv ℝ (coef b.val i) w (basis j)
    rw [(hPlateauGerm b j w hw).fderiv_eq, (hPlateauGerm b i w hw).fderiv_eq]
    have hii := tensor_jet_expansion n hn b.val b.property.1 (point w) (dir w i) (dir w j)
    have hjj := tensor_jet_expansion n hn b.val b.property.1 (point w) (dir w j) (dir w i)
    change jetAt ℝ g Dref (T b.val) 1 (point w) ![dir w i, dir w j] =
      readBilinear (readJet b.val (point w)) (ker i) (ker j) at hii
    change jetAt ℝ g Dref (T b.val) 1 (point w) ![dir w j, dir w i] =
      readBilinear (readJet b.val (point w)) (ker j) (ker i) at hjj
    rw [← hii, ← hjj]
    exact (normalized_jet_alternation n hn q C.L b.val b.property.1 w (basis j) (basis i)
      (ht w (hOB hw))).symm
  · intro φ hφ hφc hφO i j
    let A : L →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
    let B' : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (i,j)
    let f (k : ℕ) := coef (a k).val j
    have hfc (k : ℕ) : HasCompactSupport (f k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (((hEst (a k)).1 j).2)
    exact weak_limit_ibp (basis i) A B' hu hd f (fun k => ((hEst (a k)).1 j).1) hfc
      (fun k => (ae_all_iff.mp hFlatAE k).mono fun w hw => congrArg A hw.1)
      (fun k => (ae_all_iff.mp hFlatAE k).mono fun w hw => congrArg B' hw.2)
      φ hφ hφc hφO

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput
