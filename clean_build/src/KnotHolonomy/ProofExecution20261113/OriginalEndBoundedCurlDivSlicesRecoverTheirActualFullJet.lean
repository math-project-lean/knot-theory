import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualContinuousCurlDiv
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndBoundedCurlDivSlicesRecoverTheirActualFullJet

set_option linter.unusedVariables false in
def ExpectedWholeB2457 : Prop :=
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
    let inGraph := fun a : Core => (⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩ : X)
    let value := fun (x : X) => (WithLp.ofLp x.val).1
    let jet := fun (x : X) => (WithLp.ofLp x.val).2
    let rows := fun j : V => (WithLp.toLp 2
      ((WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L), -(∑ i : Fin 3, j (i,i))) : WithLp 2 (L × ℝ))
    let projectCurl := (WithLp.fstL 2 ℝ L ℝ).compLpL 2 μ
    let projectDiv := (WithLp.sndL 2 ℝ L ℝ).compLpL 2 μ
    let cut := fun j : ℕ =>
      DiagonalCutoff.nativeCutoff K (DiagonalCutoff.nativeCutoffWidth K j)
    ∃ (Q : X →L[ℝ] WithLp 2 W) (C : ℝ),
      0 < C ∧
      (∀ x : X, ∀ᵐ q ∂μ,
        (WithLp.ofLp (Q x)).1 q = (WithLp.ofLp (rows (jet x q))).1 ∧
        (WithLp.ofLp (Q x)).2 q = (WithLp.ofLp (rows (jet x q))).2) ∧
      (∀ x : X, ‖jet x‖ ≤ C * (‖Q x‖ + ‖value x‖)) ∧
      ∀ (a : F), CovariantSobolev.SmoothTensor ℝ (T a) →
        ∀ (h₀ : MemLp (readZero a) 2 μ)
          (hRow : MemLp (fun q => rows (readJet a q)) 2 μ),
          (∃ M : ℝ, ∀ q : P, ‖readZero a q‖ ≤ M) →
          ∃ (h₁ : MemLp (readJet a) 2 μ) (x : X) (aCut : ℕ → Core),
            x.val = (WithLp.toLp 2 (h₀.toLp (readZero a), h₁.toLp (readJet a)) :
              WithLp 2 (H × H₁)) ∧
            (∀ j q, (aCut j).val q = cut j q • a q) ∧
            Tendsto (fun j => graph (aCut j)) atTop (𝓝 x.val) ∧
            (WithLp.ofLp (Q x)).1 = projectCurl (hRow.toLp (fun q => rows (readJet a q))) ∧
            (WithLp.ofLp (Q x)).2 = projectDiv (hRow.toLp (fun q => rows (readJet a q))) ∧
            ‖h₁.toLp (readJet a)‖ ≤ C * (‖Q x‖ + ‖h₀.toLp (readZero a)‖)


open KnotHolonomy.Family.KnotComplement (Complement)
open DiagonalCutoff ReferenceConnection
open OriginalEndClosedScalarGraphHasItsActualContinuousCurlDiv
  (the_original_end_closed_scalar_graph_has_its_actual_continuous_curl_div)
open private actual_jet_row_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness
open OriginalEndScalarCutoffHasItsActualSpatialGraphRows
  (the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows)
open private rowsCLM rowsCLM_eq outer outer_norm_le continuous_outer from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
open private coneGradient coneGradient_continuous coneGradient_cutoff_sq from
  KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev cutoffAt (K : Representative) (j : ℕ) :=
  nativeCutoff K (nativeCutoffWidth K j)

private theorem cutoff_smooth (K : Representative) (j : ℕ) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (cutoffAt K j) :=
  nativeCutoff_contMDiff K (nativeCutoffWidth_pos K j)
    ((nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)).le

private theorem inner_cutoff_radius_le (K : Representative) (j : ℕ) :
    Real.exp (-2 * nativeCutoffWidth K j) ≤ tubeRadius K := by
  have hw := nativeCutoffWidth_pos K j
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (((nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)).trans
      (outerRadius_lt_tubeRadius K)).le

private theorem covered_point_in_inner (K : Representative) (n j : ℕ)
    (s : Circle) (x : ℝ × E2)
    (hx : x.2 ∈ Metric.ball (0 : E2) (Real.exp (-2 * nativeCutoffWidth K j)))
    (hne : x.2 ≠ 0) :
    ∃ hq : tubeMap K (tubeSourceCover n (tubeLongitudeCover s x)) ∉ range K,
      cutoffAt K j ⟨tubeMap K (tubeSourceCover n (tubeLongitudeCover s x)), hq⟩ = 0 := by
  let u := tubeSourceCover n (tubeLongitudeCover s x)
  have hCov : ‖u.2‖ < Real.exp (-2 * nativeCutoffWidth K j) := by
    change ‖NormalCone.coverMap n x.2‖ < _
    rw [NormalCone.coverMap_norm]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hDom : u ∈ (tubeDomainOpen K : Set _) :=
    hCov.trans_le (inner_cutoff_radius_le K j)
  have hq : tubeMap K u ∉ range K := by
    rintro ⟨s', hs'⟩
    have hZero : (s', (0 : E2)) ∈ (tubeDomainOpen K : Set _) := by
      change ‖(0 : E2)‖ < tubeRadius K
      rw [norm_zero]
      exact tubeRadius_pos K
    have he : tubeMap K u = tubeMap K (s', 0) := by rw [tubeMap_zero, hs']
    have hv := congrArg Prod.snd (tubeMap_injOn K hDom hZero he)
    exact NormalCone.coverMap_ne_zero n hne hv
  refine ⟨hq, nativeCutoff_eq_zero_inner K (nativeCutoffWidth_pos K j)
    (inner_cutoff_radius_le K j) ?_⟩
  exact ⟨u, hCov, rfl⟩

private theorem cutoff_smul_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) (ν : ℝ) {v : Complement K → V}
    (hv : MemLp v 2 (patchedConeMeasure K ν)) (j : ℕ) :
    MemLp (fun q => cutoffAt K j q • v q) 2 (patchedConeMeasure K ν) := by
  refine hv.of_le ((cutoff_smooth K j).continuous.aestronglyMeasurable.smul
    hv.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  have hr := nativeCutoff_range K (nativeCutoffWidth K j) q
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (norm_nonneg (v q))

private theorem toLp_norm_sq {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure P}
    {v : P → V} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with q hq
  rw [hq, real_inner_self_eq_norm_sq]

private theorem toLp_tendsto_zero_of_energy {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure P}
    (v : ℕ → P → V) (hv : ∀ j, MemLp (v j) 2 μ)
    (hEnergy : Tendsto (fun j => ∫ q, ‖v j q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => (hv j).toLp (v j)) atTop (𝓝 0) := by
  have hSq : Tendsto (fun j => ‖(hv j).toLp (v j)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [toLp_norm_sq] using hEnergy
  have hNorm : Tendsto (fun j => ‖(hv j).toLp (v j)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hNorm)

private theorem cutoff_smul_toLp_tendsto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (K : Representative) (ν : ℝ)
    {v : Complement K → V} (hv : MemLp v 2 (patchedConeMeasure K ν)) :
    Tendsto (fun j : ℕ => (cutoff_smul_memLp K ν hv j).toLp
      (fun q => cutoffAt K j q • v q)) atTop (𝓝 (hv.toLp v)) := by
  let μ := patchedConeMeasure K ν
  let z (j : ℕ) (q : Complement K) := cutoffAt K j q • v q
  let loss (j : ℕ) (q : Complement K) := nativeCutoffError K (nativeCutoffWidth K j) q • v q
  have hEq (j : ℕ) : loss j = v - z j := by
    funext q
    change (1 - cutoffAt K j q) • v q = v q - cutoffAt K j q • v q
    rw [sub_smul, one_smul]
  have hz (j : ℕ) : MemLp (z j) 2 μ := cutoff_smul_memLp K ν hv j
  have hLoss (j : ℕ) : MemLp (loss j) 2 μ := (hEq j).symm ▸ hv.sub (hz j)
  have hWeight := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hEnergy : Tendsto (fun j => ∫ q, ‖loss j q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    apply (nativeCutoff_weighted_error_tendsto K ν (fun q => ‖v q‖ ^ 2) hWeight).congr'
    filter_upwards with j
    apply integral_congr_ae
    filter_upwards with q
    have hr := nativeCutoffError_range K (nativeCutoffWidth K j) q
    change _ = ‖nativeCutoffError K (nativeCutoffWidth K j) q • v q‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg hr.1]
  have hLimit := (tendsto_const_nhds (x := hv.toLp v)).sub
    (toLp_tendsto_zero_of_energy loss hLoss hEnergy)
  rw [sub_zero] at hLimit
  apply hLimit.congr
  intro j
  have hLossLp : (hLoss j).toLp (loss j) = hv.toLp v - (hz j).toLp (z j) := by
    exact ((hLoss j).toLp_congr (hv.sub (hz j)) (Eventually.of_forall (congrFun (hEq j)))).trans
      (hv.toLp_sub (hz j))
  rw [hLossLp, sub_sub_cancel]

private theorem cutoff_energy_integrable (K : Representative) {ν : ℝ} (hν : 0 < ν)
    (j : ℕ) :
    Integrable (nativeEnergy K ν 1 (nativeCutoffWidth K j)) (patchedConeMeasure K ν) :=
  nativeEnergy_integrable K (nativeCutoffWidth_pos K j) hν 1 (nativeCutoffWidth_small K j)

private theorem cutoff_gradient_memLp (K : Representative) {ν : ℝ} (hν : 0 < ν)
    (j : ℕ) :
    MemLp (coneGradient K ν (cutoffAt K j)) 2 (patchedConeMeasure K ν) := by
  have hc : Continuous (coneGradient K ν (cutoffAt K j)) :=
    coneGradient_continuous K hν.ne' (cutoffAt K j) (cutoff_smooth K j)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simpa only [cutoffAt, coneGradient_cutoff_sq K hν.ne'] using cutoff_energy_integrable K hν j

private theorem outer_memLp_of_bound {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (f g : P → E3) (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ) {M : ℝ}
    (hM : ∀ q, ‖g q‖ ≤ M) :
    MemLp (fun q => outer (f q) (g q)) 2 μ := by
  have hMeas : AEStronglyMeasurable (fun q => outer (f q) (g q)) μ :=
    Continuous.comp_aestronglyMeasurable₂ (μ := μ) (g := outer) (f := f) (f' := g)
      continuous_outer hf.aestronglyMeasurable hg
  apply hf.of_le_mul (c := M) hMeas
  exact Eventually.of_forall fun q =>
    (outer_norm_le (f q) (g q)).trans
      ((mul_le_mul_of_nonneg_left (hM q) (norm_nonneg (f q))).trans_eq (mul_comm _ _))

private theorem cutoff_outer_tendsto (K : Representative) {ν : ℝ} (hν : 0 < ν)
    (v : Complement K → E3) (hV : AEStronglyMeasurable v (patchedConeMeasure K ν))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ q, ‖v q‖ ≤ M) :
    let correction := fun (j : ℕ) (q : Complement K) =>
      outer (coneGradient K ν (cutoffAt K j) q) (v q)
    ∃ hCorr : ∀ j, MemLp (correction j) 2 (patchedConeMeasure K ν),
      Tendsto (fun j => (hCorr j).toLp (correction j)) atTop (𝓝 0) := by
  intro correction
  let μ := patchedConeMeasure K ν
  let energy (j : ℕ) := nativeEnergy K ν 1 (nativeCutoffWidth K j)
  let d (j : ℕ) := coneGradient K ν (cutoffAt K j)
  have hCorr (j : ℕ) : MemLp (correction j) 2 μ :=
    outer_memLp_of_bound μ (d j) v (cutoff_gradient_memLp K hν j) hV hBound
  refine ⟨hCorr, toLp_tendsto_zero_of_energy correction hCorr ?_⟩
  have hEnergyLimit : Tendsto
      (fun j => (∫ q, energy j q ∂μ) * M ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_mul, energy] using
      ((nativeEnergy_tendsto_zero K hν 1).comp (nativeCutoffWidth_tendsto K)).mul_const (M ^ 2)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hEnergyLimit
  rw [← integral_mul_const]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm (hCorr j).aestronglyMeasurable).mp
    (hCorr j)) ((cutoff_energy_integrable K hν j).mul_const _) ?_
  intro q
  have hPoint : ‖correction j q‖ ≤ ‖d j q‖ * M :=
    (outer_norm_le (d j q) (v q)).trans
      (mul_le_mul_of_nonneg_left (hBound q) (norm_nonneg (d j q)))
  change ‖correction j q‖ ^ 2 ≤ energy j q * M ^ 2
  rw [show energy j q = ‖d j q‖ ^ 2 from
    (coneGradient_cutoff_sq K hν.ne' (nativeCutoffWidth K j) q).symm, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM)).2 hPoint

private theorem cutoff_eventually_one_germ (K : Representative) (q : Complement K) :
    ∀ᶠ j : ℕ in atTop, cutoffAt K j =ᶠ[𝓝 q] (fun _ => (1 : ℝ)) := by
  by_cases hp : q ∈ puncturedTube K
  · have hRad : 0 < ‖(tubeInverse K q).2‖ :=
      norm_pos_iff.mpr (tubeInverse_normal_ne_zero K hp)
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (nativeCutoffWidth_tendsto K)
    filter_upwards [ht.eventually (Iio_mem_nhds hRad)] with j hj
    exact nativeCutoff_one_germ K (nativeCutoffWidth_pos K j) hp hj
  · have hOutside : q ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    filter_upwards with j
    filter_upwards [(cutoffRegion_isClosed K).isOpen_compl.mem_nhds hOutside] with r hr
    exact nativeCutoff_eq_one_outside K (nativeCutoffWidth_pos K j)
      ((nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)).le hr

private theorem cauchy_of_two_controls {G A B : Type*}
    [SeminormedAddCommGroup G] [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    (w : ℕ → G) (y : ℕ → A) (z : ℕ → B) {C : ℝ} (hC : 0 < C)
    (hy : CauchySeq y) (hz : CauchySeq z)
    (hBound : ∀ i j, ‖w i - w j‖ ≤ C * (‖y i - y j‖ + ‖z i - z j‖)) :
    CauchySeq w := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Ny, hy⟩ := Metric.cauchySeq_iff.mp hy δ hδ
  obtain ⟨Nz, hz⟩ := Metric.cauchySeq_iff.mp hz δ hδ
  refine ⟨max Ny Nz, fun i hi j hj => ?_⟩
  have hyi := hy i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
  have hzi := hz i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  rw [dist_eq_norm] at hyi hzi ⊢
  calc
    _ ≤ C * (‖y i - y j‖ + ‖z i - z j‖) := hBound i j
    _ < C * (δ + δ) := mul_lt_mul_of_pos_left (add_lt_add hyi hzi) hC
    _ = ε := by dsimp only [δ]; field_simp; ring

/-- The actual scalar end estimate recovers the full L² jet of the original bounded smooth slice. -/
theorem the_same_original_end_bounded_curl_div_slices_recover_their_actual_full_jet :
    ExpectedWholeB2457 := by
  intro K n hnpos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X inGraph value jet rows projectCurl projectDiv cut
  obtain ⟨Q, hQae, hQcore, _, _, _, C, hC, hEstimate⟩ :=
    the_original_end_closed_scalar_graph_has_its_actual_continuous_curl_div K n hnpos hn
  refine ⟨Q, C, hC, hQae, hEstimate, ?_⟩
  intro a ha h₀ hRow hBound
  have hν : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  obtain ⟨M₀, hM₀⟩ := hBound
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hValueBound (q : P) : ‖readZero a q‖ ≤ M := (hM₀ q).trans (le_max_left _ _)
  let b (j : ℕ) : F := fun q => cut j q • a q
  let d (j : ℕ) : P → L := coneGradient K (n : ℝ) (cut j)
  let correction (j : ℕ) (q : P) : V := outer (d j q) (readZero a q)
  obtain ⟨hCorrection, hCorrectionLimit⟩ := cutoff_outer_tendsto K hν (readZero a)
    h₀.aestronglyMeasurable hM hValueBound
  have hLift (j : ℕ) : liftOnAxis (b j) := by
    intro s
    let r := Real.exp (-2 * nativeCutoffWidth K j)
    refine ⟨r, Real.exp_pos _, inner_cutoff_radius_le K j, ?_⟩
    refine ⟨fun _ => (0 : E →L[ℝ] ℝ), contDiffOn_const, fun _ _ _ _ => rfl, ?_⟩
    intro x hx hne
    obtain ⟨hq, hzero⟩ := covered_point_in_inner K n j s x hx.2 hne
    refine ⟨hq, ?_⟩
    intro v
    have hb : b j ⟨Φ s x, hq⟩ = 0 := by
      change cutoffAt K j ⟨Φ s x, hq⟩ • a ⟨Φ s x, hq⟩ = 0
      rw [hzero, zero_smul]
    change (0 : ℝ) = b j ⟨Φ s x, hq⟩ _
    simp only [hb, _root_.zero_apply]
  have hCut (j : ℕ) :=
    the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows
      K n hnpos hn a (cut j) ha (cutoff_smooth K j)
  have hZero (j : ℕ) (q : P) : readZero (b j) q = cut j q • readZero a q := (hCut j).2.1 q
  let r : P → WithLp 2 (L × ℝ) := fun q => rows (readJet a q)
  let rCut (j : ℕ) : P → WithLp 2 (L × ℝ) := fun q => rows (readJet (b j) q)
  have hRowCut (j : ℕ) (q : P) :
      rCut j q = cut j q • r q + rowsCLM (correction j q) := by
    rw [rowsCLM_eq]
    exact (hCut j).2.2.2.1 q
  let scaledValue (j : ℕ) (q : P) := cut j q • readZero a q
  let scaledRow (j : ℕ) (q : P) := cut j q • r q
  have hScaledValue (j : ℕ) : MemLp (scaledValue j) 2 μ := cutoff_smul_memLp K (n : ℝ) h₀ j
  have hScaledRow (j : ℕ) : MemLp (scaledRow j) 2 μ := cutoff_smul_memLp K (n : ℝ) hRow j
  have hbZero (j : ℕ) : MemLp (readZero (b j)) 2 μ :=
    (memLp_congr_ae (Eventually.of_forall (hZero j))).2 (hScaledValue j)
  have hbJet (j : ℕ) : MemLp (readJet (b j)) 2 μ := by
    have hCont : Continuous (readJet (b j)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 => ℝ)).comp
        (continuous_pi fun ij => actual_jet_row_continuous K n hn (T (b j))
          (hCut j).1 ij.1 ij.2)
    have hc : HasCompactSupport (cut j) :=
      nativeCutoff_hasCompactSupport K (nativeCutoffWidth_pos K j) (inner_cutoff_radius_le K j)
    exact hCont.memLp_of_hasCompactSupport (((hCut j).2.2.2.2.2.1 hc).2.2.1)
  -- Each compactly supported cutoff belongs to the original smooth core.
  let aCut (j : ℕ) : Core := ⟨b j, (hCut j).1, hLift j, hbZero j, hbJet j⟩
  let u (j : ℕ) : X := inGraph (aCut j)
  have hValueLimit : Tendsto (fun j => value (u j)) atTop (𝓝 (h₀.toLp (readZero a))) := by
    apply (cutoff_smul_toLp_tendsto K (n : ℝ) h₀).congr
    intro j
    exact (hScaledValue j).toLp_congr (hbZero j)
      (Eventually.of_forall fun q => (hZero j q).symm)
  let eRow (j : ℕ) : P → WithLp 2 (L × ℝ) := rowsCLM ∘ correction j
  have heRow (j : ℕ) : MemLp (eRow j) 2 μ := rowsCLM.comp_memLp' (hCorrection j)
  let liftRows := rowsCLM.compLpL 2 μ
  have hELp (j : ℕ) :
      (heRow j).toLp (eRow j) = liftRows ((hCorrection j).toLp (correction j)) := by
    apply Lp.ext
    filter_upwards [(heRow j).coeFn_toLp, rowsCLM.coeFn_compLpL
      ((hCorrection j).toLp (correction j)), (hCorrection j).coeFn_toLp] with q he hl hc
    calc
      _ = rowsCLM (correction j q) := he
      _ = rowsCLM (((hCorrection j).toLp (correction j)) q) := congrArg rowsCLM hc.symm
      _ = _ := hl.symm
  have hELimit : Tendsto (fun j => (heRow j).toLp (eRow j)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => liftRows ((hCorrection j).toLp (correction j))) atTop
        (𝓝 (liftRows 0)) := (liftRows.continuous.tendsto 0).comp hCorrectionLimit
    rw [map_zero] at ht
    exact ht.congr fun j => (hELp j).symm
  have hRowLp (j : ℕ) : MemLp (rCut j) 2 μ :=
    (memLp_congr_ae (Eventually.of_forall (hRowCut j))).2 ((hScaledRow j).add (heRow j))
  have hRowLimit : Tendsto (fun j => (hRowLp j).toLp (rCut j)) atTop (𝓝 (hRow.toLp r)) := by
    have ht := (cutoff_smul_toLp_tendsto K (n : ℝ) hRow).add hELimit
    rw [add_zero] at ht
    apply ht.congr
    intro j
    exact ((hScaledRow j).toLp_add (heRow j)).symm.trans
      (((hScaledRow j).add (heRow j)).toLp_congr (hRowLp j)
        (Eventually.of_forall fun q => (hRowCut j q).symm))
  let rowLimit : WithLp 2 W :=
    WithLp.toLp 2 (projectCurl (hRow.toLp r), projectDiv (hRow.toLp r))
  have hQLimit : Tendsto (fun j => Q (u j)) atTop (𝓝 rowLimit) := by
    have ht :=
      ((WithLp.prod_continuous_toLp 2 H (Lp ℝ 2 μ)).tendsto
        (projectCurl (hRow.toLp r), projectDiv (hRow.toLp r))).comp
        (((projectCurl.continuous.tendsto (hRow.toLp r)).comp hRowLimit).prodMk_nhds
          ((projectDiv.continuous.tendsto (hRow.toLp r)).comp hRowLimit))
    apply ht.congr
    intro j
    obtain ⟨p, hpCurl, hpDiv, _⟩ := hQcore (aCut j)
    apply WithLp.ofLp_injective 2
    have hpEq : (hRowLp j).toLp (rCut j) = p.toLp (rCut j) :=
      (hRowLp j).toLp_congr p (Eventually.of_forall fun _ => rfl)
    exact Prod.ext ((congrArg projectCurl hpEq).trans hpCurl.symm)
      ((congrArg projectDiv hpEq).trans hpDiv.symm)
  -- The estimate on differences controls the full jet by the two convergent reads.
  have hJetCauchy : CauchySeq (fun j => jet (u j)) := by
    apply cauchy_of_two_controls (fun j => jet (u j)) (fun j => Q (u j))
      (fun j => value (u j)) hC hQLimit.cauchySeq hValueLimit.cauchySeq
    intro i j
    have hi := hEstimate (u i - u j)
    change ‖jet (u i - u j)‖ ≤ C * (‖Q (u i - u j)‖ + ‖value (u i - u j)‖) at hi
    have hJetSub : jet (u i - u j) = jet (u i) - jet (u j) := rfl
    have hValueSub : value (u i - u j) = value (u i) - value (u j) := rfl
    rw [hJetSub, hValueSub, map_sub] at hi
    exact hi
  obtain ⟨J, hJetLimit⟩ := cauchySeq_tendsto_of_complete hJetCauchy
  have hEventuallyJet (q : P) : ∀ᶠ j in atTop, readJet (b j) q = readJet a q := by
    filter_upwards [cutoff_eventually_one_germ K q] with j hj
    have hOne : cut j q = 1 := hj.eq_of_nhds
    have hDer : mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (cut j) q = 0 := by
      rw [hj.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    apply WithLp.ofLp_injective 2
    funext ij
    have h := (hCut j).2.2.1 q ij.1 ij.2
    change readJet (b j) q ij = cut j q * readJet a q ij +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (cut j q)
        (mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (cut j) q (e q ij.1))) * a q (e q ij.2) at h
    simpa only [hOne, hDer, _root_.zero_apply, map_zero, one_mul, zero_mul, add_zero] using h
  -- The cutoff is eventually a constant germ at each regular point.
  have hReps : ∀ᵐ q ∂μ, ∀ j : ℕ, jet (u j) q = readJet (b j) q :=
    ae_all_iff.mpr fun j => (hbJet j).coeFn_toLp
  obtain ⟨σ, hσ, hσAE⟩ := (tendstoInMeasure_of_tendsto_Lp hJetLimit).exists_seq_tendsto_ae
  have hExactJet : (J : P → V) =ᵐ[μ] readJet a := by
    filter_upwards [hσAE, hReps] with q hq hrep
    apply tendsto_nhds_unique hq
    apply tendsto_const_nhds.congr'
    filter_upwards [hσ.tendsto_atTop.eventually (hEventuallyJet q)] with j hj
    exact ((hrep (σ j)).trans hj).symm
  let h₁ : MemLp (readJet a) 2 μ := (Lp.memLp J).ae_eq hExactJet
  have hJ : J = h₁.toLp (readJet a) := Lp.ext (hExactJet.trans h₁.coeFn_toLp.symm)
  let target : WithLp 2 (H × H₁) := WithLp.toLp 2 (h₀.toLp (readZero a), h₁.toLp (readJet a))
  have hGraphLimit : Tendsto (fun j => graph (aCut j)) atTop (𝓝 target) :=
    ((WithLp.prod_continuous_toLp 2 H H₁).tendsto
      (h₀.toLp (readZero a), h₁.toLp (readJet a))).comp (hValueLimit.prodMk_nhds (hJ ▸ hJetLimit))
  have hClosed : IsClosed (X : Set (WithLp 2 (H × H₁))) := Submodule.isClosed_topologicalClosure _
  have hTarget : target ∈ X :=
    hClosed.mem_of_tendsto hGraphLimit (Eventually.of_forall fun j => (u j).property)
  let x : X := ⟨target, hTarget⟩
  have hSubtypeLimit : Tendsto u atTop (𝓝 x) := tendsto_subtype_rng.mpr hGraphLimit
  have hQx : Q x = rowLimit :=
    tendsto_nhds_unique ((Q.continuous.tendsto x).comp hSubtypeLimit) hQLimit
  refine ⟨h₁, x, aCut, rfl, fun _ _ => rfl, hGraphLimit, ?_, ?_, ?_⟩
  · rw [hQx]
  · rw [hQx]
  · exact hEstimate x

end KnotHolonomy.ProofExecution20261113.OriginalEndBoundedCurlDivSlicesRecoverTheirActualFullJet
