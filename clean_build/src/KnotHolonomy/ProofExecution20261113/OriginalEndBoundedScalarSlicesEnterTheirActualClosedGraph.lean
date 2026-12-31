import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarSlicesEnterTheirActualClosedGraph

set_option linter.unusedVariables false in
def ExpectedWholeB2402 : Prop :=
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
    let cut := fun j : ℕ =>
      DiagonalCutoff.nativeCutoff K (DiagonalCutoff.nativeCutoffWidth K j)
    ∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
      ∀ (h₀ : MemLp (readZero a) 2 μ) (h₁ : MemLp (readJet a) 2 μ),
        (∃ M : ℝ, ∀ q : P, ‖readZero a q‖ ≤ M) →
        let y := (WithLp.toLp 2 (h₀.toLp (readZero a), h₁.toLp (readJet a)) :
          WithLp 2 (H × H₁))
        ∃ (x : X) (aCut : ℕ → Core), x.val = y ∧
          (∀ j q, (aCut j).val q = cut j q • a q) ∧
          Tendsto (fun j => graph (aCut j)) atTop (𝓝 y)


open KnotHolonomy.Family.KnotComplement (Complement)
open DiagonalCutoff ReferenceConnection
open OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)
open OriginalEndScalarCutoffHasItsActualSpatialGraphRows
  (the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows)
open private outer outer_norm_le continuous_outer from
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

/-- The original native cutoff sequence carries bounded smooth slices into the actual graph closure. -/
theorem the_same_original_end_bounded_scalar_slices_enter_their_actual_closed_graph :
    ExpectedWholeB2402 := by
  intro K n hnpos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X cut a ha h₀ h₁ hBound y
  have hν : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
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
  have hJet (j : ℕ) (q : P) :
      readJet (b j) q = cut j q • readJet a q + correction j q := by
    apply WithLp.ofLp_injective 2
    funext ij
    change readJet (b j) q ij = cut j q * readJet a q ij + d j q ij.1 * readZero a q ij.2
    exact (hCut j).2.2.1 q ij.1 ij.2
  let scaledValue (j : ℕ) (q : P) := cut j q • readZero a q
  let scaledJet (j : ℕ) (q : P) := cut j q • readJet a q
  have hScaledValue (j : ℕ) : MemLp (scaledValue j) 2 μ := cutoff_smul_memLp K (n : ℝ) h₀ j
  have hScaledJet (j : ℕ) : MemLp (scaledJet j) 2 μ := cutoff_smul_memLp K (n : ℝ) h₁ j
  have hbZero (j : ℕ) : MemLp (readZero (b j)) 2 μ :=
    (memLp_congr_ae (Eventually.of_forall (hZero j))).2 (hScaledValue j)
  have hbJet (j : ℕ) : MemLp (readJet (b j)) 2 μ :=
    (memLp_congr_ae (Eventually.of_forall (hJet j))).2 ((hScaledJet j).add (hCorrection j))
  let aCut (j : ℕ) : Core := ⟨b j, (hCut j).1, hLift j, hbZero j, hbJet j⟩
  have hValueLimit : Tendsto (fun j => (hbZero j).toLp (readZero (b j))) atTop
      (𝓝 (h₀.toLp (readZero a))) := by
    have ht := cutoff_smul_toLp_tendsto K (n : ℝ) h₀
    apply ht.congr
    intro j
    exact (hScaledValue j).toLp_congr (hbZero j)
      (Eventually.of_forall fun q => (hZero j q).symm)
  have hJetLimit : Tendsto (fun j => (hbJet j).toLp (readJet (b j))) atTop
      (𝓝 (h₁.toLp (readJet a))) := by
    have ht := (cutoff_smul_toLp_tendsto K (n : ℝ) h₁).add hCorrectionLimit
    rw [add_zero] at ht
    apply ht.congr
    intro j
    exact ((hScaledJet j).toLp_add (hCorrection j)).symm.trans
      (((hScaledJet j).add (hCorrection j)).toLp_congr (hbJet j)
        (Eventually.of_forall fun q => (hJet j q).symm))
  have hLimit : Tendsto (fun j => graph (aCut j)) atTop (𝓝 y) :=
    ((WithLp.prod_continuous_toLp 2 H H₁).tendsto
      (h₀.toLp (readZero a), h₁.toLp (readJet a))).comp (hValueLimit.prodMk_nhds hJetLimit)
  have hSpan : (Submodule.span ℝ (range graph) : Set (WithLp 2 (H × H₁))) = range graph :=
    (the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hnpos hn).2.2.2.1
  have hClosure : (X : Set (WithLp 2 (H × H₁))) = closure (range graph) := by
    change ((Submodule.span ℝ (range graph)).topologicalClosure : Set (WithLp 2 (H × H₁))) = _
    rw [Submodule.topologicalClosure_coe, hSpan]
  have hy : y ∈ X := by
    change y ∈ (X : Set (WithLp 2 (H × H₁)))
    rw [hClosure]
    exact mem_closure_of_tendsto hLimit (Eventually.of_forall fun j => mem_range_self (aCut j))
  exact ⟨⟨y, hy⟩, aCut, rfl, fun _ _ => rfl, hLimit⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarSlicesEnterTheirActualClosedGraph
