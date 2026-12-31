import KnotHolonomy.ProofExecution20261113.OriginalEveryPuncturedScalarDensityEquationHasOneSmoothRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalOneVariableDivergenceColumnAndThreeConstantCurlColumnsRecoverTheFlatSymbol

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

open OriginalEveryPuncturedScalarDensityEquationHasOneSmoothRepresentative
open OriginalOneVariableDivergenceColumnAndThreeConstantCurlColumnsRecoverTheFlatSymbol

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarEllipticTestNeedsOnlyOneNormalizedMetricAtTheCenter

private theorem choose_window
    (U : Set V) (ho : IsOpen U) (hu : (0 : V) ∈ U)
    (P : V → Fin 4 → (C →L[ℝ] C))
    (hp : ∀ j, ContDiffOn ℝ ∞ (fun z => P z j) U)
    (hflat : ∀ j, P 0 j = signedPrincipal 1 (-1) j) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) (4 * r) ⊆ U ∧
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖P z j - signedPrincipal 1 (-1) j‖ ≤ 1 / 16) := by
  have hU := ho.mem_nhds hu
  have hbox : ∀ᶠ z : V in 𝓝 0, ∀ i : Fin 4,
      z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi := by
    apply Filter.eventually_all.mpr
    intro i
    let l : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have h0 : l 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
      rw [map_zero]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
    exact (l.continuous.continuousAt : ContinuousAt l 0).tendsto.eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h0))
  have hsmall : ∀ᶠ z : V in 𝓝 0, ∀ j,
      ‖P z j - signedPrincipal 1 (-1) j‖ ≤ 1 / 16 := by
    apply Filter.eventually_all.mpr
    intro j
    have hj : ContinuousAt (fun z => P z j) 0 :=
      (hp j).continuousOn.continuousAt hU
    have hnorm : ContinuousAt (fun z => ‖P z j - signedPrincipal 1 (-1) j‖) 0 :=
      (hj.sub continuousAt_const).norm
    have hlt : ‖P 0 j - signedPrincipal 1 (-1) j‖ < 1 / 16 := by
      rw [hflat j, sub_self, norm_zero]
      norm_num
    have he : ∀ᶠ z : V in 𝓝 0, ‖P z j - signedPrincipal 1 (-1) j‖ < 1 / 16 :=
      hnorm.tendsto.eventually (gt_mem_nhds hlt)
    exact he.mono fun _ hz => le_of_lt hz
  have hall : ∀ᶠ z : V in 𝓝 0, z ∈ U ∧
      (∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ j, ‖P z j - signedPrincipal 1 (-1) j‖ ≤ 1 / 16) :=
    (eventually_mem_set.mpr hU).and (hbox.and hsmall)
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hall
  refine ⟨s / 4, by positivity, ?_⟩
  rw [show 4 * (s / 4) = s by ring]
  exact ⟨fun _ hz => (hsub hz).1, fun _ hz => (hsub hz).2.1,
    fun _ hz => (hsub hz).2.2⟩

private theorem local_integral
    {W U : Set V} (hw : W ⊆ U) (g : V → ℝ)
    (hz : ∀ z, z ∉ W → g z = 0) :
    (∫ z in W, g z) = ∫ z in U, g z := by
  calc
    _ = ∫ z, g z := setIntegral_eq_integral_of_forall_compl_eq_zero hz
    _ = _ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun z h => hz z (fun h' => h (hw h'))

private theorem restrict_scalar_tests
    (U W Z : Set V) (hw : W ⊆ U) (A : V → G4) (X : V → Fin 4 → ℝ) :
    let μ := (volume : Measure V).restrict U
    let ν := (volume : Measure V).restrict W
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ W \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) ν ∧
        (∫ z, X z i * d f j z ∂ν) = ∫ z, X z j * d f i z ∂ν) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g ν ∧ (∫ z, g z ∂ν) = 0)) := by
  intro μ ν b d h f hf hk hs
  have hμ : ν ≤ μ := Measure.restrict_mono hw le_rfl
  have hsU : tsupport f ⊆ U \ Z := fun _ hz => ⟨hw (hs hz).1, (hs hz).2⟩
  obtain ⟨hc, hg⟩ := h f hf hk hsU
  have hd (z : V) (hz : z ∉ W) (j : Fin 4) : d f j z = 0 := by
    have hout : z ∉ tsupport f := fun h' => hz (hs h').1
    change fderiv ℝ f z (b j) = 0
    simp [fderiv_of_notMem_tsupport ℝ hout]
  have he (i j : Fin 4) :
      (∫ z, X z i * d f j z ∂ν) = ∫ z, X z i * d f j z ∂μ :=
    local_integral hw (fun z => X z i * d f j z)
      (fun z hz => by rw [hd z hz j, mul_zero])
  constructor
  · intro i j
    exact ⟨(hc i j).1.mono_measure hμ,
      (he i j).trans ((hc i j).2.trans (he j i).symm)⟩
  · intro g
    have heq : (∫ z, g z ∂ν) = ∫ z, g z ∂μ := by
      apply local_integral hw g
      intro z hz
      simp only [g, hd z hz, mul_zero, Finset.sum_const_zero]
    exact ⟨hg.1.mono_measure hμ, heq.trans hg.2⟩

theorem the_scalar_elliptic_test_needs_only_one_normalized_metric_at_the_center :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ U : Set V, IsOpen U → (0 : V) ∈ U →
    let μ₀ := (volume : Measure V).restrict U
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ A : V → G4, ContDiffOn ℝ ∞ A U → A 0 = 1 →
    ∀ X : V → Fin 4 → ℝ, (∀ i, MemLp (fun z => X z i) 2 μ₀) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ₀ ∧
        (∫ z, X z i * d f j z ∂μ₀) = ∫ z, X z j * d f i z ∂μ₀) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ₀ ∧ (∫ z, g z ∂μ₀) = 0)) →
    ∃ t > 0, Metric.closedBall (0 : V) t ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) (Metric.ball 0 t)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball 0 t)] X := by
  intro c L hc Z U ho hu μ₀ b A ha ha0 X hx d htest
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
  let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k
  let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k
  let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0)
  have hsymbol :=
    one_variable_divergence_column_and_three_constant_curl_columns_recover_the_flat_symbol
  obtain ⟨hp, hf, _⟩ := hsymbol.2.2 U A ha
  obtain ⟨r, hr, hU, hbox, hsmall⟩ := choose_window U ho hu P hp (hf 0 ha0)
  let W := Metric.ball (0 : V) (4 * r)
  have hw : W ⊆ U := Metric.ball_subset_closedBall.trans hU
  have hxW (i : Fin 4) : MemLp (fun z => X z i) 2 ((volume : Measure V).restrict W) :=
    MemLp.mono_measure (Measure.restrict_mono hw le_rfl) (hx i)
  have hW := restrict_scalar_tests U W Z hw A X htest
  obtain ⟨t, ht, htr, H, hs, he⟩ :=
    every_punctured_scalar_density_equation_has_one_smooth_representative
      c L hc r hr A (ha.mono hw) X hxW hW hbox hsmall
  have hle : t ≤ 4 * r := by linarith
  exact ⟨t, ht, (Metric.closedBall_subset_closedBall hle).trans hU, H, hs, he⟩

private theorem checkedExpected :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ U : Set V, IsOpen U → (0 : V) ∈ U →
    let μ₀ := (volume : Measure V).restrict U
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ A : V → G4, ContDiffOn ℝ ∞ A U → A 0 = 1 →
    ∀ X : V → Fin 4 → ℝ, (∀ i, MemLp (fun z => X z i) 2 μ₀) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ₀ ∧
        (∫ z, X z i * d f j z ∂μ₀) = ∫ z, X z j * d f i z ∂μ₀) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ₀ ∧ (∫ z, g z ∂μ₀) = 0)) →
    ∃ t > 0, Metric.closedBall (0 : V) t ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) (Metric.ball 0 t)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball 0 t)] X := the_scalar_elliptic_test_needs_only_one_normalized_metric_at_the_center

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarEllipticTestNeedsOnlyOneNormalizedMetricAtTheCenter
