import KnotHolonomy.Dots.Development.FixedConeBridge.FriedrichsStrongConvergence

/-! Genuine graph regularization of the existing variable spatial operator.
An actual L2 distributional pair produces actual H1 fields whose values and
variable operator outputs converge in L2. No H1 assumption on the input,
smallness of the principal perturbation, or graph-density certificate occurs.
The native exterior coordinate transport is a subsequent, separate task. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Topology

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

theorem distributionPost_convolution (A : ComplexForm →L[ℂ] ComplexForm)
    (k : 𝓢(Spatial, ℂ)) (u : 𝓢'(Spatial, ComplexForm)) :
    distributionPost A (distributionConvolution k u) =
      distributionConvolution k (distributionPost A u) := by
  ext phi : 1
  rfl

theorem spatialDistributionDirac_convolution (k : 𝓢(Spatial, ℂ))
    (u : 𝓢'(Spatial, ComplexForm)) :
    spatialDistributionDirac (distributionConvolution k u) =
      distributionConvolution k (spatialDistributionDirac u) := by
  simp only [spatialDistributionDirac, distributionConvolution_derivative,
    distributionPost_convolution, map_sum]

/-- Exact variable distributional commutator, using the already constructed
principal error rather than a postulated L2 remainder. -/
theorem variableDistribution_convolution_commutator
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2) :
    variableDistributionOperator a b (distributionConvolution k (u : 𝓢'(Spatial, ComplexForm))) =
      distributionConvolution k (variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm))) +
      (principalFriedrichsRemainder a k u : 𝓢'(Spatial, ComplexForm)) +
      matrixDistributionAction b (distributionConvolution k (u : 𝓢'(Spatial, ComplexForm))) -
      distributionConvolution k (matrixDistributionAction b (u : 𝓢'(Spatial, ComplexForm))) := by
  have hp := eq_add_of_sub_eq (principal_friedrichs_commutator a k hk u)
  simp only [variableDistributionOperator, spatialDistributionDirac_convolution, map_add]
  rw [hp]
  abel

/-- The whole actual variable-coefficient mollification error in L2. -/
def variableMollifierRemainder
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
  principalFriedrichsRemainder a k u +
    matrixL2Multiplier b.toBoundedContinuousFunction (schwartzConvolutionL2 k u) -
    schwartzConvolutionL2 k (matrixL2Multiplier b.toBoundedContinuousFunction u)

theorem variableMollifierRemainder_tendsto_zero
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u : SpatialL2) :
    Tendsto (fun n => variableMollifierRemainder a b (rescaledSchwartz (e n) (he n) k hk) u)
      atTop (𝓝 0) := by
  have hp := principalFriedrichsRemainder_tendsto_zero a k hk hm e he helim u
  let B : SpatialL2 →L[ℂ] SpatialL2 := matrixL2Multiplier b.toBoundedContinuousFunction
  have hl := B.continuous.tendsto u |>.comp
    (normalized_rescaledConvolution_tendsto k hk hm u e he helim)
  have hr := normalized_rescaledConvolution_tendsto k hk hm (B u) e he helim
  simpa only [variableMollifierRemainder, zero_add, sub_self, Function.comp_def]
    using (hp.add hl).sub hr

/-- The mollified H1 field has the literal original variable operator output. -/
theorem variable_mollified_H1_output
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u g : SpatialL2)
    (hg : variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm)) =
      (g : 𝓢'(Spatial, ComplexForm)))
    (v : SpatialH1) (hv : EuclideanDerivatives.value v = schwartzConvolutionL2 k u) :
    variableH1Operator (fun j => (a j).toBoundedContinuousFunction) b.toBoundedContinuousFunction v =
      schwartzConvolutionL2 k g + variableMollifierRemainder a b k u := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ComplexForm) (μ := (volume : Measure Spatial)) (p := 2))
  change (variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
    b.toBoundedContinuousFunction v : 𝓢'(Spatial, ComplexForm)) = _
  rw [variableH1Operator_distribution, hv, schwartzConvolutionL2_distribution k hk u,
    variableDistribution_convolution_commutator a b k hk u, hg,
    ← schwartzConvolutionL2_distribution k hk g,
    ← schwartzConvolutionL2_distribution k hk u,
    ← matrixL2Multiplier_distribution b (schwartzConvolutionL2 k u),
    ← matrixL2Multiplier_distribution b u,
    ← schwartzConvolutionL2_distribution k hk (matrixL2Multiplier b.toBoundedContinuousFunction u)]
  simp only [variableMollifierRemainder, ← Lp.toTemperedDistributionCLM_apply, map_add, map_sub]
  abel

/-- Every actual variable L2 weak pair is an L2 graph limit of genuine H1
fields. The mollifier, shrinking sequence, and all graph outputs are explicit. -/
theorem exists_variable_H1_graph_sequence
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u g : SpatialL2)
    (hg : variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm)) =
      (g : 𝓢'(Spatial, ComplexForm))) :
    ∃ v : ℕ → SpatialH1,
      (∀ n, EuclideanDerivatives.value (v n) =
        schwartzConvolutionL2 (rescaledSchwartz (e n) (he n) k hk) u) ∧
      Tendsto (fun n => (EuclideanDerivatives.value (v n),
        variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
          b.toBoundedContinuousFunction (v n))) atTop (𝓝 (u,g)) := by
  choose v hv hvD hvnorm hvbound using fun n =>
    schwartzConvolutionL2_existing_H1 (rescaledSchwartz (e n) (he n) k hk)
      (rescaledKernel_compact (e n) (he n) k hk) u
  refine ⟨v, hv, ?_⟩
  have ht := normalized_rescaledConvolution_tendsto k hk hm u e he helim
  have ho := (normalized_rescaledConvolution_tendsto k hk hm g e he helim).add
    (variableMollifierRemainder_tendsto_zero a b k hk hm e he helim u)
  have hid : ∀ n, variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
      b.toBoundedContinuousFunction (v n) =
      schwartzConvolutionL2 (rescaledSchwartz (e n) (he n) k hk) g +
      variableMollifierRemainder a b (rescaledSchwartz (e n) (he n) k hk) u := by
    intro n
    exact variable_mollified_H1_output a b (rescaledSchwartz (e n) (he n) k hk)
      (rescaledKernel_compact (e n) (he n) k hk) u g hg (v n) (hv n)
  simpa only [hv, hid, add_zero] using ht.prodMk_nhds ho

end KnotHolonomy.Dots.Development.FixedConeBridge
