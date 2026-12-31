import KnotHolonomy.Dots.Development.FixedConeBridge.VariableMollifierGraph
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialCompactGraphApproximation

/-! Actual compact smooth graph approximation for the existing variable spatial
operator. Both the scalar cutoff and its full variable-principal commutator are
retained. The input is a genuine L2 distributional pair; no H1 input or graph
density assumption is introduced. Native coordinate transport is separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Topology

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

theorem matrixL2Multiplier_schwartzL2Product (a : MatrixCoefficient)
    (chi : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
    matrixL2Multiplier a (schwartzL2Product chi u) =
      schwartzL2Product chi (matrixL2Multiplier a u) := by
  apply Lp.ext
  filter_upwards [matrixL2Multiplier_ae a (schwartzL2Product chi u),
    schwartzL2Product_ae chi u,
    schwartzL2Product_ae chi (matrixL2Multiplier a u),
    matrixL2Multiplier_ae a u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- The actual derivative of the actual Schwartz cutoff, in the unchanged H1
and L2 carriers, obtained by distributional injectivity. -/
theorem spatialSchwartzCut_derivative (chi : 𝓢(Spatial, ℂ))
    (f : 𝓢(Spatial, ComplexForm)) (v : Spatial) :
    EuclideanDerivatives.derivative v
      (EuclideanSchwartzCore.lift (spatialSchwartzCut chi f)) =
      schwartzL2Product chi (EuclideanDerivatives.derivative v
        (EuclideanSchwartzCore.lift f)) +
      schwartzL2Product (∂_{v} chi) (EuclideanDerivatives.value
        (EuclideanSchwartzCore.lift f)) := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ComplexForm) (μ := (volume : Measure Spatial)) (p := 2))
  change (EuclideanDerivatives.derivative v
    (EuclideanSchwartzCore.lift (spatialSchwartzCut chi f)) :
      𝓢'(Spatial, ComplexForm)) = _
  rw [EuclideanDerivatives.derivative_is_weakDerivative, spatialSchwartzCut_value,
    schwartzL2Product_distribution, distribution_product_derivative,
    ← EuclideanDerivatives.derivative_is_weakDerivative,
    ← schwartzL2Product_distribution, ← schwartzL2Product_distribution]
  exact (map_add (Lp.toTemperedDistributionCLM ComplexForm volume 2) _ _).symm

/-- The exact bounded zero-order commutator of the displayed variable operator
with the fixed scalar cutoff. -/
def variableCutoffCommutatorCLM (chi : 𝓢(Spatial, ℂ))
    (a : Fin 3 → MatrixCoefficient) : SpatialL2 →L[ℂ] SpatialL2 :=
  spatialCutoffCommutatorCLM chi + ∑ j : Fin 3,
    (matrixL2Multiplier (a j)).comp
      (schwartzL2Product (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi))

@[simp] theorem variableCutoffCommutatorCLM_apply (chi : 𝓢(Spatial, ℂ))
    (a : Fin 3 → MatrixCoefficient) (u : SpatialL2) :
    variableCutoffCommutatorCLM chi a u = cutoffCommutator chi u +
      ∑ j : Fin 3, matrixL2Multiplier (a j)
        (schwartzL2Product (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi) u) := by
  simp only [variableCutoffCommutatorCLM, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, spatialCutoffCommutatorCLM_apply]

/-- Literal variable operator output of every compact Schwartz approximant. -/
theorem variableSchwartzCut_output (chi : 𝓢(Spatial, ℂ))
    (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient)
    (f : 𝓢(Spatial, ComplexForm)) :
    variableH1Operator a b (EuclideanSchwartzCore.lift (spatialSchwartzCut chi f)) =
      schwartzL2Product chi (variableH1Operator a b (EuclideanSchwartzCore.lift f)) +
        variableCutoffCommutatorCLM chi a
          (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f)) := by
  simp only [variableH1Operator_apply, principalPerturbation_apply,
    spatialSchwartzCut_output, spatialSchwartzCut_value, spatialSchwartzCut_derivative,
    map_add, map_sum, Finset.sum_add_distrib,
    matrixL2Multiplier_schwartzL2Product, variableCutoffCommutatorCLM_apply]
  abel

/-- Actual localization of both graph coordinates, defined on the existing H1
carrier. Its commutator only uses the input L2 value. -/
def localizedVariableGraph (chi : 𝓢(Spatial, ℂ))
    (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient) :
    SpatialH1 →L[ℂ] SpatialL2 × SpatialL2 :=
  ((schwartzL2Product chi).comp EuclideanDerivatives.value).prod
    (((schwartzL2Product chi).comp (variableH1Operator a b)) +
      ((variableCutoffCommutatorCLM chi a).comp EuclideanDerivatives.value))

@[simp] theorem localizedVariableGraph_apply (chi : 𝓢(Spatial, ℂ))
    (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient) (v : SpatialH1) :
    localizedVariableGraph chi a b v =
      (schwartzL2Product chi (EuclideanDerivatives.value v),
        schwartzL2Product chi (variableH1Operator a b v) +
          variableCutoffCommutatorCLM chi a (EuclideanDerivatives.value v)) := by
  simp only [localizedVariableGraph, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, add_apply]

/-- Compact Schwartz graph approximation of every localized actual H1 field,
with all supports inside the one displayed cutoff support. -/
theorem exists_variable_compact_H1_graph_sequence (chi : 𝓢(Spatial, ℂ))
    (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient) (v : SpatialH1) :
    ∃ f : ℕ → 𝓢(Spatial, ComplexForm),
      (∀ n, HasCompactSupport (f n : Spatial → ComplexForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n => (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)),
        variableH1Operator a b (EuclideanSchwartzCore.lift (f n)))) atTop
        (𝓝 (localizedVariableGraph chi a b v)) := by
  obtain ⟨vseq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp
    (EuclideanSchwartzCore.lift_denseRange (E := Spatial) (F := ComplexForm) v)
  choose f hf using hseq
  have hlift : Tendsto (fun n => EuclideanSchwartzCore.lift (f n)) atTop (𝓝 v) := by
    simpa only [hf] using htend
  refine ⟨fun n => spatialSchwartzCut chi (f n),
    fun n => spatialSchwartzCut_compact chi hchi (f n),
    fun n => spatialSchwartzCut_tsupport chi (f n), ?_⟩
  have hg := ((localizedVariableGraph chi a b).continuous.tendsto v).comp hlift
  simpa only [Function.comp_def, localizedVariableGraph_apply,
    spatialSchwartzCut_value, variableSchwartzCut_output] using hg

/-- Every actual variable L2 weak pair, localized by a genuine compact smooth
cutoff, is a graph limit of actual compact smooth fields. The approximants have
fixed support and both literal variable graph coordinates converge in L2. -/
theorem exists_variable_compact_weak_graph_sequence
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u g : SpatialL2)
    (hg : variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm)) =
      (g : 𝓢'(Spatial, ComplexForm))) :
    ∃ f : ℕ → 𝓢(Spatial, ComplexForm),
      (∀ n, HasCompactSupport (f n : Spatial → ComplexForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n => (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)),
        variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
          b.toBoundedContinuousFunction (EuclideanSchwartzCore.lift (f n)))) atTop
        (𝓝 (schwartzL2Product chi u, schwartzL2Product chi g +
          variableCutoffCommutatorCLM chi (fun j => (a j).toBoundedContinuousFunction) u)) := by
  let A : Fin 3 → MatrixCoefficient := fun j => (a j).toBoundedContinuousFunction
  let B : MatrixCoefficient := b.toBoundedContinuousFunction
  let S : Set (SpatialL2 × SpatialL2) := {p | ∃ f : 𝓢(Spatial, ComplexForm),
    HasCompactSupport (f : Spatial → ComplexForm) ∧ tsupport f ⊆ tsupport chi ∧
    (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f),
      variableH1Operator A B (EuclideanSchwartzCore.lift f)) = p}
  have hH1 : ∀ v : SpatialH1, localizedVariableGraph chi A B v ∈ closure S := by
    intro v
    obtain ⟨f, hc, hs, ht⟩ := exists_variable_compact_H1_graph_sequence chi hchi A B v
    exact mem_closure_iff_seq_limit.mpr ⟨fun n =>
      (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)),
        variableH1Operator A B (EuclideanSchwartzCore.lift (f n))),
      fun n => ⟨f n, hc n, hs n, rfl⟩, ht⟩
  obtain ⟨v, _, hv⟩ := exists_variable_H1_graph_sequence a b k hk hm e he helim u g hg
  have hl : Tendsto (fun n => localizedVariableGraph chi A B (v n)) atTop
      (𝓝 (schwartzL2Product chi u,
        schwartzL2Product chi g + variableCutoffCommutatorCLM chi A u)) := by
    have hvalue := (schwartzL2Product chi).continuous.tendsto u |>.comp hv.fst_nhds
    have houtput := (schwartzL2Product chi).continuous.tendsto g |>.comp hv.snd_nhds
    have hcomm := (variableCutoffCommutatorCLM chi A).continuous.tendsto u |>.comp hv.fst_nhds
    simpa only [Function.comp_def, localizedVariableGraph_apply] using
      hvalue.prodMk_nhds (houtput.add hcomm)
  have hclosed : (schwartzL2Product chi u,
      schwartzL2Product chi g + variableCutoffCommutatorCLM chi A u) ∈ closure S :=
    isClosed_closure.mem_of_tendsto hl (Eventually.of_forall (fun n => hH1 (v n)))
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hclosed
  change ∀ n, ∃ f : 𝓢(Spatial, ComplexForm),
    HasCompactSupport (f : Spatial → ComplexForm) ∧ tsupport f ⊆ tsupport chi ∧
    (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f),
      variableH1Operator A B (EuclideanSchwartzCore.lift f)) = p n at hp
  choose f hc hs hf using hp
  refine ⟨f, hc, hs, ?_⟩
  change Tendsto (fun n => (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)),
    variableH1Operator A B (EuclideanSchwartzCore.lift (f n)))) atTop
      (𝓝 (schwartzL2Product chi u,
        schwartzL2Product chi g + variableCutoffCommutatorCLM chi A u))
  simpa only [hf] using ht

end KnotHolonomy.Dots.Development.FixedConeBridge
