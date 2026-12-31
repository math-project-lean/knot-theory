import KnotHolonomy.Dots.Development.FixedConeBridge.VariableCompactGraphApproximation

/-!
# Entire variable graph approximation when a genuine plateau fixes the input

Continuity of the actual distributional operator identifies the limit of the
constructed compact smooth graph. If the cutoff fixes its input, its full
localized output must equal the original weak output. No separate support
condition on that output and no discarded cutoff commutator are needed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

@[fun_prop]
theorem matrixDistributionAction_continuous
    (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) :
    Continuous (matrixDistributionAction a) := by
  unfold matrixDistributionAction
  fun_prop

@[fun_prop]
theorem variableDistributionOperator_continuous
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) :
    Continuous (variableDistributionOperator a b) := by
  have hd (j : Fin 3) : Continuous
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} :
        𝓢'(Spatial, ComplexForm) → 𝓢'(Spatial, ComplexForm)) :=
    LineDeriv.continuous_lineDerivOp _
  have hbase : Continuous (spatialDistributionDirac :
      𝓢'(Spatial, ComplexForm) → 𝓢'(Spatial, ComplexForm)) := by
    exact continuous_finsetSum _ (fun j _ =>
      (distributionPost (spatialCoefficient j)).continuous.comp (hd j))
  have hvar : Continuous (fun u : 𝓢'(Spatial, ComplexForm) =>
      ∑ j : Fin 3, matrixDistributionAction (a j)
        (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} u)) :=
    continuous_finsetSum _ (fun j _ =>
      (matrixDistributionAction_continuous (a j)).comp (hd j))
  exact (hbase.add hvar).add (matrixDistributionAction_continuous b)

/-- Every actual L2 graph limit of the displayed Schwartz operator satisfies
the same original distributional equation. -/
theorem variableSchwartz_graph_limit_weak
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (f : ℕ → 𝓢(Spatial, ComplexForm)) (u g : SpatialL2)
    (ht : Tendsto (fun n =>
      (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)),
        variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
          b.toBoundedContinuousFunction (EuclideanSchwartzCore.lift (f n)))) atTop (𝓝 (u,g))) :
    variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm)) =
      (g : 𝓢'(Spatial, ComplexForm)) := by
  let L := Lp.toTemperedDistributionCLM ComplexForm (volume : Measure Spatial) 2
  have hv := (L.continuous.tendsto u).comp ht.fst_nhds
  have hg := (L.continuous.tendsto g).comp ht.snd_nhds
  have hl := ((variableDistributionOperator_continuous a b).tendsto
    (u : 𝓢'(Spatial, ComplexForm))).comp hv
  have hr : Tendsto (fun n => variableDistributionOperator a b
      (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)) :
        𝓢'(Spatial, ComplexForm))) atTop (𝓝 (g : 𝓢'(Spatial, ComplexForm))) := by
    simpa only [L,Function.comp_def,Lp.toTemperedDistributionCLM_apply,
      variableH1Operator_distribution] using hg
  exact tendsto_nhds_unique hl hr

/-- A genuine compact plateau fixing the weak input gives an approximation
of both entire original graph coordinates, without a separate output-support
or vanishing-commutator assumption. -/
theorem exists_variable_compact_weak_graph_sequence_of_fixed_value
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u g : SpatialL2)
    (hg : variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm)) =
      (g : 𝓢'(Spatial, ComplexForm))) (hfix : schwartzL2Product chi u = u) :
    ∃ f : ℕ → 𝓢(Spatial, ComplexForm),
      (∀ n, HasCompactSupport (f n : Spatial → ComplexForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n =>
        (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f n)),
          variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
            b.toBoundedContinuousFunction (EuclideanSchwartzCore.lift (f n)))) atTop (𝓝 (u,g)) := by
  obtain ⟨f,hc,hs,ht⟩ := exists_variable_compact_weak_graph_sequence chi hchi
    a b k hk hm e he helim u g hg
  have hlimit := variableSchwartz_graph_limit_weak a b f _ _ ht
  rw [hfix,hg] at hlimit
  have hout : schwartzL2Product chi g + variableCutoffCommutatorCLM chi
      (fun j => (a j).toBoundedContinuousFunction) u = g := by
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ComplexForm) (μ := (volume : Measure Spatial)) (p := 2))
    exact hlimit.symm
  refine ⟨f,hc,hs,?_⟩
  simpa only [hfix,hout] using ht

end KnotHolonomy.Dots.Development.FixedConeBridge
