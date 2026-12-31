import KnotHolonomy.Dots.Development.FixedConeBridge.PhysicalCoefficientComplexification
import KnotHolonomy.Dots.Development.FixedConeBridge.VariableCompactGraphApproximation
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialRealCompactGraphApproximation

/-!
# Actual real variable-coefficient compact graph approximants

The proved complex variable graph approximation is recovered in the original
real physical coefficients.  The entire variable principal and zero-order
output is retained, and every approximant remains genuinely compact smooth
with support in the same displayed cutoff.  Native coordinate transport is
the separate consumer of this actual Euclidean statement.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- Actual Schwartz complexification of the supplied real matrix coefficient. -/
def complexifiedSchwartzCoefficient
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) :
    𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm) :=
  SchwartzMap.postcompCLM physicalCoefficientComplexificationMap a

@[simp]
theorem complexifiedSchwartzCoefficient_apply
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (x : Spatial) :
    complexifiedSchwartzCoefficient a x = physicalCoefficientComplexification (a x) := rfl

/-- Literal multiplication of the actual real matrix and Schwartz field. -/
def realMatrixSchwartzProduct (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (f : 𝓢(Spatial, RealForm)) : 𝓢(Spatial, RealForm) :=
  SchwartzMap.pairing (ContinuousLinearMap.id ℝ (RealForm →L[ℝ] RealForm)) a f

@[simp]
theorem realMatrixSchwartzProduct_apply (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (f : 𝓢(Spatial, RealForm)) (x : Spatial) :
    realMatrixSchwartzProduct a f x = a x (f x) := rfl

/-- The genuine real variable expression, with the full first and zeroth order terms. -/
def realVariableSchwartzOutput
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (f : 𝓢(Spatial, RealForm)) : Lp RealForm 2 (volume : Measure Spatial) :=
  spatialRealSchwartzOutput f + ∑ j : Fin 3,
    (realMatrixSchwartzProduct (a j) (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f)).toLp 2 volume +
    (realMatrixSchwartzProduct b f).toLp 2 volume

/-- Pointwise representative of the full original real variable expression. -/
theorem realVariableSchwartzOutput_ae
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial, RealForm)) :
    realVariableSchwartzOutput a b f =ᵐ[volume] fun x =>
      spatialRealPrincipal f x + ∑ j : Fin 3,
        a j x (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j)) + b x (f x) := by
  let q := fun j : Fin 3 =>
    (realMatrixSchwartzProduct (a j) (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f)).toLp 2 volume
  let r := (realMatrixSchwartzProduct b f).toLp 2 volume
  have hj (j : Fin 3) : q j =ᵐ[volume] fun x =>
      a j x (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    filter_upwards [(realMatrixSchwartzProduct (a j)
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f)).coeFn_toLp 2 volume] with x hx
    exact hx.trans (by rw [realMatrixSchwartzProduct_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv])
  filter_upwards [Lp.coeFn_add (spatialRealSchwartzOutput f + ∑ j : Fin 3, q j) r,
    Lp.coeFn_add (spatialRealSchwartzOutput f) (∑ j : Fin 3, q j),
    spatialRealSchwartzOutput_ae f,Lp.coeFn_finsetSum Finset.univ q,ae_all_iff.mpr hj,
    (realMatrixSchwartzProduct b f).coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6
  change (spatialRealSchwartzOutput f + ∑ j : Fin 3, q j + r) x = _
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,h4,h6,realMatrixSchwartzProduct_apply]
  simp only [Finset.sum_apply]
  apply congrArg (fun z : RealForm => spatialRealPrincipal f x + z + b x (f x))
  exact Finset.sum_congr rfl (fun j _ => h5 j)

/-- Recovery commutes with the actual directional derivative of every Schwartz field. -/
theorem spatialRealRecoverySchwartz_derivative (f : 𝓢(Spatial, ComplexForm)) (v : Spatial) :
    spatialRealRecoverySchwartz (∂_{v} f) = ∂_{v} (spatialRealRecoverySchwartz f) := by
  apply SchwartzMap.ext
  intro x
  simp only [spatialRealRecoverySchwartz_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : fderiv ℝ (spatialRealRecoverySchwartz f) x = realRecovery.comp (fderiv ℝ f x) :=
    (realRecovery.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

/-- The actual real matrix product is exactly the recovered complex matrix multiplier. -/
theorem realMatrixSchwartzProduct_recovery (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (f : 𝓢(Spatial, ComplexForm)) :
    (realMatrixSchwartzProduct a (spatialRealRecoverySchwartz f)).toLp 2 volume =
      spatialRealRecoveryL2 (matrixL2Multiplier
        (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction (f.toLp 2 volume)) := by
  apply Lp.ext
  filter_upwards [(realMatrixSchwartzProduct a (spatialRealRecoverySchwartz f)).coeFn_toLp 2 volume,
    spatialRealRecoveryL2_ae (matrixL2Multiplier
      (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction (f.toLp 2 volume)),
    matrixL2Multiplier_ae (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction
      (f.toLp 2 volume),f.coeFn_toLp 2 volume] with x hl hr hm hf
  rw [hl,hr,hm,hf,realMatrixSchwartzProduct_apply,spatialRealRecoverySchwartz_apply]
  exact (physicalCoefficientComplexification_recovery (a x) (f x)).symm

/-- Exact recovery of the entire variable graph output, with both derivative
and value coefficients still present. -/
theorem realVariableSchwartzOutput_recovery
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial, ComplexForm)) :
    realVariableSchwartzOutput a b (spatialRealRecoverySchwartz f) =
      spatialRealRecoveryL2 (variableH1Operator
        (fun j => (complexifiedSchwartzCoefficient (a j)).toBoundedContinuousFunction)
        (complexifiedSchwartzCoefficient b).toBoundedContinuousFunction
        (EuclideanSchwartzCore.lift f)) := by
  simp only [realVariableSchwartzOutput,variableH1Operator_apply,principalPerturbation_apply,
    EuclideanSchwartzCore.derivative_lift,EuclideanSchwartzCore.value_lift,
    map_add,map_sum,spatialRealRecoverySchwartz_output,
    ← spatialRealRecoverySchwartz_derivative,realMatrixSchwartzProduct_recovery]

/-- Genuine real compact smooth graph approximants for the actual weak
variable pair, retaining its full localized output and commutator. -/
theorem exists_real_variable_compact_weak_graph_sequence
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u g : SpatialL2)
    (hg : variableDistributionOperator (fun j => complexifiedSchwartzCoefficient (a j))
      (complexifiedSchwartzCoefficient b) (u : 𝓢'(Spatial, ComplexForm)) =
        (g : 𝓢'(Spatial, ComplexForm))) :
    ∃ f : ℕ → 𝓢(Spatial, RealForm),
      (∀ n, HasCompactSupport (f n : Spatial → RealForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n => ((f n).toLp 2 volume,realVariableSchwartzOutput a b (f n))) atTop
        (𝓝 (spatialRealRecoveryL2 (schwartzL2Product chi u),
          spatialRealRecoveryL2 (schwartzL2Product chi g +
            variableCutoffCommutatorCLM chi
              (fun j => (complexifiedSchwartzCoefficient (a j)).toBoundedContinuousFunction) u))) := by
  obtain ⟨f,hc,hs,ht⟩ := exists_variable_compact_weak_graph_sequence chi hchi
    (fun j => complexifiedSchwartzCoefficient (a j)) (complexifiedSchwartzCoefficient b)
    k hk hm e he helim u g hg
  refine ⟨fun n => spatialRealRecoverySchwartz (f n),
    fun n => spatialRealRecoverySchwartz_compact (f n) (hc n),
    fun n => (spatialRealRecoverySchwartz_tsupport (f n)).trans (hs n),?_⟩
  have hcont : Continuous (fun p : SpatialL2 × SpatialL2 =>
      (spatialRealRecoveryL2 p.1,spatialRealRecoveryL2 p.2)) := by fun_prop
  have h := (hcont.tendsto _).comp ht
  simpa only [Function.comp_def,spatialRealRecoverySchwartz_value,
    realVariableSchwartzOutput_recovery] using h

end KnotHolonomy.Dots.Development.FixedConeBridge
