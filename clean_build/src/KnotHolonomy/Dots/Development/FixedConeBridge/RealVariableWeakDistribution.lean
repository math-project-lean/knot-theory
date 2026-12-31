import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableCompactGraphApproximation
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialWeakPairing
import KnotHolonomy.Dots.Development.SphereIntegration.SpatialRealWeakPairing
import KnotHolonomy.Dots.Development.SphereIntegration.SpatialRealSchwartzTests

/-!
# Actual real variable weak pairings as complex distribution equations

The displayed real formal transpose is tested against the original real L2
fields. Exact physical complexification and actual matrix distribution product
rules then identify the entire variable distributional operator. There is no
native geometry, graph-density assumption, or hidden output estimate here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian SphereIntegration

/-- The original real matrix product is genuinely in L2 by the proved
bounded-coefficient Holder multiplier estimate. -/
theorem realMatrixLpProduct_memLp
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U : RealSpatialL2) :
    MemLp (fun x => a x (U x)) 2 (volume : Measure Spatial) := by
  simpa only [ContinuousLinearMap.id_apply] using!
    (ContinuousLinearMap.id ℝ (RealForm →L[ℝ] RealForm)).memLp_of_bilin
      (p := ⊤) (q := 2) 2 (a.memLp ⊤ volume) (Lp.memLp U)

/-- Genuine L2 class of the literal real coefficient product. -/
def realMatrixLpProduct (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (U : RealSpatialL2) : RealSpatialL2 :=
  (realMatrixLpProduct_memLp a U).toLp (fun x => a x (U x))

theorem realMatrixLpProduct_ae
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U : RealSpatialL2) :
    realMatrixLpProduct a U =ᵐ[volume] fun x => a x (U x) :=
  (realMatrixLpProduct_memLp a U).coeFn_toLp

/-- The actual physical embedding intertwines the two genuine L2 matrix products. -/
theorem matrixL2Multiplier_complexifyRealL2
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U : RealSpatialL2) :
    matrixL2Multiplier (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction
      (complexifyRealL2 U) = complexifyRealL2 (realMatrixLpProduct a U) := by
  apply Lp.ext
  filter_upwards [matrixL2Multiplier_ae
    (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction (complexifyRealL2 U),
    complexifyRealL2_ae U,complexifyRealL2_ae (realMatrixLpProduct a U),
    realMatrixLpProduct_ae a U] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  exact physicalCoefficientComplexification_embedding (a x) (U x)

/-- Complexification differentiates exactly through the genuine coefficient map. -/
theorem complexifiedSchwartzCoefficient_derivative
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (v : Spatial) :
    complexifiedSchwartzCoefficient (∂_{v} a) =
      ∂_{v} (complexifiedSchwartzCoefficient a) := by
  apply SchwartzMap.ext
  intro x
  simp only [complexifiedSchwartzCoefficient_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : fderiv ℝ (complexifiedSchwartzCoefficient a) x =
      physicalCoefficientComplexificationMap.comp (fderiv ℝ a x) :=
    (physicalCoefficientComplexificationMap.hasFDerivAt.comp x (a.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

/-- Real recovery returns the original actual L2 class. -/
theorem spatialRealRecoveryL2_complexifyRealL2 (U : RealSpatialL2) :
    spatialRealRecoveryL2 (complexifyRealL2 U) = U := by
  apply Lp.ext
  filter_upwards [spatialRealRecoveryL2_ae (complexifyRealL2 U),complexifyRealL2_ae U]
    with x h1 h2
  rw [h1,h2,realRecovery_realEmbedding]

/-- Exact distribution evaluation through the genuine real L2 embedding. -/
theorem complexifyRealL2_distribution_apply (psi : 𝓢(Spatial, ℝ))
    (U : RealSpatialL2) :
    (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) (realSchwartz psi) =
      realEmbedding (∫ x : Spatial, psi x • U x) := by
  change (realEmbedding.toContinuousLinearMap.compLp U :
    𝓢'(Spatial, ComplexForm)) (realSchwartz psi) = _
  exact spatialRealEmbedding_distribution_apply psi U

private theorem scalar_matrix_integrable (psi : 𝓢(Spatial, ℝ))
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U : RealSpatialL2) :
    Integrable (fun x => psi x • a x (U x)) :=
  memLp_one_iff_integrable.mp ((psi.memLp 2 volume).smul (realMatrixLpProduct_memLp a U))

/-- Exact evaluation of the genuine complex matrix distribution on a real test. -/
theorem real_matrix_distribution_eval
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U : RealSpatialL2)
    (psi : 𝓢(Spatial, ℝ)) :
    matrixDistributionAction (complexifiedSchwartzCoefficient a)
      (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) (realSchwartz psi) =
      realEmbedding (∫ x : Spatial, psi x • a x (U x)) := by
  rw [← matrixL2Multiplier_distribution,matrixL2Multiplier_complexifyRealL2]
  change (realEmbedding.toContinuousLinearMap.compLp (realMatrixLpProduct a U) :
      𝓢'(Spatial, ComplexForm)) (realSchwartz psi) = _
  rw [spatialRealEmbedding_distribution_apply]
  apply congrArg realEmbedding
  apply integral_congr_ae
  filter_upwards [realMatrixLpProduct_ae a U] with x hx
  rw [hx]

/-- The coefficient derivative in the nondivergence expression is retained
exactly in the tested distributional derivative. -/
theorem real_matrix_derivative_distribution_eval
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U : RealSpatialL2)
    (psi : 𝓢(Spatial, ℝ)) (v : Spatial) :
    matrixDistributionAction (complexifiedSchwartzCoefficient a)
      (∂_{v} (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm))) (realSchwartz psi) =
      realEmbedding (-(∫ x : Spatial, (∂_{v} psi : 𝓢(Spatial, ℝ)) x • a x (U x)) -
        (∫ x : Spatial, psi x • (∂_{v} a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) x (U x))) := by
  rw [matrix_nondivergence_product,sub_apply,
    TemperedDistribution.lineDerivOp_apply_apply,map_neg,spatialRealSchwartz_derivative,
    ← complexifiedSchwartzCoefficient_derivative,
    real_matrix_distribution_eval,real_matrix_distribution_eval,map_sub,map_neg]

/-- The literal real formal transpose of the actual variable operator. -/
def realVariableFormalTranspose
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (phi : 𝓢(Spatial, RealForm))
    (x : Spatial) : RealForm :=
  -(∑ j : Fin 3, (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)).adjoint
      (fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j))) -
    (∑ j : Fin 3, ((a j x).adjoint
      (fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j)) +
        ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (a j) :
          𝓢(Spatial, RealForm →L[ℝ] RealForm)) x).adjoint (phi x))) +
    (b x).adjoint (phi x)

/-- The actual real weak identity, against every real Schwartz test. -/
def RealVariableWeakPairing
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U G : RealSpatialL2) : Prop :=
  ∀ phi : 𝓢(Spatial, RealForm),
    (∫ x : Spatial, ⟪realVariableFormalTranspose a b phi x,U x⟫_ℝ) =
      ∫ x : Spatial, ⟪phi x,G x⟫_ℝ

/-- Every actual real weak pairing determines its full vector-valued scalar
moment, including all variable principal coefficient derivatives. -/
theorem real_variable_weak_pairing_vector
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U G : RealSpatialL2)
    (hw : RealVariableWeakPairing a b U G) (psi : 𝓢(Spatial, ℝ)) :
    (∫ x : Spatial, psi x • G x) =
      -(∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (∫ x : Spatial, (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} psi :
          𝓢(Spatial, ℝ)) x • U x)) -
      (∑ j : Fin 3, ((∫ x : Spatial,
          (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} psi : 𝓢(Spatial, ℝ)) x • a j x (U x)) +
        (∫ x : Spatial, psi x •
          (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (a j) :
            𝓢(Spatial, RealForm →L[ℝ] RealForm)) x (U x)))) +
      (∫ x : Spatial, psi x • b x (U x)) := by
  let e : Fin 3 → Spatial := EuclideanSpace.basisFun (Fin 3) ℝ
  let d : Fin 3 → 𝓢(Spatial, ℝ) := fun j => ∂_{e j} psi
  let da : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm) := fun j => ∂_{e j} (a j)
  let C : Fin 3 → RealForm →L[ℝ] RealForm := fun j => clifford (e j)
  let F : Fin 3 → Spatial → RealForm := fun j x => d j x • U x
  let V : Fin 3 → Spatial → RealForm := fun j x => d j x • a j x (U x)
  let W : Fin 3 → Spatial → RealForm := fun j x => psi x • da j x (U x)
  let Z : Spatial → RealForm := fun x => psi x • b x (U x)
  let Q0 : Spatial → RealForm := fun x => ∑ j : Fin 3, C j (F j x)
  let Q1 : Spatial → RealForm := fun x => ∑ j : Fin 3, (V j x + W j x)
  let Q : Spatial → RealForm := fun x => -(Q0 x) - Q1 x + Z x
  let M0 : RealForm := ∑ j : Fin 3, C j (∫ x : Spatial, F j x)
  let M1 : RealForm := ∑ j : Fin 3,
    ((∫ x : Spatial, V j x) + (∫ x : Spatial, W j x))
  let M : RealForm := -M0 - M1 + ∫ x : Spatial, Z x
  change (∫ x : Spatial, psi x • G x) = M
  have hF (j : Fin 3) : Integrable (F j) := spatialRealSchwartz_integrable (d j) U
  have hV (j : Fin 3) : Integrable (V j) := scalar_matrix_integrable (d j) (a j) U
  have hW (j : Fin 3) : Integrable (W j) := scalar_matrix_integrable psi (da j) U
  have hZ : Integrable Z := scalar_matrix_integrable psi b U
  have hQ0 : Integrable Q0 := integrable_finsetSum _
    (fun j _ => (C j).integrable_comp (hF j))
  have hQ1 : Integrable Q1 := integrable_finsetSum _ (fun j _ => (hV j).add (hW j))
  have hQ : Integrable Q := (hQ0.neg.sub hQ1).add hZ
  have hM0 : (∫ x : Spatial, Q0 x) = M0 := by
    rw [integral_finsetSum Finset.univ (fun j _ => (C j).integrable_comp (hF j))]
    exact Finset.sum_congr rfl (fun j _ => (C j).integral_comp_comm (hF j))
  have hM1 : (∫ x : Spatial, Q1 x) = M1 := by
    rw [integral_finsetSum (f := fun j (x : Spatial) => V j x + W j x)
      Finset.univ (fun j _ => (hV j).add (hW j))]
    exact Finset.sum_congr rfl (fun j _ => integral_add (hV j) (hW j))
  have hM : (∫ x : Spatial, Q x) = M := by
    change (∫ x : Spatial, -Q0 x - Q1 x + Z x) = _
    rw [integral_add (f := fun x : Spatial => -Q0 x - Q1 x) (g := Z)
      (hQ0.neg.sub hQ1) hZ,
      integral_sub (f := fun x : Spatial => -Q0 x) (g := Q1) hQ0.neg hQ1,
      integral_neg,hM0,hM1]
  apply ext_inner_left ℝ
  intro w
  let phi : 𝓢(Spatial, RealForm) :=
    SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) psi
  have hp (x : Spatial) : phi x = psi x • w := rfl
  have hd (x : Spatial) (j : Fin 3) : fderiv ℝ phi x (e j) = d j x • w := by
    change fderiv ℝ (fun y => psi y • w) x (e j) = _
    rw [fderiv_smul_const psi.differentiableAt]
    rfl
  have hflip (x : Spatial) :
      ⟪realVariableFormalTranspose a b phi x,U x⟫_ℝ = ⟪w,Q x⟫_ℝ := by
    change ⟪-(∑ j : Fin 3, (C j).adjoint (fderiv ℝ phi x (e j))) -
      (∑ j : Fin 3, ((a j x).adjoint (fderiv ℝ phi x (e j)) +
        (da j x).adjoint (phi x))) + (b x).adjoint (phi x),U x⟫_ℝ = _
    simp only [hd,hp,Q,Q0,Q1,Z,F,V,W,inner_add_left,inner_sub_left,inner_neg_left,
      sum_inner,ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,
      inner_add_right,inner_sub_right,inner_neg_right,inner_sum,map_smul,
      real_inner_smul_right]
  have hiG := spatialRealSchwartz_integrable psi G
  calc
    ⟪w,∫ x : Spatial, psi x • G x⟫_ℝ =
        ∫ x : Spatial, ⟪phi x,G x⟫_ℝ := by
      calc
        _ = ∫ x : Spatial, ⟪w,psi x • G x⟫_ℝ :=
          ((innerSL ℝ w).integral_comp_comm hiG).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [hp,real_inner_smul_left,real_inner_smul_right]
    _ = ∫ x : Spatial, ⟪realVariableFormalTranspose a b phi x,U x⟫_ℝ := (hw phi).symm
    _ = ∫ x : Spatial, ⟪w,Q x⟫_ℝ := integral_congr_ae (Filter.Eventually.of_forall hflip)
    _ = ⟪w,∫ x : Spatial, Q x⟫_ℝ := (innerSL ℝ w).integral_comp_comm hQ
    _ = ⟪w,M⟫_ℝ := congrArg (fun z : RealForm => ⟪w,z⟫_ℝ) hM

/-- The actual real weak equation is precisely the unchanged complex
tempered-distribution equation of its genuinely complexified coefficients. -/
theorem real_variable_weak_pairing_distribution
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U G : RealSpatialL2)
    (hw : RealVariableWeakPairing a b U G) :
    variableDistributionOperator (fun j => complexifiedSchwartzCoefficient (a j))
      (complexifiedSchwartzCoefficient b) (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) =
      (complexifyRealL2 G : 𝓢'(Spatial, ComplexForm)) := by
  apply spatialDistribution_ext_real
  intro psi
  have hv := congrArg realEmbedding (real_variable_weak_pairing_vector a b U G hw psi)
  have hbase : spatialDistributionDirac (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm))
      (realSchwartz psi) =
      realEmbedding (-(∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (∫ x : Spatial, (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} psi :
          𝓢(Spatial, ℝ)) x • U x))) := by
    simp only [spatialDistributionDirac,sum_apply,distributionPost_apply,
      TemperedDistribution.lineDerivOp_apply_apply,map_neg,spatialRealSchwartz_derivative,
      complexifyRealL2_distribution_apply,spatialCoefficient,
      complexClifford_realEmbedding,map_sum,Finset.sum_neg_distrib]
  change spatialDistributionDirac (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm))
      (realSchwartz psi) +
    (∑ j : Fin 3, matrixDistributionAction (complexifiedSchwartzCoefficient (a j))
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j}
        (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm))) (realSchwartz psi)) +
    matrixDistributionAction (complexifiedSchwartzCoefficient b)
      (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) (realSchwartz psi) = _
  rw [hbase,real_matrix_distribution_eval]
  simp only [real_matrix_derivative_distribution_eval,complexifyRealL2_distribution_apply]
  simp only [map_add,map_sub,map_neg,map_sum] at hv ⊢
  rw [hv]
  simp only [Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

end KnotHolonomy.Dots.Development.FixedConeBridge
