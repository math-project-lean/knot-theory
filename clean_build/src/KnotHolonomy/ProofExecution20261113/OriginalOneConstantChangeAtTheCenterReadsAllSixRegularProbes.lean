import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneConstantChangeAtTheCenterReadsAllSixRegularProbes

open private inverse_identities from
  KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
open private axis modelTwoFormBasis modelTwoFormBasis_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/- The column convention is the same in both directions. -/
private theorem cancel_columns
    (B C : Matrix (Fin 4) (Fin 4) ℝ) (h : B * C = 1) (z : Model 4) :
    B.toEuclideanLin (C.toEuclideanLin z) = z := by
  apply PiLp.ext
  intro i
  change (B *ᵥ (C *ᵥ z.ofLp)) i = z.ofLp i
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private theorem read_column
    (B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (B.toEuclideanLin (EuclideanSpace.basisFun (Fin 4) ℝ j)).ofLp i = B i j := by
  rw [EuclideanSpace.basisFun_apply]
  change (B *ᵥ Pi.single j 1) i = B i j
  exact congrFun (Matrix.mulVec_single_one B j) i

private theorem change_and_inverse
    (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i
    Dᵀ * A * D = 1 →
    ∃ L : Model 4 ≃L[ℝ] Model 4, (∀ i, L (b i) = F i) ∧
      ∀ i j, (L.symm (b j)).ofLp i = D⁻¹ i j := by
  intro b D h
  have hleft := (inverse_identities D A h).1
  have hright : D * D⁻¹ = 1 := mul_eq_one_comm.mp hleft
  let e : Model 4 ≃ₗ[ℝ] Model 4 :=
    { D.toEuclideanLin with
      invFun := (D⁻¹).toEuclideanLin
      left_inv := cancel_columns D⁻¹ D hleft
      right_inv := cancel_columns D D⁻¹ hright }
  refine ⟨e.toContinuousLinearEquiv, ?_, ?_⟩
  · intro j
    apply PiLp.ext
    intro i
    exact read_column D i j
  · intro i j
    exact read_column D⁻¹ i j

/- Assemble on the standard axes before pulling both slots back. -/
private theorem prescribe_axes (r : Fin 6 → ℝ) :
    ∃ U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ∀ l : Fin 6,
      U ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst l),
          EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond l)] = r l := by
  refine ⟨∑ k : Fin 6, r k • modelTwoFormBasis k, ?_⟩
  intro l
  have hb (i : Fin 4) : EuclideanSpace.basisFun (Fin 4) ℝ i = axis i := by
    simp only [axis, EuclideanSpace.basisFun_apply]
  simp only [hb, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    modelTwoFormBasis_read, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem prescribe_frame
    (F : Fin 4 → Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (hL : ∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = F i)
    (r : Fin 6 → ℝ) :
    ∃ T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ∀ l : Fin 6,
      T ![F (ASDGeometry.pairFirst l), F (ASDGeometry.pairSecond l)] = r l := by
  obtain ⟨U, hU⟩ := prescribe_axes r
  have hback (i : Fin 4) : L.symm (F i) = EuclideanSpace.basisFun (Fin 4) ℝ i := by
    rw [← hL, L.symm_apply_apply]
  refine ⟨U.compContinuousLinearMap L.symm.toContinuousLinearMap, ?_⟩
  intro l
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hU l]
  apply congrArg U
  funext i
  fin_cases i
  · exact hback (ASDGeometry.pairFirst l)
  · exact hback (ASDGeometry.pairSecond l)

theorem one_constant_change_at_the_center_reads_all_six_regular_probes :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let c : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (c i)];
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    ∃ L : Model 4 ≃L[ℝ] Model 4,
      (∀ i, L (b i) = F i) ∧
      (∀ i j, (L.symm (b j)).ofLp i = D⁻¹ i j) ∧
      (∀ r : Fin 6 → ℝ, ∃ T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ∀ l : Fin 6,
        T ![F (ASDGeometry.pairFirst l), F (ASDGeometry.pairSecond l)] = r l) ∧
      ∀ (y : Model 4) (R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ),
        (∑ i : Fin 4, y i * W R F i) =
          Matrix.det D * (∑ i : Fin 4, (∑ k : Fin 4, D⁻¹ k i * y k) * W R b i) := by
  intro b a d c W F A D h
  obtain ⟨L, hL, hi⟩ := change_and_inverse F A h
  refine ⟨L, hL, hi, prescribe_frame F L hL, ?_⟩
  intro y R
  obtain ⟨_, _, _, _, _, hrow⟩ :=
    OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings.a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings
      F A h y
  exact hrow R

private theorem checkedExpected :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let c : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (c i)];
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    ∃ L : Model 4 ≃L[ℝ] Model 4,
      (∀ i, L (b i) = F i) ∧
      (∀ i j, (L.symm (b j)).ofLp i = D⁻¹ i j) ∧
      (∀ r : Fin 6 → ℝ, ∃ T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ∀ l : Fin 6,
        T ![F (ASDGeometry.pairFirst l), F (ASDGeometry.pairSecond l)] = r l) ∧
      ∀ (y : Model 4) (R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ),
        (∑ i : Fin 4, y i * W R F i) =
          Matrix.det D * (∑ i : Fin 4, (∑ k : Fin 4, D⁻¹ k i * y k) * W R b i) := one_constant_change_at_the_center_reads_all_six_regular_probes

end KnotHolonomy.ProofExecution20261113.OriginalOneConstantChangeAtTheCenterReadsAllSixRegularProbes
