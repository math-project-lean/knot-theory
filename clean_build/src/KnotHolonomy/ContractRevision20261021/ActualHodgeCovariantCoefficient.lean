import KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientDerivative

/-!
SOURCE ONLY. The actual fixed-chart Hodge matrix commutes with the literal
first covariant coefficient expression. The fiber correction is the same
linear map on every spatial pair, so it commutes with the scalar Hodge matrix.

This is the coordinate cancellation needed before wiring the actual tensor
covariant derivative. It does not replace that tensor by an abstract operator,
assume Hodge parallelness, assert any old/new vector Lp equivalence, or claim
all-jet/core/completion preservation. Actual smooth tensor coefficients supply
the differentiability hypotheses when the separate tensor adapter is built.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeCovariantCoefficient
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualHodgeCoefficientDerivative

section FiniteCancellation
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Finite connection cancellation. The same linear fiber correction acts
on all six pair coefficients, and no differentiation premise is hidden here. -/
theorem finitePairConnection_productRule
    (Q R : Matrix (Fin 6) (Fin 6) ℝ) (B : W →ₗ[ℝ] W)
    (u du : Fin 6 → W) (k : Fin 6) :
    (∑ l : Fin 6, (Q k l • du l +
        ((∑ s : Fin 6, R k s * Q s l) -
          ∑ s : Fin 6, Q k s * R s l) • u l)) +
      B (∑ l : Fin 6, Q k l • u l) -
        (∑ s : Fin 6, R k s • (∑ l : Fin 6, Q s l • u l)) =
      ∑ l : Fin 6, Q k l •
        (du l + B (u l) - ∑ s : Fin 6, R l s • u s) := by
  have hR : (∑ l : Fin 6, (∑ s : Fin 6, R k s * Q s l) • u l) =
      ∑ s : Fin 6, R k s • (∑ l : Fin 6, Q s l • u l) := by
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hQ : (∑ l : Fin 6, (∑ s : Fin 6, Q k s * R s l) • u l) =
      ∑ s : Fin 6, Q k s • (∑ l : Fin 6, R s l • u l) := by
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  simp only [sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    map_sum, map_smul, smul_add, smul_sub]
  rw [hR, hQ]
  abel
end FiniteCancellation

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Substitute the derived derivative of the SAME original Hodge matrix.
The plus fiber correction and the two negative Levi-Civita slot corrections
are kept with their original signs. This is a fixed-chart coefficient identity;
the actual-tensor adapter and all-order propagation are separate obligations. -/
theorem actualHodgeCoefficient_covariantDerivative
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) (direction : Fin 4)
    (f : Fin 6 → Model 4 → W) (hf : ∀ l, DifferentiableAt ℝ (f l) z)
    (B : W →ₗ[ℝ] W) (k : Fin 6) :
    fderiv ℝ (fun w => ∑ l : Fin 6,
        nativeChartHodgeCoefficient G g a w k l • f l w) z
          (EuclideanSpace.basisFun (Fin 4) ℝ direction) +
      B (∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l • f l z) -
      (∑ s : Fin 6, actualChartTwoFormConnectionCoefficient G g a z direction k s •
        (∑ l : Fin 6, nativeChartHodgeCoefficient G g a z s l • f l z)) =
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l •
        (fderiv ℝ (f l) z (EuclideanSpace.basisFun (Fin 4) ℝ direction) + B (f l z) -
          ∑ s : Fin 6, actualChartTwoFormConnectionCoefficient G g a z direction l s •
            f s z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let v : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ direction
  have hQ (l : Fin 6) :
      DifferentiableAt ℝ (fun w => nativeChartHodgeCoefficient G g a w k l) z :=
    ((nativeChartHodgeCoefficient_contDiffOn G g a k l).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hd :
      fderiv ℝ (fun w => ∑ l : Fin 6,
        nativeChartHodgeCoefficient G g a w k l • f l w) z v =
      ∑ l : Fin 6, (nativeChartHodgeCoefficient G g a z k l • fderiv ℝ (f l) z v +
        ((∑ s : Fin 6, actualChartTwoFormConnectionCoefficient G g a z direction k s *
            nativeChartHodgeCoefficient G g a z s l) -
          ∑ s : Fin 6, nativeChartHodgeCoefficient G g a z k s *
            actualChartTwoFormConnectionCoefficient G g a z direction s l) • f l z) := by
    rw [fderiv_fun_sum (u := Finset.univ)
      (A := fun l w => nativeChartHodgeCoefficient G g a w k l • f l w)
      (fun l _ => (hQ l).smul (hf l))]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [fderiv_fun_smul (hQ l) (hf l)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [actualChartHodgeCoefficient_directionalDerivative G g a z hz direction k l]
  change fderiv ℝ (fun w => ∑ l : Fin 6,
    nativeChartHodgeCoefficient G g a w k l • f l w) z v + _ - _ = _
  rw [hd]
  exact finitePairConnection_productRule
    (nativeChartHodgeCoefficient G g a z)
    (actualChartTwoFormConnectionCoefficient G g a z direction) B
    (fun l => f l z) (fun l => fderiv ℝ (f l) z v) k

#print axioms finitePairConnection_productRule
#print axioms actualHodgeCoefficient_covariantDerivative
end KnotHolonomy.ContractRevision20261021.ActualHodgeCovariantCoefficient
