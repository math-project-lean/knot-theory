import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The inner product of the actual E21 Borel tensor coefficients is the
original metric-frame tensor inner product. Polarization uses the
already verified scalar old/new norm equality and the exact E21 addition
law. No identity between old and new vector coefficients is asserted.

The rank-zero, rank-one and ordered rank-two callers are precisely the
physical pairings needed by the original core adjoint equation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

private theorem actualNativeCoefficient_metric_norm_sq {p : ℕ}
    (A : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A q‖^2 =
      ∑ index : Fin p → Fin 4,
        ‖A q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j))‖^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [nativeTensorCoefficient_norm_eq_original]
  exact actualWeightedTensor_norm_sq ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis A q

/-- Polarization stays entirely in the E21 coefficient carrier; only
the previously proved scalar norm identity crosses the old/new boundary. -/
theorem actualNativeCoefficient_metric_inner {p : ℕ}
    (A B : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B q) =
      ∑ index : Fin p → Fin 4,
        inner ℝ (A q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j)))
          (B q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hadd : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (A+B) q =
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A q +
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B q :=
    congrFun (weightedTensor_add ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) A B) q
  have hsum := actualNativeCoefficient_metric_norm_sq S (A+B) q
  have hexpand :
      (∑ index : Fin p → Fin 4,
        ‖(A+B) q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j))‖^2) =
      (∑ index : Fin p → Fin 4,
        ‖A q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j))‖^2) +
      2*(∑ index : Fin p → Fin 4,
        inner ℝ (A q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j)))
          (B q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j)))) +
      (∑ index : Fin p → Fin 4,
        ‖B q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j))‖^2) := by
    simp only [Pi.add_apply,ContinuousMultilinearMap.add_apply,norm_add_sq_real,
      Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hadd,norm_add_sq_real,hexpand,
    actualNativeCoefficient_metric_norm_sq S A q,
    actualNativeCoefficient_metric_norm_sq S B q] at hsum
  linarith

theorem actualNativeScalarCoefficient_inner
    (A B : ASDAdjoint.CovariantTensor S.bundle 0)
    (q : ASDGeometry.Complement S.completion) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B q) =
      inner ℝ (A q ![]) (B q ![]) := by
  rw [actualNativeCoefficient_metric_inner]
  have hempty (index : Fin 0 → Fin 4) :
      (fun j : Fin 0 => CovariantSobolev.metricFrame S.metricData.metric q (index j)) = ![] := by
    funext j
    exact Fin.elim0 j
  simp only [hempty,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    pow_zero,one_nsmul]

theorem actualNativeOneTensorCoefficient_inner
    (A B : ASDAdjoint.CovariantTensor S.bundle 1)
    (q : ASDGeometry.Complement S.completion) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B q) =
      ∑ i : Fin 4,
        inner ℝ (A q ![CovariantSobolev.metricFrame S.metricData.metric q i])
          (B q ![CovariantSobolev.metricFrame S.metricData.metric q i]) := by
  rw [actualNativeCoefficient_metric_inner]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
  intro index
  have hv : (fun j : Fin 1 => CovariantSobolev.metricFrame S.metricData.metric q (index j)) =
      ![CovariantSobolev.metricFrame S.metricData.metric q (index 0)] := by
    funext j
    fin_cases j
    rfl
  rw [hv]
  rfl

theorem actualNativeTwoTensorCoefficient_inner
    (A B : ASDAdjoint.CovariantTensor S.bundle 2)
    (q : ASDGeometry.Complement S.completion) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B q) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        inner ℝ (A q ![CovariantSobolev.metricFrame S.metricData.metric q i,
          CovariantSobolev.metricFrame S.metricData.metric q j])
          (B q ![CovariantSobolev.metricFrame S.metricData.metric q i,
            CovariantSobolev.metricFrame S.metricData.metric q j]) := by
  rw [actualNativeCoefficient_metric_inner]
  have he := Fintype.sum_equiv (finTwoArrowEquiv (Fin 4))
    (fun index : Fin 2 → Fin 4 =>
      inner ℝ (A q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j)))
        (B q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j))))
    (fun index : Fin 4 × Fin 4 =>
      inner ℝ (A q ![CovariantSobolev.metricFrame S.metricData.metric q index.1,
        CovariantSobolev.metricFrame S.metricData.metric q index.2])
        (B q ![CovariantSobolev.metricFrame S.metricData.metric q index.1,
          CovariantSobolev.metricFrame S.metricData.metric q index.2])) (by
      intro index
      have hv : (fun j : Fin 2 => CovariantSobolev.metricFrame S.metricData.metric q (index j)) =
          ![CovariantSobolev.metricFrame S.metricData.metric q (index 0),
            CovariantSobolev.metricFrame S.metricData.metric q (index 1)] := by
        funext j
        fin_cases j <;> rfl
      rw [hv]
      rfl)
  simpa only [Fintype.sum_prod_type] using he

#print axioms actualNativeCoefficient_metric_inner
#print axioms actualNativeScalarCoefficient_inner
#print axioms actualNativeOneTensorCoefficient_inner
#print axioms actualNativeTwoTensorCoefficient_inner
end KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner
end
