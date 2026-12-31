import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open KnotHolonomy.Family.KnotComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeSmoothConnectionsGiveTheTrueFlatTriangle

private theorem trace_difference (a b : Fin 3 → Matrix2) :
    traceRows (fun i => a i - b i) = traceRows a - traceRows b := by
  apply WithLp.ofLp_injective 2
  funext j
  change (Real.sqrt 2)⁻¹ • (a j.1 - b j.1) j.2.1 j.2.2 =
    (Real.sqrt 2)⁻¹ • a j.1 j.2.1 j.2.2 - (Real.sqrt 2)⁻¹ • b j.1 j.2.1 j.2.2
  rw [Matrix.sub_apply, smul_sub]

private theorem trace_zero_rows : traceRows 0 = 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  change (Real.sqrt 2)⁻¹ • (0 : ℂ) = 0
  exact smul_zero _

theorem the_two_actual_relative_charges_differ_by_the_flat_cubic_and_the_mixed_exact_term :
  ∀ (K : Representative) (ν : ℕ) (A B C : SmoothConnection K) (p : Complement K),
    spatialRows ν C p = 0 →
    let frame := patchedConeFrame K (ν : ℝ) 1 p
    let α := fun i => A.val p (frame i) - B.val p (frame i)
    let β := fun i => C.val p (frame i) - B.val p (frame i)
    let F := fun i => complementCurvature K A.val p
      (frame (coneHodgeFirst i)) (frame (coneHodgeSecond i))
    let q := fun (a : Fin 3 → Matrix2) (i : Fin 3) =>
      a (coneHodgeFirst i) * a (coneHodgeSecond i) -
      a (coneHodgeSecond i) * a (coneHodgeFirst i)
    let T := fun (a b : Fin 3 → Matrix2) =>
      ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (a i * b i)).re
    let L := fun X Y : SmoothConnection K =>
      inner ℝ (formRows ν X p - formRows ν Y p)
        (spatialRows ν X p - (1/3 : ℝ) • quadraticRows ν X Y p)
    L A B - L A C = L C B + (T β (F - q α) + T α (q β)) ∧
    L C B = -(1/3 : ℝ) * T β (q β) := by
  intro K ν A B C p hC frame α β F q T L
  have hα (i : Fin 3) : α i ∈ su2 :=
    su2.sub_mem (A.property.1 p (frame i)) (B.property.1 p (frame i))
  have hβ (i : Fin 3) : β i ∈ su2 :=
    su2.sub_mem (C.property.1 p (frame i)) (B.property.1 p (frame i))
  obtain ⟨_, hpair, htri⟩ :=
    the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
      α β F hα hβ
  let R := fun (a b : Fin 3 → Matrix2) =>
    inner ℝ (traceRows a) (traceRows b - (1/3 : ℝ) • traceRows (q a))
  have hAB : R α F = L A B := by
    unfold R
    rw [show traceRows α = formRows ν A p - formRows ν B p from
      trace_difference (fun i => A.val p (frame i)) (fun i => B.val p (frame i))]
    rfl
  have hAC : R (α - β) F = L A C := by
    have hd : α - β = fun i => A.val p (frame i) - C.val p (frame i) := by
      funext i
      exact sub_sub_sub_cancel_right _ _ _
    unfold R
    rw [hd, trace_difference]
    rfl
  have hCB : R β 0 = L C B := by
    unfold R L
    rw [trace_zero_rows, hC, show traceRows β = formRows ν C p - formRows ν B p from
      trace_difference (fun i => C.val p (frame i)) (fun i => B.val p (frame i))]
    rfl
  change R α F - R (α - β) F = R β 0 + (T β (F - q α) + T α (q β)) at htri
  rw [hAB, hAC, hCB] at htri
  refine ⟨htri, ?_⟩
  rw [← hCB]
  unfold R
  rw [trace_zero_rows, inner_sub_right, inner_zero_right, real_inner_smul_right,
    show inner ℝ (traceRows β) (traceRows (q β)) = T β (q β) from hpair (q β)]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalThreeSmoothConnectionsGiveTheTrueFlatTriangle
