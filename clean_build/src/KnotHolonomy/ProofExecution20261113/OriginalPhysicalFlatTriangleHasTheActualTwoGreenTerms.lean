import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import KnotHolonomy.ProofExecution20261113.OriginalThreeSmoothConnectionsGiveTheTrueFlatTriangle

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
open OriginalThreeSmoothConnectionsGiveTheTrueFlatTriangle

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalFlatTriangleHasTheActualTwoGreenTerms

open private trace_difference from
  KnotHolonomy.ProofExecution20261113.OriginalThreeSmoothConnectionsGiveTheTrueFlatTriangle

theorem the_mixed_terms_of_the_true_flat_triangle_are_the_two_actual_green_integrands :
  ∀ (K : Representative) (ν : ℕ) (A B C : SmoothConnection K) (p : Complement K),
    spatialRows ν B p = 0 → spatialRows ν C p = 0 →
    let L := fun X Y : SmoothConnection K =>
      inner ℝ (formRows ν X p - formRows ν Y p)
        (spatialRows ν X p - (1/3 : ℝ) • quadraticRows ν X Y p)
    let a := formRows ν A p - formRows ν B p
    let b := formRows ν C p - formRows ν B p
    let x := spatialRows ν A p - spatialRows ν B p - quadraticRows ν A B p
    let y := spatialRows ν C p - spatialRows ν B p - quadraticRows ν C B p
    L A B - L A C = L C B + (inner ℝ x b - inner ℝ a y) ∧
    L C B = -(1/3 : ℝ) * inner ℝ b (quadraticRows ν C B p) := by
  intro K ν A B C p hB hC L a b x y
  let frame := patchedConeFrame K (ν : ℝ) 1 p
  let α := fun i => A.val p (frame i) - B.val p (frame i)
  let β := fun i => C.val p (frame i) - B.val p (frame i)
  let F := fun i => complementCurvature K A.val p
    (frame (coneHodgeFirst i)) (frame (coneHodgeSecond i))
  let q := fun (u : Fin 3 → Matrix2) (i : Fin 3) =>
    u (coneHodgeFirst i) * u (coneHodgeSecond i) -
    u (coneHodgeSecond i) * u (coneHodgeFirst i)
  let T := fun (u v : Fin 3 → Matrix2) =>
    ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (u i * v i)).re
  have hα (i : Fin 3) : α i ∈ su2 :=
    su2.sub_mem (A.property.1 p (frame i)) (B.property.1 p (frame i))
  have hβ (i : Fin 3) : β i ∈ su2 :=
    su2.sub_mem (C.property.1 p (frame i)) (B.property.1 p (frame i))
  obtain ⟨ha, hb, _⟩ :=
    the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
      α β F hα hβ
  obtain ⟨htri, hflat⟩ :=
    the_two_actual_relative_charges_differ_by_the_flat_cubic_and_the_mixed_exact_term
      K ν A B C p hC
  have ha' : traceRows α = a :=
    trace_difference (fun i => A.val p (frame i)) (fun i => B.val p (frame i))
  have hb' : traceRows β = b :=
    trace_difference (fun i => C.val p (frame i)) (fun i => B.val p (frame i))
  have hx : traceRows (F - q α) = x := by
    unfold x
    rw [hB, sub_zero]
    exact trace_difference F (q α)
  have hy : y = -traceRows (q β) := by
    unfold y
    rw [hC, hB, sub_zero, zero_sub]
    rfl
  have h₁ : T β (F - q α) = inner ℝ x b := by
    calc
      _ = inner ℝ (traceRows β) (traceRows (F - q α)) := (hb _).symm
      _ = _ := by rw [hb', hx, real_inner_comm]
  have h₂ : T α (q β) = -inner ℝ a y := by
    calc
      _ = inner ℝ (traceRows α) (traceRows (q β)) := (ha _).symm
      _ = _ := by rw [ha', hy, inner_neg_right, neg_neg]
  have h₃ : T β (q β) = inner ℝ b (quadraticRows ν C B p) := by
    rw [← hb']
    exact (hb (q β)).symm
  change L A B - L A C = L C B + (T β (F - q α) + T α (q β)) at htri
  change L C B = -(1/3 : ℝ) * T β (q β) at hflat
  rw [h₁, h₂, ← sub_eq_add_neg] at htri
  rw [h₃] at hflat
  exact ⟨htri, hflat⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalFlatTriangleHasTheActualTwoGreenTerms
