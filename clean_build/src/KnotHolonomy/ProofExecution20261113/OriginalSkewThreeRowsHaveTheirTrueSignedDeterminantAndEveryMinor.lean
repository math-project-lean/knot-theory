import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import Mathlib.LinearAlgebra.Matrix.Adjugate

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
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood


open GaugeGeometry

open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
set_option maxHeartbeats 19400000
set_option maxRecDepth 14200

namespace KnotHolonomy.ProofExecution20261113.OriginalSkewThreeRowsHaveTheirTrueSignedDeterminantAndEveryMinor

private def lieMatrix (a : Fin 3 → ℝ) : Matrix2 :=
  coordinateMatrix (a 0, (a 1 : ℂ) + Complex.I * (a 2 : ℂ))

private def twiceCross (a b : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  2 * (a (coneHodgeFirst i) * b (coneHodgeSecond i) -
    a (coneHodgeSecond i) * b (coneHodgeFirst i))

private theorem lie_commutator (a b : Fin 3 → ℝ) :
    lieMatrix a * lieMatrix b - lieMatrix b * lieMatrix a = lieMatrix (twiceCross a b) := by
  apply Matrix.ext
  intro i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [lieMatrix, coordinateMatrix, twiceCross, coneHodgeFirst, coneHodgeSecond,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem cross_adjugate (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    twiceCross (fun j => P j (coneHodgeFirst i)) (fun j => P j (coneHodgeSecond i)) =
      fun j => 2 * P.adjugate i j := by
  funext j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [twiceCross, coneHodgeFirst, coneHodgeSecond] <;> ring

private theorem lie_pair (a b : Fin 3 → ℝ) :
    (-(1/2 : ℝ)) * (Matrix.trace (lieMatrix a * lieMatrix b)).re = ∑ j, a j * b j := by
  simp [lieMatrix, coordinateMatrix, Matrix.trace, Fin.sum_univ_two,
    Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]
  ring

private theorem lie_readback (A : Matrix2) (hA : A ∈ su2) :
    A = lieMatrix ![(A 0 0).im, (A 0 1).re, (A 0 1).im] := by
  have hz : ((A 0 1).re : ℂ) + Complex.I * ((A 0 1).im : ℂ) = A 0 1 := by
    apply Complex.ext <;> simp
  change A = coordinateMatrix ((A 0 0).im, ((A 0 1).re : ℂ) + Complex.I * ((A 0 1).im : ℂ))
  rw [hz]
  exact (coordinateMatrix_matrixCoordinates ⟨A, hA⟩).symm

private theorem lie_twice (b : Fin 3 → ℝ) :
    lieMatrix (fun j => 2 * b j) =
      coordinateMatrix (2 * b 0, 2 * ((b 1 : ℂ) + Complex.I * (b 2 : ℂ))) := by
  unfold lieMatrix
  apply congrArg coordinateMatrix
  apply Prod.ext
  · rfl
  · change (((2 * b 1 : ℝ) : ℂ) + Complex.I * ((2 * b 2 : ℝ) : ℂ)) = _
    push_cast
    ring

private theorem bound_from_squares (B : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (hr : 0 ≤ r)
    (he : r ^ 2 = ∑ i, ∑ j, (2 * B i j) * (2 * B i j)) (i j : Fin 3) :
    |B i j| ≤ r := by
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs, he]
  calc
    (B i j) ^ 2 ≤ (2 * B i j) * (2 * B i j) := by nlinarith [sq_nonneg (B i j)]
    _ ≤ ∑ k, (2 * B i k) * (2 * B i k) :=
      Finset.single_le_sum (f := fun k => (2 * B i k) * (2 * B i k))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ l, ∑ k, (2 * B l k) * (2 * B l k) :=
      Finset.single_le_sum (f := fun l => ∑ k, (2 * B l k) * (2 * B l k))
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem the_normalized_physical_commutator_is_twice_the_adjugate_and_the_signed_cubic_is_negative_twice_the_determinant :
  ∀ Y : Fin 3 → Matrix2, (∀ j, Y j ∈ su2) →
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => ![(Y j 0 0).im, (Y j 0 1).re, (Y j 0 1).im] i
    let q := fun j =>
      Y (coneHodgeFirst j) * Y (coneHodgeSecond j) -
      Y (coneHodgeSecond j) * Y (coneHodgeFirst j)
    (-(1/3 : ℝ) * inner ℝ (traceRows Y) (traceRows q) = -2 * P.det) ∧
    (∀ i j, |P.adjugate i j| ≤ ‖traceRows q‖) ∧
    (∀ i, q i = coordinateMatrix
      (2 * P.adjugate i 0, 2 * ((P.adjugate i 1 : ℂ) + Complex.I * (P.adjugate i 2 : ℂ)))) := by
  intro Y hY P q
  have hcol (i : Fin 3) : Y i = lieMatrix (fun j => P j i) := lie_readback _ (hY i)
  have hq (i : Fin 3) : q i = lieMatrix (fun j => 2 * P.adjugate i j) := by
    unfold q
    rw [hcol (coneHodgeFirst i), hcol (coneHodgeSecond i), lie_commutator, cross_adjugate]
  have hmem (i : Fin 3) : q i ∈ su2 := by
    rw [hq i]
    exact coordinateMatrix_mem_su2 _
  obtain ⟨hfirst, hsecond, _⟩ :=
    the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
      Y q 0 hY hmem
  have hpair (i : Fin 3) :
      (-(1/2 : ℝ)) * (Matrix.trace (Y i * q i)).re = 2 * P.det := by
    rw [hcol i, hq i, lie_pair, Matrix.det_eq_sum_mul_adjugate_col P i, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    change P j i * (2 * P.adjugate i j) = 2 * (P j i * P.adjugate i j)
    ring
  refine ⟨?_, ?_, fun i => (hq i).trans (lie_twice (fun j => P.adjugate i j))⟩
  · have hi : inner ℝ (traceRows Y) (traceRows q) = ∑ _i : Fin 3, 2 * P.det :=
      (hfirst q).trans (Finset.sum_congr rfl fun i _ => hpair i)
    rw [hi, Fin.sum_univ_three]
    ring
  · apply bound_from_squares P.adjugate _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq]
    refine (hsecond q).trans (Finset.sum_congr rfl ?_)
    intro i _
    change (-(1/2 : ℝ)) * (Matrix.trace (q i * q i)).re = _
    rw [hq i, lie_pair]

end KnotHolonomy.ProofExecution20261113.OriginalSkewThreeRowsHaveTheirTrueSignedDeterminantAndEveryMinor
