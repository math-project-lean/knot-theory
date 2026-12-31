import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFlatTriangleHasTheActualTwoGreenTerms
import KnotHolonomy.ProofExecution20261113.OriginalMixedPhysicalCurvatureIntegralsAreExactlySymmetric
import KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalDifferenceTransfersTheSquareIntegrableQuadraticRows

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
open OriginalPhysicalFlatTriangleHasTheActualTwoGreenTerms
open OriginalBoundedPhysicalDifferenceTransfersTheSquareIntegrableQuadraticRows
open OriginalMixedPhysicalCurvatureIntegralsAreExactlySymmetric
set_option maxHeartbeats 11500000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualRelativeChargesIntegrateToTheTrueFlatCubic

private theorem integrable_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → Triples} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem the_actual_relative_charge_difference_is_the_integral_of_the_same_flat_cubic :
  ∀ (K : Representative) (ν : ℕ) (A B C : SmoothConnection K), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun p => formRows ν A p - formRows ν B p
    let b := fun p => formRows ν C p - formRows ν B p
    let d := fun p => formRows ν A p - formRows ν C p
    (∀ p, spatialRows ν B p = 0) → (∀ p, spatialRows ν C p = 0) →
    MemLp (spatialRows ν A) 2 μ → MemLp a 2 μ → MemLp d 2 μ → MemLp (quadraticRows ν A C) 2 μ →
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ p ∂μ, ‖a p‖ ≤ M) →
    let L := fun (X Y : SmoothConnection K) p =>
      inner ℝ (formRows ν X p - formRows ν Y p)
        (spatialRows ν X p - (1/3 : ℝ) • quadraticRows ν X Y p)
    let U := fun (X Y : SmoothConnection K) => ∫ p, L X Y p ∂μ
    MemLp b 2 μ ∧ MemLp (quadraticRows ν C B) 2 μ ∧
    Integrable (L A B) μ ∧ Integrable (L A C) μ ∧ Integrable (L C B) μ ∧
    Integrable (fun p => inner ℝ (b p) (quadraticRows ν C B p)) μ ∧
    U A B - U A C = U C B ∧
    U C B = -(1/3 : ℝ) * ∫ p, inner ℝ (b p) (quadraticRows ν C B p) ∂μ := by
  intro K ν A B C hν μ a b d hB hC hF ha hd hAC M hM hbound L U
  obtain ⟨hb, hAB, hCB, hlin⟩ :=
    the_actual_flat_comparison_inherits_square_integrable_commutators_from_one_bounded_difference
      K ν A B C ha hd hAC M hM hbound
  let x := fun p => spatialRows ν A p - spatialRows ν B p - quadraticRows ν A B p
  let y := fun p => spatialRows ν C p - spatialRows ν B p - quadraticRows ν C B p
  have hx : MemLp x 2 μ := by
    simpa only [x, hB, sub_zero] using (hlin hF).1
  have hy : MemLp y 2 μ := by
    simpa only [y, hB, hC, sub_zero, zero_sub] using (hlin hF).2
  let f := fun p => inner ℝ (x p) (b p)
  let g := fun p => inner ℝ (a p) (y p)
  obtain ⟨hf, hg, hgreen⟩ :=
    the_same_two_linearized_curvatures_pair_symmetrically_against_the_other_connection_difference
      K B ν hν A C ha hb hx hy M hM hbound
  have htri (p : Complement K) := the_mixed_terms_of_the_true_flat_triangle_are_the_two_actual_green_integrands
    K ν A B C p (hB p) (hC p)
  have hiAB : Integrable (L A B) μ :=
    integrable_pair ha (hF.sub (hAB.const_smul (1/3 : ℝ)))
  have hiAC : Integrable (L A C) μ :=
    integrable_pair hd (hF.sub (hAC.const_smul (1/3 : ℝ)))
  let cubic := fun p => inner ℝ (b p) (quadraticRows ν C B p)
  have hi : Integrable cubic μ := integrable_pair hb hCB
  have heCB : L C B = fun p => -(1/3 : ℝ) * cubic p :=
    funext fun p => (htri p).2
  have hiCB : Integrable (L C B) μ := by
    rw [heCB]
    exact hi.const_mul _
  refine ⟨hb, hCB, hiAB, hiAC, hiCB, hi, ?_, ?_⟩
  · have he : (fun p => L A B p - L A C p) = fun p => L C B p + (f p - g p) :=
      funext fun p => (htri p).1
    have hfg : Integrable (fun p => f p - g p) μ := hf.sub hg
    unfold U
    rw [← integral_sub hiAB hiAC, he, integral_add hiCB hfg, integral_sub hf hg,
      hgreen, sub_self, add_zero]
  · unfold U
    rw [heCB, integral_const_mul]

end KnotHolonomy.ProofExecution20261113.OriginalActualRelativeChargesIntegrateToTheTrueFlatCubic
