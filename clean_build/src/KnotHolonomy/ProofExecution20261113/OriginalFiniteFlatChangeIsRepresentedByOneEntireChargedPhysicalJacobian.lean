import KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
import KnotHolonomy.ProofExecution20261113.OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeShiftIsIndependentOfTheFlatAnchorAtOneFrequency
import KnotHolonomy.ProofExecution20261113.OriginalAnyKnotHasADiagonalComparisonAndAUnitCorrectionAtEachIntegralCover
import KnotHolonomy.ProofExecution20261113.OriginalSmoothGaugeOverADiagonalAnchorReadsTheSameTwoChargedComplexRows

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
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
set_option maxHeartbeats 17100000
set_option maxRecDepth 12300
open OriginalSimultaneousSmoothGaugePreservesThePhysicalNormAndRelativeCubic
open OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor
open HolonomyPerturbation ReferenceConnection
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open OriginalWeakGaugeShiftIsIndependentOfTheFlatAnchorAtOneFrequency
open OriginalAnyKnotHasADiagonalComparisonAndAUnitCorrectionAtEachIntegralCover
open OriginalSmoothGaugeOverADiagonalAnchorReadsTheSameTwoChargedComplexRows
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option maxHeartbeats 25200000
set_option maxRecDepth 18500
set_option synthInstance.maxHeartbeats 1080000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatChangeIsRepresentedByOneEntireChargedPhysicalJacobian

private theorem physical_pair_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → Triples} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p => inner ℝ (f p) (g p)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
  rw [hp, hq]

theorem the_flat_action_difference_at_one_frequency_times_the_cover_order_is_the_integral_of_the_actual_charged_determinant_with_all_square_bounds :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun (A B : SmoothConnection K) p => formRows ν A p - formRows ν B p
    let L := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ MemLp (quadraticRows ν A B) 2 μ
    let D := fun (A B : SmoothConnection K) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (a A B p) (quadraticRows ν A B p) ∂μ
    let R := fun (freq : ℝ) (A : SmoothConnection K) =>
      ∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
        NativeCollarNormalForm K A.val freq β r
    ∀ (ell : ℕ) (freq : ℝ), (ν : ℝ) * freq = (ell : ℝ) →
    ∀ (B J C : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
      R freq B.val → R freq J.val → L C.val B.val → act g J.val = C.val →
      let e := patchedConeFrame K (ν : ℝ) 1
      ∃ (a b h : Complement K → ℂ) (s : Complement K → Fin 3 → ℝ)
      (w r : Complement K → Fin 3 → ℂ) (Q : Complement K → ℝ),
      let P := fun p => Matrix.of fun (i j : Fin 3) =>
        ![s p j, (w p j).re, (w p j).im] i
      let E := fun p => -2 * (ν : ℝ) * (P p).det
      (ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧
      (∀ p, Complex.normSq (a p) + Complex.normSq (b p) = 1 ∧ ‖h p‖ = 1) ∧
      (∀ p j, mvfderiv (𝓡 3) a p (e p j) =
        -Complex.I * (s p j : ℂ) * a p + w p j * star (b p)) ∧
      (∀ p j, mvfderiv (𝓡 3) b p (e p j) + 2 * r p j * b p =
        -Complex.I * (s p j : ℂ) * b p - w p j * star (a p)) ∧
      (∀ p j, mvfderiv (𝓡 3) h p (e p j) = 2 * (ν : ℂ) * r p j * h p) ∧
      MemLp Q 2 μ ∧ (∀ p i j, |(P p).adjugate i j| ≤ |Q p|) ∧ Integrable E μ) ∧
      (ν : ℝ) * (D C.val B.val - D J.val B.val) = ∫ p, E p ∂μ := by
  intro K ν hν μ a L D R ell freq hcompat B J C g hB hJ hCB hg e
  have hpos : 0 < ν := Nat.cast_pos.mp hν
  obtain ⟨_, _, _, hcurv, _⟩ :=
    the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots K ν hpos
  have hflat (X : FlatConnection K) (p : Complement K) : spatialRows ν X.val p = 0 :=
    (hcurv X.val p).mpr (X.property p)
  obtain ⟨_, htransfer, _⟩ :=
    the_same_flat_physical_cubic_and_both_square_integrability_conditions_transfer_to_every_bounded_anchor_including_the_equal_frequency_case
      K ν hν
  obtain ⟨hshift, hbounded⟩ :=
    the_actual_finite_gauge_shift_can_be_computed_on_a_different_flat_anchor_with_the_same_meridian_frequency
      K ν hν
  obtain ⟨βB, rB, hsB, hrB, hiB, hcB⟩ := hB
  obtain ⟨βJ, rJ, hsJ, hrJ, hiJ, hcJ⟩ := hJ
  have hBJ := hbounded B.val J.val freq βB βJ rB rJ hrB hiB hrJ hiJ hsB hsJ hcB hcJ
  obtain ⟨hCJ, hsum⟩ :=
    htransfer B.val J.val C.val (hflat B) (hflat J) (hflat C) hBJ hCB
  obtain ⟨A, hdiag, ⟨βA, rA, hsA, hrA, hiA, hcA⟩, h, hh, hunit, hdh⟩ :=
    the_actual_diagonal_anchor_and_unit_phase_exist_together_on_the_original_complement_at_every_compatible_frequency
      K ν ell freq hpos hcompat
  have hJA := hbounded J.val A.val freq βJ βA rJ rA hrJ hiJ hrA hiA hsJ hsA hcJ hcA
  have hgJ : L (act g J.val) J.val := by rw [hg]; exact hCJ
  obtain ⟨hTA, heq⟩ := hshift J.val A.val g (hflat J) (hflat A) hJA hgJ
  let T : SmoothConnection K := act g A.val
  have hdiff : D C.val B.val - D J.val B.val = D T A.val := by
    have h₁ : D C.val B.val = D C.val J.val + D J.val B.val := hsum
    have h₂ : D (act g J.val) J.val = D T A.val := heq
    rw [hg] at h₂
    rw [h₁, add_sub_cancel_right, h₂]
  obtain ⟨ha, hb, hpoint⟩ :=
    the_actual_gauge_entries_obey_the_charged_equations_with_the_very_same_physical_determinant_and_adjugate_bound
      K ν A.val g hdiag
  let Y := fun p j => T.val p (e p j) - A.val.val p (e p j)
  let s := fun p j => (Y p j 0 0).im
  let w := fun p j => Y p j 0 1
  let r := fun p j => A.val.val p (e p j) 0 0
  let Q := fun p => ‖quadraticRows ν T A.val p‖
  refine ⟨(fun p => (g.val p : Matrix2) 0 0), (fun p => (g.val p : Matrix2) 0 1),
    h, s, w, r, Q, ?_⟩
  intro P E
  let f := fun p => inner ℝ (a T A.val p) (quadraticRows ν T A.val p)
  have hL : L T A.val := hTA
  have hf : Integrable f μ := physical_pair_integrable hL.1 hL.2
  have hE : E = fun p => (ν : ℝ) * (-(1/3 : ℝ) * f p) := by
    funext p
    have hdet : -(1/3 : ℝ) * f p = -2 * (P p).det := (hpoint p).2.2.2.1
    change -2 * (ν : ℝ) * (P p).det = (ν : ℝ) * (-(1/3 : ℝ) * f p)
    rw [hdet]
    ring
  refine ⟨⟨ha, hb, hh, fun p => ⟨(hpoint p).1, hunit p⟩,
    fun p => (hpoint p).2.1, fun p => (hpoint p).2.2.1,
    fun p j => hdh p (e p j), hL.2.norm, ?_, ?_⟩, ?_⟩
  · intro p i j
    rw [abs_of_nonneg (show 0 ≤ Q p from norm_nonneg _)]
    exact (hpoint p).2.2.2.2 i j
  · rw [hE]
    exact (hf.const_mul (-(1/3 : ℝ))).const_mul (ν : ℝ)
  · rw [hdiff, hE]
    change (ν : ℝ) * (-(1/3 : ℝ) * ∫ p, f p ∂μ) =
      ∫ p, (ν : ℝ) * (-(1/3 : ℝ) * f p) ∂μ
    rw [integral_const_mul, integral_const_mul]

end KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatChangeIsRepresentedByOneEntireChargedPhysicalJacobian
