import KnotHolonomy.ProofExecution20261113.OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap
import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffEnergy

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
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open SingularAnalysis.DiagonalCutoff ReferenceConnection
open OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap
set_option maxHeartbeats 18900000
set_option maxRecDepth 11200

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoNativeCollarsMakeTheFlatCubicCompactlySupportedWithOneGlobalBound

theorem the_physical_cubic_is_uniformly_bounded_by_the_cube_of_the_difference_and_vanishes_throughout_the_actual_common_collar :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let D := fun (X Y : SmoothConnection K) p =>
      -(1/3 : ℝ) * inner ℝ (formRows ν X p - formRows ν Y p) (quadraticRows ν X Y p)
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ (A B : SmoothConnection K) (p : Complement K),
      |D A B p| ≤ M * ‖formRows ν A p - formRows ν B p‖ ^ 3) ∧
    ∀ (A B : SmoothConnection K) (f g : ℝ) (α β : CircleForm) (R : ℝ),
      0 < R → R ≤ tubeRadius K →
      NativeCollarNormalForm K A.val f α R →
      NativeCollarNormalForm K B.val g β R →
      Continuous (D A B) ∧ HasCompactSupport (D A B) ∧ Integrable (D A B) μ ∧
      (∀ p ∈ complementTubeBall K R, quadraticRows ν A B p = 0 ∧ D A B p = 0) ∧
      ∀ (L : ℝ), 0 < L → Real.exp (-L) < R →
        ∀ p, nativeCutoff K L p * D A B p = D A B p := by
  intro K ν hν μ D
  obtain ⟨Q, _, hQ⟩ :=
    one_fixed_continuous_bilinear_map_on_physical_rows_reads_the_actual_commutator
  refine ⟨|-(1/3 : ℝ)| * ‖Q‖, by positivity, ?_, ?_⟩
  · intro A B p
    let a := formRows ν A p - formRows ν B p
    have he : Q a a = quadraticRows ν A B p := hQ K ν A B p
    change |-(1/3 : ℝ) * inner ℝ a (quadraticRows ν A B p)| ≤ |-(1/3 : ℝ)| * ‖Q‖ * ‖a‖ ^ 3
    rw [← he, abs_mul]
    calc
      _ ≤ |-(1/3 : ℝ)| * (‖a‖ * (‖Q‖ * ‖a‖ * ‖a‖)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm a (Q a a)).trans
          (mul_le_mul_of_nonneg_left (Q.le_opNorm₂ a a) (norm_nonneg a))) (abs_nonneg _)
      _ = _ := by ring
  intro A B f g α β R hR hRt hA hB
  let a := fun p => formRows ν A p - formRows ν B p
  have ha : Continuous a :=
    (the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
      K ν hν A B).1
  have hquad : Continuous (quadraticRows ν A B) := by
    have he : quadraticRows ν A B = fun p => Q (a p) (a p) :=
      funext fun p => (hQ K ν A B p).symm
    rw [he]
    exact (Q.continuous.comp ha).clm_apply ha
  have hD : Continuous (D A B) :=
    continuous_const.mul (ha.inner (𝕜 := ℝ) hquad)
  have hzero (p : Complement K) (hp : p ∈ complementTubeBall K R) :
      quadraticRows ν A B p = 0 ∧ D A B p = 0 := by
    obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt p).mp hp
    let x := nativeTubeSourceOfPoint K p ht
    have hx : ‖x.1.2‖ < R := hr
    have hdiag (C : SmoothConnection K) (r : ℝ) (γ : CircleForm)
        (hC : NativeCollarNormalForm K C.val r γ R) :
        ∀ v, ∃ z : ℝ, C.val p v = z • KnotHolonomy.Analysis.SU2AngularConnection.H := by
      have he : ∀ v, ∃ z : ℝ, C.val (nativeTubeParam K x) v =
          z • KnotHolonomy.Analysis.SU2AngularConnection.H :=
        (the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate
          K (ν : ℝ) C.val r γ R hC x hx).1
      rw [show nativeTubeParam K x = p from nativeTubeParam_sourceOfPoint K p ht] at he
      exact he
    let e := patchedConeFrame K (ν : ℝ) 1 p
    let b := fun i => A.val p (e i) - B.val p (e i)
    have hb (i : Fin 3) : ∃ z : ℝ, b i = z • KnotHolonomy.Analysis.SU2AngularConnection.H := by
      obtain ⟨s, hs⟩ := hdiag A f α hA (e i)
      obtain ⟨t, ht'⟩ := hdiag B g β hB (e i)
      exact ⟨s - t, by unfold b; rw [hs, ht', sub_smul]⟩
    have hcomm (i j : Fin 3) : b i * b j - b j * b i = 0 := by
      obtain ⟨s, hs⟩ := hb i
      obtain ⟨t, ht'⟩ := hb j
      rw [hs, ht', smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_comm s t, sub_self]
    have hq : quadraticRows ν A B p = 0 := by
      apply PiLp.ext
      intro i
      change (Real.sqrt 2)⁻¹ •
        (b (coneHodgeFirst i.1) * b (coneHodgeSecond i.1) -
          b (coneHodgeSecond i.1) * b (coneHodgeFirst i.1)) i.2.1 i.2.2 = (0 : ℂ)
      rw [hcomm, Matrix.zero_apply, smul_zero]
    refine ⟨hq, ?_⟩
    change -(1/3 : ℝ) * inner ℝ (a p) (quadraticRows ν A B p) = 0
    rw [hq, inner_zero_right, mul_zero]
  have hc : HasCompactSupport (D A B) := by
    apply HasCompactSupport.of_support_subset_isCompact (complementTubeBall_compl_isCompact K hR hRt)
    intro p hp ht
    exact hp (hzero p ht).2
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  refine ⟨hD, hc, hD.integrable_of_hasCompactSupport hc, hzero, ?_⟩
  intro L hL hLR p
  by_cases hp : p ∈ complementTubeBall K R
  · rw [(hzero p hp).2, mul_zero]
  have hone : nativeCutoff K L p = 1 := by
    by_cases ht : p ∈ puncturedTube K
    · rw [nativeCutoff_eq_tube K L ht]
      apply planeCutoff_eq_one hL
      exact hLR.le.trans (le_of_not_gt fun hr =>
        hp ((mem_complementTubeBall_iff K hRt p).mpr ⟨ht, hr⟩))
    · simp [nativeCutoff, ht]
  rw [hone, one_mul]

end KnotHolonomy.ProofExecution20261113.OriginalTwoNativeCollarsMakeTheFlatCubicCompactlySupportedWithOneGlobalBound
