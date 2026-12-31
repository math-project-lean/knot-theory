import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
import KnotHolonomy.ProofExecution20261113.OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod
import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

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

open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
open HolonomyPerturbation ReferenceConnection
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
open OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
set_option maxHeartbeats 19600000
set_option maxRecDepth 14500

namespace KnotHolonomy.ProofExecution20261113.OriginalEqualAngularRatesGiveTheExactBoundedPhysicalDifference

private theorem generator_trace_square (s : ℝ) :
    (-(1/2 : ℝ)) * (Matrix.trace
      ((s • KnotHolonomy.Analysis.SU2AngularConnection.H) *
       (s • KnotHolonomy.Analysis.SU2AngularConnection.H))).re = s ^ 2 := by
  rw [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]
  simp [KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.trace,
    Fin.sum_univ_two, Complex.real_smul, Complex.mul_re]
  ring

theorem the_genuine_tube_frame_reads_the_physical_norm_and_equal_meridian_frequencies_leave_only_a_bounded_longitude :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (A B : SmoothConnection K),
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun p => formRows ν A p - formRows ν B p
    (∀ (x : nativeTubeSourceOpen K), ‖x.1.2‖ ≤ innerRadius K →
      let p := nativeTubeParam K x
      let e := nativeTubeConeFrame K (ν : ℝ) x
      let b := fun i => A.val p (e i) - B.val p (e i)
      ‖a p‖ ^ 2 = ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (b i * b i)).re) ∧
    ∀ (freq : ℝ) (α β : CircleForm) (r : ℝ),
      0 < r → r ≤ innerRadius K → BetaSmooth α → BetaSmooth β →
      NativeCollarNormalForm K A.val freq α r →
      NativeCollarNormalForm K B.val freq β r →
      let c := fun (s : Circle) =>
        (α s (angularDirection s) - β s (angularDirection s)) / tubeLongitudinalSpeed K s
      (∀ x : nativeTubeSourceOpen K, ‖x.1.2‖ < r →
        ‖a (nativeTubeParam K x)‖ ^ 2 = (c x.1.1) ^ 2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖a p‖ ≤ M) ∧ MemLp a 2 μ ∧ MemLp a ⊤ μ := by
  intro K ν hν A B μ a
  obtain ⟨w, hw, hread, _⟩ :=
    the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows K B ν hν A
  have hnorm (p : Complement K) :
      ‖a p‖ ^ 2 = nativeConeOneFormInner K (ν : ℝ) 1 p (w p) (w p) := by
    let v := fun i => w p (patchedConeFrame K (ν : ℝ) 1 p i)
    let b := fun i => SU2HilbertTrace.toMatrix (v i)
    have hb (i : Fin 3) : b i ∈ su2 := (SU2HilbertTrace.toActual (v i)).property
    have he : traceRows b = a p := hread p
    have ht :=
      the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
        b b 0 hb hb
    rw [← he, ← real_inner_self_eq_norm_sq, ht.1 b]
    change _ = ∑ i, inner ℝ (v i) (v i)
    exact Finset.sum_congr rfl fun i _ => (SU2HilbertTrace.inner_eq_neg_half_trace (v i) (v i)).symm
  have htube (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
      let p := nativeTubeParam K x
      let e := nativeTubeConeFrame K (ν : ℝ) x
      let b := fun i => A.val p (e i) - B.val p (e i)
      ‖a p‖ ^ 2 = ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (b i * b i)).re := by
    intro p e b
    rw [hnorm]
    unfold p
    rw [nativeConeOneFormInner_nativeTubeParam K hν 1 x hx]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [SU2HilbertTrace.inner_eq_neg_half_trace, hw]
  refine ⟨htube, ?_⟩
  intro freq α β r hr hri hα hβ hA hB c
  have hlocal (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < r) :
      ‖a (nativeTubeParam K x)‖ ^ 2 = (c x.1.1) ^ 2 := by
    let p := nativeTubeParam K x
    let e := nativeTubeConeFrame K (ν : ℝ) x
    let b := fun i => A.val p (e i) - B.val p (e i)
    obtain ⟨_, hA₀, hA₁, hA₂⟩ :=
      the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate
        K (ν : ℝ) A.val freq α r hA x hx
    obtain ⟨_, hB₀, hB₁, hB₂⟩ :=
      the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate
        K (ν : ℝ) B.val freq β r hB x hx
    have hb₀ : b 0 = c x.1.1 • KnotHolonomy.Analysis.SU2AngularConnection.H := by
      unfold b c p e
      rw [hA₀, hB₀, ← sub_smul, ← sub_div]
    have hb₁ : b 1 = 0 := sub_eq_zero.mpr (hA₁.trans hB₁.symm)
    have hb₂ : b 2 = 0 := sub_eq_zero.mpr (hA₂.trans hB₂.symm)
    have he : ‖a p‖ ^ 2 = ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (b i * b i)).re :=
      htube x (hx.le.trans hri)
    change ‖a p‖ ^ 2 = _
    rw [he, Fin.sum_univ_three, hb₀, hb₁, hb₂]
    simpa using generator_trace_square (c x.1.1)
  refine ⟨hlocal, ?_⟩
  have ha : Continuous a :=
    (the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
      K ν hν A B).1
  have hc : Continuous c := by
    have h₁ := (the_actual_haar_average_times_the_positive_angular_length_is_the_original_longitude_period α hα).1
    have h₂ := (the_actual_haar_average_times_the_positive_angular_length_is_the_original_longitude_period β hβ).1
    exact (h₁.sub h₂).div (tubeLongitudinalSpeed_continuous K)
      (fun s => (tubeLongitudinalSpeed_pos K s).ne')
  have hrt : r ≤ tubeRadius K :=
    hri.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D, hD⟩ := (complementTubeBall_compl_isCompact K hr hrt).exists_bound_of_continuousOn ha.continuousOn
  let M := max 0 (max C D)
  have hbound (p : Complement K) : ‖a p‖ ≤ M := by
    refine le_trans ?_ (le_max_right 0 (max C D))
    by_cases hp : p ∈ complementTubeBall K r
    · obtain ⟨ht, hrad⟩ := (mem_complementTubeBall_iff K hrt p).mp hp
      let x := nativeTubeSourceOfPoint K p ht
      have he := hlocal x hrad
      rw [show nativeTubeParam K x = p from nativeTubeParam_sourceOfPoint K p ht] at he
      have hnormc : ‖a p‖ = ‖c x.1.1‖ := by
        rw [Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (he.trans (sq_abs _).symm)
      rw [hnormc]
      exact (hC _ (Set.mem_univ _)).trans (le_max_left _ _)
    · exact (hD p hp).trans (le_max_right _ _)
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  exact ⟨M, le_max_left _ _, hbound,
    MemLp.of_bound ha.aestronglyMeasurable M (Eventually.of_forall hbound),
    memLp_top_of_bound ha.aestronglyMeasurable M (Eventually.of_forall hbound)⟩

end KnotHolonomy.ProofExecution20261113.OriginalEqualAngularRatesGiveTheExactBoundedPhysicalDifference
