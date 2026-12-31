import KnotHolonomy.ProofExecution20261113.OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
open OriginalFullPerturbedBodyHasItsActualEnergyControl (formRows)
open OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
open OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open OriginalFullPerturbedBodyHasItsActualEnergyControl (traceRows)
open private physical_square_is_continuous physical_square_is_integrable_of_compact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
open private scaleConnection scaleConnection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open private testNormSquare_support_of_zero_off from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
open private actual_mul_norm_le_two actual_adjoint_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxRecDepth 28000
set_option maxHeartbeats 56000000
set_option synthInstance.maxHeartbeats 850000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalTestsAndAlmostEverywhereBoundsControlTheSameAlignedSpatialVelocity

private theorem rows_bound_everywhere
    {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (D : SmoothConnection K) (d : ℝ)
    (h : ∀ᵐ x ∂(patchedConeMeasure K (ν : ℝ)), ‖formRows ν D x‖ ≤ 2 * d) :
    ∀ y : Complement K, ‖formRows ν D y‖ ≤ 2 * d := by
  let μ := patchedConeMeasure K (ν : ℝ)
  let : μ.IsOpenPosMeasure := patchedConeMeasure_fullSupport K hν.ne'
  have hc : Continuous (formRows ν D) := by
    unfold formRows traceRows
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have he : Continuous (fun x => D.val x (patchedConeFrame K (ν : ℝ) 1 x i.1)) :=
      D.2.2.continuous.comp (patchedConeFrame_contMDiff K hν.ne' 1 i.1).continuous
    have hs : Continuous (fun _ : Complement K => (Real.sqrt 2)⁻¹) := continuous_const
    exact hs.smul ((continuous_apply i.2.2).comp ((continuous_apply i.2.1).comp he))
  let f : Complement K → ℝ := fun x => ‖formRows ν D x‖
  let g : Complement K → ℝ := fun x => min (f x) (2 * d)
  have hf : Continuous f := hc.norm
  have hg : Continuous g := hf.min continuous_const
  have hgf : g =ᵐ[μ] f := by
    filter_upwards [h] with x hx
    exact min_eq_left hx
  have heq : g = f := Measure.eq_of_ae_eq hgf hg hf
  intro y
  calc
    ‖formRows ν D y‖ = g y := (congrFun heq y).symm
    _ ≤ 2 * d := min_le_right _ _

private theorem evaluation_from_rows
    {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (y : Complement K) (v : TangentSpace (𝓡 3) y)
    (D : SmoothConnection K) (d : ℝ)
    (h : ‖formRows ν D y‖ ≤ 2 * d) :
    ‖D.val y v‖ ≤ (∑ i : Fin 3, ‖patchedConeCoframe K (ν : ℝ) 1 y i v‖) * (4 * d) := by
  let e := patchedConeFrame K (ν : ℝ) 1 y
  let a := fun i : Fin 3 => patchedConeCoframe K (ν : ℝ) 1 y i v
  let r := physicalOriginalTestMagnitude ν D y
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hb : r ≤ 4 * d := by
    calc
      r = ‖r‖ := (Real.norm_of_nonneg hr).symm
      _ ≤ 2 * ‖formRows ν D y‖ := (rowBounds ν D y).2
      _ ≤ 2 * (2 * d) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 * d := by ring
  have hs : 0 ≤ testNormSquare ν D y :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi (i : Fin 3) : ‖D.val y (e i)‖ ≤ 4 * d := by
    have hi2 : ‖D.val y (e i)‖ ^ 2 ≤ testNormSquare ν D y :=
      Finset.single_le_sum (f := fun j : Fin 3 => ‖D.val y (e j)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hir : ‖D.val y (e i)‖ ≤ r :=
      (Real.le_sqrt (norm_nonneg _) hs).2 hi2
    exact hir.trans hb
  have he : (∑ i, a i • D.val y (e i)) = D.val y v := by
    have hmap := congrArg (D.val y) (patchedConeFrame_expansion K hν.ne' 1 y v)
    simp only [map_sum, map_smul] at hmap
    exact hmap
  calc
    ‖D.val y v‖ = ‖∑ i, a i • D.val y (e i)‖ := congrArg norm he.symm
    _ ≤ ∑ i, ‖a i • D.val y (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (4 * d) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hi i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * (4 * d) := (Finset.sum_mul _ _ _).symm

private theorem aligned_matrix_bound (U : SU2) (A : Matrix2) :
    ‖(U : Matrix2) * A * star (U : Matrix2)‖ ≤ 4 * ‖A‖ := by
  let M : Matrix2 := U
  have hu : ‖M‖ ≤ 1 := actual_su2_norm_le_one U
  have hadj : ‖star M‖ ≤ ‖M‖ := actual_adjoint_norm_le M
  have hs : ‖star M‖ ≤ 1 := hadj.trans hu
  have hleft : ‖M * A‖ ≤ 2 * ‖A‖ := by
    calc
      ‖M * A‖ ≤ 2 * ‖M‖ * ‖A‖ := actual_mul_norm_le_two M A
      _ ≤ 2 * 1 * ‖A‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (by norm_num)) (norm_nonneg _)
      _ = 2 * ‖A‖ := by ring
  calc
    ‖M * A * star M‖ ≤ 2 * ‖M * A‖ * ‖star M‖ :=
      actual_mul_norm_le_two (M * A) (star M)
    _ ≤ 2 * ‖M * A‖ * 1 :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (norm_nonneg _))
    _ ≤ 2 * (2 * ‖A‖) * 1 := by
      rw [mul_one, mul_one]
      exact mul_le_mul_of_nonneg_left hleft (by norm_num)
    _ = 4 * ‖A‖ := by ring

private theorem cutoff_test_integral
    {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W))
    (χ : Complement K → ℝ) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hrange : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hc : HasCompactSupport (testNormSquare ν (scaleConnection χ hχ W))) :
    let μ := patchedConeMeasure K (ν : ℝ)
    (∫ x, physicalOriginalTestMagnitude ν (scaleConnection χ hχ W) x ∂μ) ≤
      ∫ x, physicalOriginalTestMagnitude ν W x ∂μ := by
  intro μ
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  let V := scaleConnection χ hχ W
  have hiV : Integrable (physicalOriginalTestMagnitude ν V) μ :=
    (physical_testMagnitude_memLp ν hν V hc).integrable (by norm_num)
  have hiW : Integrable (physicalOriginalTestMagnitude ν W) μ :=
    (physical_testMagnitude_memLp ν hν W hW).integrable (by norm_num)
  apply integral_mono hiV hiW
  intro x
  have hn : 0 ≤ χ x := (hrange x).1
  have hu : χ x ≤ 1 := (hrange x).2
  have he : testNormSquare ν V x = χ x ^ 2 * testNormSquare ν W x := by
    simp only [V, testNormSquare, scaleConnection_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hn, mul_pow, Finset.mul_sum]
  have hs : 0 ≤ testNormSquare ν W x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hχ2 : χ x ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hn hu 2
  apply Real.sqrt_le_sqrt
  calc
    testNormSquare ν V x = χ x ^ 2 * testNormSquare ν W x := he
    _ ≤ 1 * testNormSquare ν W x := mul_le_mul_of_nonneg_right hχ2 hs
    _ = testNormSquare ν W x := one_mul _

private theorem local_tests_to_rows
    {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (y : Complement K) (D : SmoothConnection K) (d : ℝ) (hd : 0 ≤ d)
    (O : Set (Complement K)) (hO : O ∈ 𝓝 y)
    (htest : ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      (∀ x ∉ O, ∀ u : TangentSpace (𝓡 3) x, W.val x u = 0) →
      Integrable (tracePairingDensity ν D W) (patchedConeMeasure K (ν : ℝ)) ∧
      |∫ x, tracePairingDensity ν D W x ∂(patchedConeMeasure K (ν : ℝ))| ≤
        d * (∫ x, physicalOriginalTestMagnitude ν W x ∂(patchedConeMeasure K (ν : ℝ)))) :
    ‖formRows ν D y‖ ≤ 2 * d := by
  let μ := patchedConeMeasure K (ν : ℝ)
  let : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  let : SigmaCompactSpace (Complement K) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨T, hT, hyT⟩ := exists_compact_mem_nhds y
  have hsub : ({y} : Set (Complement K)) ⊆ interior (O ∩ T) :=
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hO hyT))
  obtain ⟨χ, hOne, hOff, hRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓡 3) (n := (⊤ : ℕ∞)) isClosed_singleton hsub
  have hy : χ y = 1 := hOne.self_of_nhdsSet y (mem_singleton y)
  let C := scaleConnection χ χ.contMDiff D
  have hglobal : ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      Integrable (tracePairingDensity ν C W) μ ∧
      |∫ x, tracePairingDensity ν C W x ∂μ| ≤
        d * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ) := by
    intro W hW
    let V := scaleConnection χ χ.contMDiff W
    have hzero (x : Complement K) (hx : x ∉ O ∩ T)
        (u : TangentSpace (𝓡 3) x) : V.val x u = 0 := by
      change χ x • W.val x u = 0
      rw [hOff x hx, zero_smul]
    have hcompact : HasCompactSupport (testNormSquare ν V) :=
      (testNormSquare_support_of_zero_off ν V hT
        (fun x hx => hzero x (fun h => hx h.2))).1
    have hout : ∀ x ∉ O, ∀ u : TangentSpace (𝓡 3) x, V.val x u = 0 :=
      fun x hx => hzero x (fun h => hx h.1)
    obtain ⟨hint, hbound⟩ := htest V hcompact hout
    have hpair : tracePairingDensity ν C W = tracePairingDensity ν D V := by
      funext x
      simp only [C, V, tracePairingDensity, scaleConnection_apply,
        smul_mul_assoc, mul_smul_comm]
    have hmono : (∫ x, physicalOriginalTestMagnitude ν V x ∂μ) ≤
        ∫ x, physicalOriginalTestMagnitude ν W x ∂μ :=
      cutoff_test_integral ν hν W hW χ χ.contMDiff hRange hcompact
    rw [hpair]
    exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_left hmono hd)⟩
  have hae := the_original_physical_lone_tests_bound_the_actual_smooth_gradient_pointwise
    K ν hν C d hd hglobal
  have hrows : ∀ᵐ x ∂μ, ‖formRows ν C x‖ ≤ 2 * d := by
    filter_upwards [hae] with x hx
    exact hx.2
  have hpoint := rows_bound_everywhere ν hν C d hrows y
  have heval (u : TangentSpace (𝓡 3) y) : C.val y u = D.val y u := by
    change χ y • D.val y u = D.val y u
    rw [hy, one_smul]
  have heq : formRows ν C y = formRows ν D y := by
    unfold formRows
    apply congrArg traceRows
    funext i
    exact heval _
  rw [heq] at hpoint
  exact hpoint

theorem the_same_velocity_constant_controls_aligned_evaluations_from_physical_rows_and_local_tests :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (y : Complement K) (v : TangentSpace (𝓡 3) y),
      let μ := patchedConeMeasure K (ν : ℝ)
      ∃ C : ℝ, 0 < C ∧ ∀ (D : SmoothConnection K) (d : ℝ), 0 ≤ d →
        let bound := ∀ U : SU2,
          ‖(U : Matrix2) * D.val y v * star (U : Matrix2)‖ ≤ C * d
        ((∀ᵐ x ∂μ, ‖formRows ν D x‖ ≤ 2 * d) → bound) ∧
        ((∃ O ∈ 𝓝 y, ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
           (∀ x ∉ O, ∀ u : TangentSpace (𝓡 3) x, W.val x u = 0) →
           Integrable (tracePairingDensity ν D W) μ ∧
           |∫ x, tracePairingDensity ν D W x ∂μ| ≤
             d * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ)) → bound) := by
  intro K ν hν y v μ
  let L := ∑ i : Fin 3, ‖patchedConeCoframe K (ν : ℝ) 1 y i v‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C := 16 * L + 1
  have hC : 0 < C := by
    unfold C
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hL) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro D d hd bound
  have hcommon : ‖formRows ν D y‖ ≤ 2 * d → bound := by
    intro hr U
    have hv : ‖D.val y v‖ ≤ L * (4 * d) :=
      evaluation_from_rows ν hν y v D d hr
    calc
      ‖(U : Matrix2) * D.val y v * star (U : Matrix2)‖ ≤ 4 * ‖D.val y v‖ :=
        aligned_matrix_bound U (D.val y v)
      _ ≤ 4 * (L * (4 * d)) := mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = 16 * L * d := by ring
      _ ≤ 16 * L * d + d := le_add_of_nonneg_right hd
      _ = C * d := by unfold C; ring
  constructor
  · intro hae
    exact hcommon (rows_bound_everywhere ν hν D d hae y)
  · rintro ⟨O, hO, htest⟩
    exact hcommon (local_tests_to_rows ν hν y D d hd O hO htest)

end KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalTestsAndAlmostEverywhereBoundsControlTheSameAlignedSpatialVelocity
