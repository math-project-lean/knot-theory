import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
import KnotHolonomy.ProofExecution20261113.OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise

open private scaleConnection scaleConnection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open private testNormSquare_support_of_zero_off from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
open private physical_square_nonneg physical_square_is_continuous
  physical_square_is_integrable_of_compact scalar_cutoff_controls_actual_test_square from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants

private theorem localized_bound {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (D : SmoothConnection K) (B : ℝ) (hB : 0 ≤ B)
    (hPair : ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      Integrable (tracePairingDensity ν D W) (patchedConeMeasure K (ν : ℝ)) ∧
      |∫ y, tracePairingDensity ν D W y ∂(patchedConeMeasure K (ν : ℝ))| ≤
        B * (∫ y, physicalOriginalTestMagnitude ν W y ∂(patchedConeMeasure K (ν : ℝ))))
    (S : Set (Complement K)) (hS : IsCompact S)
    (hhigh : ∀ x ∈ S, B ≤ physicalOriginalTestMagnitude ν D x)
    (χ : Complement K → ℝ) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hzero : ∀ x ∉ S, χ x = 0) (hnχ : ∀ x, 0 ≤ χ x) :
    ∀ᵐ x ∂(patchedConeMeasure K (ν : ℝ)), χ x = 1 → physicalOriginalTestMagnitude ν D x ≤ B := by
  let μ := patchedConeMeasure K (ν : ℝ)
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  let d := physicalOriginalTestMagnitude ν D
  let C := scaleConnection χ hχ D
  let W := scaleConnection χ hχ C
  have hC : HasCompactSupport (testNormSquare ν C) :=
    (testNormSquare_support_of_zero_off ν C hS (fun x hx u => by
      rw [show C.val x u = χ x • D.val x u from rfl, hzero x hx, zero_smul])).1
  have hW : HasCompactSupport (testNormSquare ν W) :=
    (testNormSquare_support_of_zero_off ν W hS (fun x hx u => by
      rw [show W.val x u = χ x • C.val x u from rfl, hzero x hx, zero_smul])).1
  have hCDens : tracePairingDensity ν C C = tracePairingDensity ν D W := by
    funext x
    simp only [tracePairingDensity, C, W, scaleConnection_apply, smul_mul_assoc,
      mul_smul_comm, smul_smul]
  have hCi : Integrable (testNormSquare ν C) μ := physical_square_is_integrable_of_compact ν hν C hC
  have hWi : Integrable (physicalOriginalTestMagnitude ν W) μ :=
    (physical_testMagnitude_memLp ν hν W hW).integrable (by norm_num)
  have hs (x : Complement K) : testNormSquare ν C x = χ x ^ 2 * d x ^ 2 := by
    have hd : d x ^ 2 = testNormSquare ν D x := Real.sq_sqrt (physical_square_nonneg ν D x)
    rw [hd]
    exact scalar_cutoff_controls_actual_test_square ν D χ hχ x (hnχ x)
  have hw (x : Complement K) : physicalOriginalTestMagnitude ν W x = χ x ^ 2 * d x := by
    change Real.sqrt (testNormSquare ν (scaleConnection χ hχ C) x) = _
    rw [scalar_cutoff_controls_actual_test_square ν C χ hχ x (hnχ x), hs,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (hnχ x), Real.sqrt_sq (show 0 ≤ d x from Real.sqrt_nonneg _)]
    ring
  let f := fun x => B * physicalOriginalTestMagnitude ν W x
  have hfi : Integrable f μ := hWi.const_mul B
  have hle (x : Complement K) : f x ≤ testNormSquare ν C x := by
    unfold f
    rw [hw, hs]
    by_cases hx : x ∈ S
    · have hb : B ≤ d x := hhigh x hx
      calc
        _ = (χ x ^ 2 * d x) * B := mul_comm _ _
        _ ≤ (χ x ^ 2 * d x) * d x :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg _) (hB.trans hb))
        _ = _ := by ring
    · simp [hzero x hx]
  have hrev : (∫ x, testNormSquare ν C x ∂μ) ≤ ∫ x, f x ∂μ := by
    unfold f
    rw [integral_const_mul]
    refine le_trans (integral_mono hCi (hPair W hW).1 ?_) ((le_abs_self _).trans (hPair W hW).2)
    intro x
    rw [← hCDens]
    exact the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square K ν C x
  have he : f =ᵐ[μ] testNormSquare ν C :=
    (integral_eq_iff_of_ae_le hfi hCi (Eventually.of_forall hle)).mp
      (le_antisymm (integral_mono hfi hCi hle) hrev)
  filter_upwards [he] with x hx
  intro h1
  change d x ≤ B
  change B * physicalOriginalTestMagnitude ν W x = testNormSquare ν C x at hx
  rw [hw, hs, h1, one_pow, one_mul, one_mul, sq] at hx
  by_contra! hlt
  exact (mul_lt_mul_of_pos_right hlt (hB.trans_lt hlt)).ne hx

theorem the_original_physical_lone_tests_bound_the_actual_smooth_gradient_pointwise :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (D : SmoothConnection K) (B : ℝ), 0 ≤ B →
      let μ := patchedConeMeasure K (ν : ℝ)
      (∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
        Integrable (tracePairingDensity ν D W) μ ∧
        |∫ y, tracePairingDensity ν D W y ∂μ| ≤ B * (∫ y, physicalOriginalTestMagnitude ν W y ∂μ)) →
      ∀ᵐ y ∂μ, physicalOriginalTestMagnitude ν D y ≤ B ∧ ‖formRows ν D y‖ ≤ 2 * B := by
  intro K ν hν D B hB μ hPair
  let : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  let : SigmaCompactSpace (Complement K) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C := CompactExhaustion.choice (Complement K)
  let d := physicalOriginalTestMagnitude ν D
  have hd : Continuous d := Real.continuous_sqrt.comp (physical_square_is_continuous ν hν D)
  have hlocal (n k : ℕ) : ∀ᵐ x ∂μ, x ∈ C n → B + 1 / ((k : ℝ) + 1) ≤ d x → d x ≤ B := by
    let E := C n ∩ {x | B + 1 / ((k : ℝ) + 1) ≤ d x}
    let S := C (n+1) ∩ {x | B ≤ d x}
    have hE : IsClosed E := (C.isCompact n).isClosed.inter (isClosed_le continuous_const hd)
    have hS : IsCompact S := (C.isCompact (n+1)).inter_right (isClosed_le continuous_const hd)
    have hsub : E ⊆ interior S := by
      unfold S
      rw [interior_inter]
      intro x hx
      refine ⟨C.subset_interior_succ n hx.1, ?_⟩
      have ht : B < d x := (lt_add_of_pos_right B (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).trans_le hx.2
      have hop : IsOpen {x | B < d x} := isOpen_lt continuous_const hd
      have hin : {x | B < d x} ⊆ {x | B ≤ d x} := by
        intro y hy
        change B < d y at hy
        change B ≤ d y
        exact hy.le
      exact interior_maximal hin hop ht
    obtain ⟨χ, hOne, hOff, hRange⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡 3) (n := (⊤ : ℕ∞)) hE hsub
    have hh := localized_bound ν hν D B hB hPair S hS (fun _ hx => hx.2)
      χ χ.contMDiff hOff (fun x => (hRange x).1)
    filter_upwards [hh] with x hx
    intro hxC hxD
    exact hx (hOne.self_of_nhdsSet x ⟨hxC, hxD⟩)
  have hall : ∀ᵐ x ∂μ, ∀ n k : ℕ, x ∈ C n → B + 1 / ((k : ℝ) + 1) ≤ d x → d x ≤ B :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hlocal n)
  filter_upwards [hall] with y hy
  have hdy : d y ≤ B := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := C.exists_mem y
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    exact hlt.not_ge (hy n k hn (by linarith))
  refine ⟨hdy, (rowBounds ν D y).1.trans ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ physicalOriginalTestMagnitude ν D y from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hdy (by norm_num)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise
