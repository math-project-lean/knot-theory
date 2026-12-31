import KnotHolonomy.ProofExecution20261113.OriginalOneIntrinsicTorusReadsEverySignedPreferredClockOnTheDisk

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 750000
set_option maxRecDepth 12000

open Set Function Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Analysis.SU2BoundaryAngular
  (boundaryTransport boundaryTransportMatrix boundaryTransportMatrix_zero
    transportPhase hasDerivAt_boundaryTransportMatrix)
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections SphereIntegration
open ReferenceConnection FlatCorrespondence SingularAnalysis.FixedCone
open HolonomyPerturbation SingularAnalysis.NormalCone
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
open OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
open OriginalOneIntrinsicTorusReadsEverySignedPreferredClockOnTheDisk
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePreferredDiskReadsTheCosineOfEveryActualCentralPeriod

local notation "Hcartan" => KnotHolonomy.Analysis.SU2AngularConnection.H

/-- The coefficient can vary with time. Its direction in the Lie algebra
is fixed. The sign comes from the negative connection transport equation. -/
private def signedPhase (c : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..s, c t)

private theorem signedPhase_initial (c : ℝ → ℝ) :
    signedPhase c 0 = 0 := by
  rw [signedPhase, intervalIntegral.integral_same, neg_zero]

private theorem signedPhase_derivative (c : ℝ → ℝ) (hc : Continuous c) (s : ℝ) :
    HasDerivAt (signedPhase c) (-c s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact h.neg

/-- Work with the full two by two matrix until the endpoint is identified. -/
private def diagonalSolution (c : ℝ → ℝ) (s : ℝ) : Matrix2 :=
  boundaryTransportMatrix 1 (signedPhase c s)

private theorem diagonal_initial (c : ℝ → ℝ) :
    diagonalSolution c 0 = 1 := by
  rw [diagonalSolution, signedPhase_initial, boundaryTransportMatrix_zero]

private theorem diagonal_derivative (c : ℝ → ℝ) (hc : Continuous c) (s : ℝ) :
    HasDerivAt (diagonalSolution c)
      (-((c s • Hcartan) * diagonalSolution c s)) s := by
  have hd := (hasDerivAt_boundaryTransportMatrix 1 (signedPhase c s)).scomp s
    (signedPhase_derivative c hc s)
  rw [one_smul, neg_smul] at hd
  rw [Matrix.smul_mul]
  exact hd

/-- On the closed interval, including both endpoints, the extension of
the compact coefficient uses precisely the original time. -/
private theorem extended_coefficient (B : MatrixTimePath) (c : ℝ → ℝ)
    (he : ∀ t, B t = c t • Hcartan)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    matrixTimeExtend B s = c s • Hcartan := by
  simp only [matrixTimeExtend, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one hs]
  exact he ⟨s, hs⟩

private theorem diagonal_on_interval (B : MatrixTimePath) (c : ℝ → ℝ)
    (hc : Continuous c) (he : ∀ t, B t = c t • Hcartan)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (diagonalSolution c)
      (-(matrixTimeExtend B s * diagonalSolution c s)) (Icc (0 : ℝ) 1) s := by
  rw [extended_coefficient B c he s hs]
  exact (diagonal_derivative c hc s).hasDerivWithinAt

private theorem diagonal_endpoint (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    (c : ℝ → ℝ) (hc : Continuous c) (he : ∀ t, B t = c t • Hcartan) :
    nonflatMatrixHolonomy B hB =
      boundaryTransport 1 (-(∫ s in (0 : ℝ)..1, c s)) := by
  have h := nonflatMatrixTransport_unique B hB (diagonalSolution c)
    (diagonal_initial c) (diagonal_on_interval B c hc he) (t := 1) (by norm_num)
  apply Subtype.ext
  change nonflatMatrixTransport B hB 1 = diagonalSolution c 1
  exact h.symm

/-- Recover the coefficient from the upper entry. This allows continuity
to follow directly from the smooth connection and the actual smooth curve,
even if the given circle covector has no separate smoothness proof. -/
private theorem imaginary_entry (u : ℝ) :
    ((u • Hcartan) 0 0).im = u := by
  change (u • Complex.I).im = u
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]

private def readCoefficient (C : ℝ → Matrix2) (s : ℝ) : ℝ :=
  (C s 0 0).im

private theorem readCoefficient_continuous (C : ℝ → Matrix2) (hC : Continuous C) :
    Continuous (readCoefficient C) :=
  Complex.continuous_im.comp (hC.matrix_elem 0 0)

private theorem recover_matrix (C : ℝ → Matrix2)
    (hC : ∀ s : ℝ, ∃ u : ℝ, C s = u • Hcartan) (s : ℝ) :
    C s = readCoefficient C s • Hcartan := by
  obtain ⟨u, hu⟩ := hC s
  rw [readCoefficient, hu, imaginary_entry]

/-- This comparison uses exactly the curve and regularity proof in the
slot, with the original (possibly nonflat) connection. -/
private theorem actual_curve_endpoint (K : Representative) (A : SmoothConnection K)
    (γ : ℝ → Complement K) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hc : ∀ s : ℝ, ∃ u : ℝ, curveCoefficient (𝓡 3) A.val γ s = u • Hcartan)
    (P : ℝ)
    (hp : (∫ s in (0 : ℝ)..1, (curveCoefficient (𝓡 3) A.val γ s 0 0).im) = P) :
    curveHolonomy (𝓡 3) A.val A.property.1 A.property.2 γ hγ =
      boundaryTransport 1 (-P) := by
  let C := curveCoefficient (𝓡 3) A.val γ
  let B := curveCoefficientPath (𝓡 3) A.val A.property.2 γ hγ
  have hB : ∀ t, B t ∈ su2 :=
    fun t => A.property.1 (γ t) (realCurveTangent (𝓡 3) γ t)
  have hC : Continuous C :=
    (curveCoefficient_contDiff (𝓡 3) A.val A.property.2 γ hγ).continuous
  have he : ∀ t, B t = readCoefficient C t • Hcartan :=
    fun t => recover_matrix C hc t
  have h := diagonal_endpoint B hB (readCoefficient C)
    (readCoefficient_continuous C hC) he
  have hint : (∫ s in (0 : ℝ)..1, readCoefficient C s) = P := hp
  rw [hint] at h
  exact h

private theorem upper_phase (s : ℝ) :
    transportPhase 1 s = (s : ℂ) * Complex.I := by
  rw [transportPhase, Complex.ofReal_one, mul_one, mul_comm]

private theorem lower_phase (s : ℝ) :
    -transportPhase 1 s = ((-s : ℝ) : ℂ) * Complex.I := by
  rw [upper_phase, Complex.ofReal_neg, neg_mul]

private theorem diagonal_trace (s : ℝ) :
    (Matrix.trace (boundaryTransport 1 s : Matrix2)).re = 2 * Real.cos s := by
  rw [Matrix.trace_fin_two]
  change (Complex.exp (transportPhase 1 s) + Complex.exp (-transportPhase 1 s)).re = _
  rw [Complex.add_re, lower_phase, upper_phase, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, two_mul]

private theorem actual_slot (K : Representative) (G : IntrinsicGenerator K)
    (i : Fin G.arity)
    (hscalar : ∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re)
    (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hc : ∀ s : ℝ, ∃ u : ℝ,
      curveCoefficient (𝓡 3) A.val (G.tori.curve i z) s = u • Hcartan)
    (P : ℝ)
    (hp : (∫ s in (0 : ℝ)..1,
      (curveCoefficient (𝓡 3) A.val (G.tori.curve i z) s 0 0).im) = P) :
    let U := intrinsicHolonomyTuple G A z hz
    U i = boundaryTransport 1 (-P) ∧
    (Matrix.trace (U i : Matrix2)).re = 2 * Real.cos P ∧
    G.class_function.scalar U = 2 * Real.cos P := by
  intro U
  have hU : U i = boundaryTransport 1 (-P) :=
    actual_curve_endpoint K A (G.tori.curve i z) (G.tori.curve_smooth i z hz) hc P hp
  have ht : (Matrix.trace (U i : Matrix2)).re = 2 * Real.cos P := by
    rw [hU, diagonal_trace, Real.cos_neg]
  exact ⟨hU, ht, (hscalar U).trans ht⟩

/-- One disk and one clock serve every smooth connection in the given
normal form. The trace uses the unmodified central real period. The
endpoint before taking the trace retains the transport sign. -/
theorem one_preferred_disk_reads_the_cosine_of_every_actual_central_period :
  ∀ (K : Representative) (k : ℤ) (ε : ℝ), 0 < ε →
  ∃ (a : ℝ) (T : IntrinsicTori K 1),
    let G := traceDiskTorus T actualConstantNormalizedDiskForm
    let i : Fin G.arity := (0 : Fin 1)
    T.eta = 1 ∧
    G.tori.curve i 0 = outwardClock K k a ∧
    outwardClockRadius K a < ε ∧
    outwardClockRadius K (a + 1) < ε ∧
    (∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re) ∧
    ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
      0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) < ε ∧
      ∀ (A : SmoothConnection K) (outFreq R : ℝ) (b : CircleForm),
        ε ≤ R → NativeCollarNormalForm K A.val outFreq b R →
        let P := outwardRealPeriod K k a A.val
        let U := intrinsicHolonomyTuple G A z hz
        U i = boundaryTransport 1 (-P) ∧
        (Matrix.trace (U i : Matrix2)).re = 2 * Real.cos P ∧
        G.class_function.scalar U = 2 * Real.cos P := by
  intro K k ε hε
  obtain ⟨a, T, hT⟩ :=
    one_intrinsic_torus_reads_every_signed_preferred_clock_on_the_disk K k ε hε
  refine ⟨a, T, ?_⟩
  intro G i
  obtain ⟨hη, hclock, ha, ha₁, hscalar, hdisk⟩ := hT
  refine ⟨hη, hclock, ha, ha₁, hscalar, ?_⟩
  intro z hz
  obtain ⟨_, hr, hr₁, _, hread, _⟩ := hdisk z hz
  refine ⟨hr, hr₁.trans_lt ha₁, ?_⟩
  intro A outFreq R b hR hnf P U
  obtain ⟨hmat, _, hp⟩ := hread A.val outFreq R b hR hnf
  have hline : ∀ s : ℝ, ∃ u : ℝ,
      curveCoefficient (𝓡 3) A.val (G.tori.curve i z) s = u • Hcartan := by
    intro s
    exact ⟨_, hmat s⟩
  exact actual_slot K G i hscalar A z hz hline P hp

private theorem checkedExpected :
  ∀ (K : Representative) (k : ℤ) (ε : ℝ), 0 < ε →
  ∃ (a : ℝ) (T : IntrinsicTori K 1),
    let G := traceDiskTorus T actualConstantNormalizedDiskForm
    let i : Fin G.arity := (0 : Fin 1)
    T.eta = 1 ∧
    G.tori.curve i 0 = outwardClock K k a ∧
    outwardClockRadius K a < ε ∧
    outwardClockRadius K (a + 1) < ε ∧
    (∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re) ∧
    ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
      0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) < ε ∧
      ∀ (A : SmoothConnection K) (outFreq R : ℝ) (b : CircleForm),
        ε ≤ R → NativeCollarNormalForm K A.val outFreq b R →
        let P := outwardRealPeriod K k a A.val
        let U := intrinsicHolonomyTuple G A z hz
        U i = boundaryTransport 1 (-P) ∧
        (Matrix.trace (U i : Matrix2)).re = 2 * Real.cos P ∧
        G.class_function.scalar U = 2 * Real.cos P := one_preferred_disk_reads_the_cosine_of_every_actual_central_period

end KnotHolonomy.ProofExecution20261113.OriginalOnePreferredDiskReadsTheCosineOfEveryActualCentralPeriod
