import KnotHolonomy.ProofExecution20261113.OriginalOnePreferredDiskReadsTheCosineOfEveryActualCentralPeriod
import KnotHolonomy.ProofExecution20261113.OriginalThePreferredTraceHasAStrictPositiveClassGap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 28400000
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000

open Set Function Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open DoubleTwistCanonicalPeripheral
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Analysis.SU2BoundaryAngular
  (boundaryTransport boundaryTransportMatrix boundaryTransportMatrix_zero)
open KnotHolonomy.Dots.Development
open BoundaryTransport SingularAnalysis.FixedCone
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofExecution20261021
open SourceOriginalCollarGaugeNormalization SourceOriginalRepresentationComparison
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
open OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
open OriginalThePreferredTraceHasAStrictPositiveClassGap
open OriginalOnePreferredDiskReadsTheCosineOfEveryActualCentralPeriod
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualFlatClassesAreSeparatedOnEveryFiberOfOneDisk

/-- The radius in the native pullback equations is the same for the two
forms. The residue has precisely the frequency of the spectral point. -/
private theorem physical_collar_equations
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let bR := sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
    let bF := sourceBeta m hm x.val
      (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))
    ∀ R F : FlatConnection K,
      R.val.val = (referenceB m hm x.val).form →
      F.val.val = (residueB m hm (oldResidue m x)).form →
      NativeCollarNormalForm K R.val.val x.val bR (r0 m hm) ∧
      NativeCollarNormalForm K F.val.val x.val bF (r0 m hm) := by
  intro K bR bF R F hR hF
  constructor
  · rw [hR]
    exact reference_collar m hm x.val
  · rw [hF]
    exact residue_collar m hm (oldResidue m x)

/-- Only the form is an argument of the period. This transfers it to a
second actual connection without choosing a path or comparing frames. -/
private theorem transfer_period (K : Representative) (k : ℤ) (a : ℝ)
    (A B : FlatConnection K) (h : A.val.val = B.val.val) (s : ℝ)
    (hs : outwardRealPeriod K k a B.val.val = s) :
    outwardRealPeriod K k a A.val.val = s := by
  rw [h]
  exact hs

/-- Retain the same epsilon and the two signed periods supplied at the
spectral point. The witnesses used to compute the periods are local to
this step. The result is uniform in the two physical representatives. -/
private theorem actual_small_periods
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m)
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (hcompat : (ν : ℝ) * x.val = (ell : ℝ)) :
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let k := -(correctionInteger m)
    let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
    let Δ := 2 - 2 * Real.cos β
    β ∈ Ioo (-Real.pi) 0 ∧ 0 < Δ ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r0 m hm ∧
      ∀ a : ℝ, outwardClockRadius K a < ε →
      ∀ R F : FlatConnection K,
        R.val.val = (referenceB m hm x.val).form →
        F.val.val = (residueB m hm (oldResidue m x)).form →
        outwardRealPeriod K k a R.val.val = 0 ∧
        outwardRealPeriod K k a F.val.val = -β := by
  intro K k β Δ
  obtain ⟨_, hβ, hΔ, R₀, F₀, ε, hR₀, hF₀, _, _, _, _, hε, hεr, hclock, _⟩ :=
    the_preferred_trace_has_a_strict_positive_class_gap m hm x hx ν ell hν hcompat
  refine ⟨hβ, hΔ, ε, hε, hεr, ?_⟩
  intro a ha R F hR hF
  obtain ⟨hP, hQ, _⟩ := hclock a ha
  have er : R.val.val = R₀.val.val := hR.trans hR₀.symm
  have ef : F.val.val = F₀.val.val := hF.trans hF₀.symm
  exact ⟨transfer_period K k a R R₀ er 0 hP, transfer_period K k a F F₀ ef (-β) hQ⟩

private theorem diagonal_zero :
    boundaryTransport 1 0 = (1 : SU2) := by
  apply Subtype.ext
  change boundaryTransportMatrix 1 0 = 1
  exact boundaryTransportMatrix_zero 1

/-- The upper and lower entries use opposite phases. The second real
period is negative beta, so the actual transport uses positive beta. -/
private theorem reference_endpoint (U : SU2) (P : ℝ)
    (hp : P = 0)
    (hu : U = boundaryTransport 1 (-P))
    (ht : (Matrix.trace (U : Matrix2)).re = 2 * Real.cos P) :
    U = 1 ∧ (Matrix.trace (U : Matrix2)).re = 2 := by
  constructor
  · rw [hu, hp, neg_zero, diagonal_zero]
  · rw [ht, hp, Real.cos_zero, mul_one]

private theorem residue_endpoint (V : SU2) (Q β : ℝ)
    (hq : Q = -β)
    (hv : V = boundaryTransport 1 (-Q))
    (ht : (Matrix.trace (V : Matrix2)).re = 2 * Real.cos Q) :
    V = boundaryTransport 1 β ∧
    (Matrix.trace (V : Matrix2)).re = 2 * Real.cos β := by
  constructor
  · rw [hv, hq, neg_neg]
  · rw [ht, hq, Real.cos_neg]

private theorem real_trace_conjugate (q U : SU2) :
    (Matrix.trace ((q * U * q⁻¹ : SU2) : Matrix2)).re =
      (Matrix.trace (U : Matrix2)).re := by
  apply congrArg Complex.re
  change (((q * U : SU2) : Matrix2) * ((q⁻¹ : SU2) : Matrix2)).trace = _
  rw [Matrix.trace_mul_comm]
  change ((q⁻¹ * (q * U) : SU2) : Matrix2).trace = _
  rw [inv_mul_cancel_left]

/-- Conjugate independently. Strict positivity rules out even equality
of the two matrices after arbitrary changes of frame at this point. -/
private theorem separation_in_frames (U V : SU2) (β : ℝ)
    (hΔ : 0 < 2 - 2 * Real.cos β)
    (hU : (Matrix.trace (U : Matrix2)).re = 2)
    (hV : (Matrix.trace (V : Matrix2)).re = 2 * Real.cos β) :
    let Δ := 2 - 2 * Real.cos β
    ∀ q p : SU2,
      let u := q * U * q⁻¹
      let v := p * V * p⁻¹
      (Matrix.trace (u : Matrix2)).re = 2 ∧
      (Matrix.trace (v : Matrix2)).re = 2 * Real.cos β ∧
      (Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re = Δ ∧
      |(Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re| = Δ ∧
      u ≠ v := by
  intro Δ q p u v
  have hu : (Matrix.trace (u : Matrix2)).re = 2 :=
    (real_trace_conjugate q U).trans hU
  have hv : (Matrix.trace (v : Matrix2)).re = 2 * Real.cos β :=
    (real_trace_conjugate p V).trans hV
  have hd : (Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re = Δ :=
    congrArg₂ (fun s t : ℝ => s - t) hu hv
  refine ⟨hu, hv, hd, ?_, ?_⟩
  · rw [hd]
    exact abs_of_pos hΔ
  · intro he
    have hzero : (0 : ℝ) = Δ := by
      rw [he, sub_self] at hd
      exact hd
    exact (ne_of_gt hΔ) hzero.symm

/-- The data of the trace generator evaluate the same two class functions
on the tuples taken at a single common z. -/
private theorem generator_difference (K : Representative) (G : IntrinsicGenerator K)
    (i : Fin G.arity)
    (hscalar : ∀ W : Fin G.arity → SU2,
      G.class_function.scalar W = (Matrix.trace (W i : Matrix2)).re)
    (U V : Fin G.arity → SU2) (β : ℝ)
    (hu : (Matrix.trace (U i : Matrix2)).re = 2)
    (hv : (Matrix.trace (V i : Matrix2)).re = 2 * Real.cos β) :
    G.class_function.scalar U - G.class_function.scalar V = 2 - 2 * Real.cos β := by
  rw [hscalar U, hscalar V, hu, hv]

/-- Choose the radius and disk before either physical pair or either
frame. Their only identifying data are the two original form equations.
The trace gap holds pointwise, also on the boundary of the disk. -/
theorem the_two_actual_flat_classes_are_separated_on_every_fiber_of_one_disk :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let k := -(correctionInteger m)
  let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
  let Δ := 2 - 2 * Real.cos β
  β ∈ Ioo (-Real.pi) 0 ∧ 0 < Δ ∧
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ r0 m hm ∧
  ∃ (a : ℝ) (T : IntrinsicTori K 1),
    let G := traceDiskTorus T actualConstantNormalizedDiskForm
    let i : Fin G.arity := (0 : Fin 1)
    T.eta = 1 ∧
    G.tori.curve i 0 = outwardClock K k a ∧
    outwardClockRadius K a < ε ∧
    outwardClockRadius K (a + 1) < ε ∧
    (∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re) ∧
    ∀ R F : FlatConnection K,
      R.val.val = (referenceB m hm x.val).form →
      F.val.val = (residueB m hm (oldResidue m x)).form →
      outwardRealPeriod K k a R.val.val = 0 ∧
      outwardRealPeriod K k a F.val.val = -β ∧
      ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
        let U := intrinsicHolonomyTuple G R.val z hz
        let V := intrinsicHolonomyTuple G F.val z hz
        0 < outwardClockRadius K (a + z.re) ∧
        outwardClockRadius K (a + z.re) < ε ∧
        U i = 1 ∧ V i = boundaryTransport 1 β ∧
        (Matrix.trace (U i : Matrix2)).re = 2 ∧
        (Matrix.trace (V i : Matrix2)).re = 2 * Real.cos β ∧
        G.class_function.scalar U - G.class_function.scalar V = Δ ∧
        ∀ q p : SU2,
          let u := q * U i * q⁻¹
          let v := p * V i * p⁻¹
          (Matrix.trace (u : Matrix2)).re = 2 ∧
          (Matrix.trace (v : Matrix2)).re = 2 * Real.cos β ∧
          (Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re = Δ ∧
          |(Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re| = Δ ∧
          u ≠ v := by
  intro m hm x hx ν ell hν hcompat K k β Δ
  obtain ⟨hβ, hΔ, ε, hε, hεr, hperiod⟩ :=
    actual_small_periods m hm x hx ν ell hν hcompat
  obtain ⟨a, T, hT⟩ :=
    one_preferred_disk_reads_the_cosine_of_every_actual_central_period K k ε hε
  refine ⟨hβ, hΔ, ε, hε, hεr, a, T, ?_⟩
  intro G i
  obtain ⟨hη, hclock, ha, ha₁, hscalar, hdisk⟩ := hT
  refine ⟨hη, hclock, ha, ha₁, hscalar, ?_⟩
  intro R F hR hF
  obtain ⟨hP, hQ⟩ := hperiod a ha R F hR hF
  obtain ⟨hRc, hFc⟩ := physical_collar_equations m hm x R F hR hF
  refine ⟨hP, hQ, ?_⟩
  intro z hz U V
  obtain ⟨hr, hrε, hslot⟩ := hdisk z hz
  obtain ⟨hu, htu, _⟩ := hslot R.val x.val (r0 m hm) _ hεr hRc
  obtain ⟨hv, htv, _⟩ := hslot F.val x.val (r0 m hm) _ hεr hFc
  obtain ⟨hu₀, hru⟩ :=
    reference_endpoint (U i) (outwardRealPeriod K k a R.val.val) hP hu htu
  obtain ⟨hvβ, hrv⟩ :=
    residue_endpoint (V i) (outwardRealPeriod K k a F.val.val) β hQ hv htv
  exact ⟨hr, hrε, hu₀, hvβ, hru, hrv,
    generator_difference K G i hscalar U V β hru hrv,
    separation_in_frames (U i) (V i) β hΔ hru hrv⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let k := -(correctionInteger m)
  let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
  let Δ := 2 - 2 * Real.cos β
  β ∈ Ioo (-Real.pi) 0 ∧ 0 < Δ ∧
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ r0 m hm ∧
  ∃ (a : ℝ) (T : IntrinsicTori K 1),
    let G := traceDiskTorus T actualConstantNormalizedDiskForm
    let i : Fin G.arity := (0 : Fin 1)
    T.eta = 1 ∧
    G.tori.curve i 0 = outwardClock K k a ∧
    outwardClockRadius K a < ε ∧
    outwardClockRadius K (a + 1) < ε ∧
    (∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re) ∧
    ∀ R F : FlatConnection K,
      R.val.val = (referenceB m hm x.val).form →
      F.val.val = (residueB m hm (oldResidue m x)).form →
      outwardRealPeriod K k a R.val.val = 0 ∧
      outwardRealPeriod K k a F.val.val = -β ∧
      ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
        let U := intrinsicHolonomyTuple G R.val z hz
        let V := intrinsicHolonomyTuple G F.val z hz
        0 < outwardClockRadius K (a + z.re) ∧
        outwardClockRadius K (a + z.re) < ε ∧
        U i = 1 ∧ V i = boundaryTransport 1 β ∧
        (Matrix.trace (U i : Matrix2)).re = 2 ∧
        (Matrix.trace (V i : Matrix2)).re = 2 * Real.cos β ∧
        G.class_function.scalar U - G.class_function.scalar V = Δ ∧
        ∀ q p : SU2,
          let u := q * U i * q⁻¹
          let v := p * V i * p⁻¹
          (Matrix.trace (u : Matrix2)).re = 2 ∧
          (Matrix.trace (v : Matrix2)).re = 2 * Real.cos β ∧
          (Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re = Δ ∧
          |(Matrix.trace (u : Matrix2)).re - (Matrix.trace (v : Matrix2)).re| = Δ ∧
          u ≠ v := the_two_actual_flat_classes_are_separated_on_every_fiber_of_one_disk

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualFlatClassesAreSeparatedOnEveryFiberOfOneDisk
