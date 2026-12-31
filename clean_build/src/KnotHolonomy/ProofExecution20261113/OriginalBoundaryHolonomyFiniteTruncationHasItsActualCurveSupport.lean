import KnotHolonomy.FullContracts20261013.CobordismPerturbationData

/-!
The original finite holonomy series depends only on its actual compact strand
union. Its genuine smooth gradient therefore has zero physical pairing
against compact tests that vanish on that union.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

open Set MeasureTheory Manifold
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The union of the original strands for exactly the generators with index below `n`. -/
def finiteCurveSupport {K : Representative} (P : WeightedFamily K) (n : ℕ) :
    Set (Complement K) :=
  ⋃ i : Fin n, ⋃ j : Fin (P.generator i).arity,
    (P.generator i).tori.q j '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)

/-- Compactness of the actual union and literal dependence on the selected strand tangents. -/
def FiniteCurveSupportAndHolonomy : Prop :=
  ∀ {K : Representative} (P : WeightedFamily K) (n : ℕ),
    IsCompact (finiteCurveSupport P n) ∧
    IsCompact ((fun p : Complement K => (p : S3)) '' finiteCurveSupport P n) ∧
    IsClosed ((fun p : Complement K => (p : S3)) '' finiteCurveSupport P n) ∧
    Disjoint ((fun p : Complement K => (p : S3)) '' finiteCurveSupport P n) (range K) ∧
    ∀ (A D : SmoothConnection K),
      (∀ (i : Fin n) (j : Fin (P.generator i).arity) (z : ℂ),
        ‖z‖ ≤ 1 → ∀ t : I,
        let γ := (P.generator i).tori.curve j z
        A.val (γ t) (realCurveTangent (𝓡 3) γ t) =
          D.val (γ t) (realCurveTangent (𝓡 3) γ t)) →
      ∀ i : Fin n,
        (∀ (j : Fin (P.generator i).arity) (z : ℂ) (hz : ‖z‖ ≤ 1),
          let Q := (P.generator i).tori
          let γ := Q.curve j z
          let hγ := Q.curve_smooth j z hz
          curveCoefficientPath (𝓡 3) A.val A.2.2 γ hγ =
              curveCoefficientPath (𝓡 3) D.val D.2.2 γ hγ ∧
            curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ =
              curveHolonomy (𝓡 3) D.val D.2.1 D.2.2 γ hγ) ∧
        intrinsicIntegrand (P.generator i) A = intrinsicIntegrand (P.generator i) D ∧
        intrinsicValue (P.generator i) A = intrinsicValue (P.generator i) D

/-- Exact truncation, invariance along the original affine line, and the original physical pairing. -/
def FiniteSeriesAndPairing : Prop :=
  ∀ {K : Representative} (P : WeightedFamily K) (n : ℕ) (π : Perturbation),
    (∀ i : ℕ, n ≤ i → π i = 0) →
    (∀ A : SmoothConnection K,
      seriesValue P π A = ∑ i ∈ Finset.range n, coefficient P π i *
        intrinsicValue (P.generator i) A) ∧
    ∀ (A B : SmoothConnection K),
      (∀ p ∈ finiteCurveSupport P n, ∀ u : TangentSpace (𝓡 3) p, B.val p u = 0) →
      (∀ t : ℝ, seriesValue P π (affineLine A B t) = seriesValue P π A) ∧
      ∀ {ν : ℕ} (V : SmoothGradientOutput ν P),
        HasCompactSupport (testNormSquare ν B) →
        (∫ p, tracePairingDensity ν (V.gradient π A) B p ∂patchedConeMeasure K (ν : ℝ)) = 0

def ExpectedWholeB2535 : Prop :=
  FiniteCurveSupportAndHolonomy ∧ FiniteSeriesAndPairing

private theorem finiteCurveSupport_isCompact {K : Representative}
    (P : WeightedFamily K) (n : ℕ) : IsCompact (finiteCurveSupport P n) := by
  unfold finiteCurveSupport
  apply isCompact_iUnion
  intro i
  apply isCompact_iUnion
  intro j
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).image_of_continuousOn
  rintro ⟨t, z⟩ hz
  have hnorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  exact ((P.generator i).tori.smooth_at j t z hnorm).continuousAt.continuousWithinAt

private theorem curve_mem_finiteCurveSupport {K : Representative}
    (P : WeightedFamily K) {n : ℕ} (i : Fin n) (j : Fin (P.generator i).arity)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (t : I) :
    (P.generator i).tori.curve j z t ∈ finiteCurveSupport P n := by
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
    ⟨j, ⟨(t, z), ⟨t.property, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩, rfl⟩⟩⟩

private theorem holonomy_of_eq_coefficientPath {C D : MatrixTimePath}
    (hC : ∀ t, C t ∈ su2) (hD : ∀ t, D t ∈ su2) (h : C = D) :
    nonflatMatrixHolonomy C hC = nonflatMatrixHolonomy D hD := by
  subst D
  rfl

private theorem intrinsicIntegrand_of_eq_holonomy {K : Representative}
    (P : IntrinsicGenerator K) (A D : SmoothConnection K)
    (hHolonomy : ∀ (j : Fin P.arity) (z : ℂ) (hz : ‖z‖ ≤ 1),
      let γ := P.tori.curve j z
      let hγ := P.tori.curve_smooth j z hz
      curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ =
        curveHolonomy (𝓡 3) D.val D.2.1 D.2.2 γ hγ) :
    intrinsicIntegrand P A = intrinsicIntegrand P D := by
  funext z
  classical
  by_cases hz : ‖z‖ ≤ 1
  · have hTuple : intrinsicHolonomyTuple P A z hz = intrinsicHolonomyTuple P D z hz :=
      funext (fun j => hHolonomy j z hz)
    simp only [intrinsicIntegrand, dite_eq_left hz, hTuple]
  · simp only [intrinsicIntegrand, dite_eq_right hz]

theorem finiteCurveSupportAndHolonomy : FiniteCurveSupportAndHolonomy := by
  intro K P n
  have hCompact := finiteCurveSupport_isCompact P n
  have hAmbient : IsCompact ((fun p : Complement K => (p : S3)) '' finiteCurveSupport P n) :=
    hCompact.image continuous_subtype_val
  refine ⟨hCompact, hAmbient, hAmbient.isClosed, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro p ⟨q, _, rfl⟩
    exact point_not_mem_image q
  intro A D hTangent i
  have hBoth (j : Fin (P.generator i).arity) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      let Q := (P.generator i).tori
      let γ := Q.curve j z
      let hγ := Q.curve_smooth j z hz
      curveCoefficientPath (𝓡 3) A.val A.2.2 γ hγ =
          curveCoefficientPath (𝓡 3) D.val D.2.2 γ hγ ∧
        curveHolonomy (𝓡 3) A.val A.2.1 A.2.2 γ hγ =
          curveHolonomy (𝓡 3) D.val D.2.1 D.2.2 γ hγ := by
    dsimp only
    have hPath : curveCoefficientPath (𝓡 3) A.val A.2.2
        ((P.generator i).tori.curve j z) ((P.generator i).tori.curve_smooth j z hz) =
        curveCoefficientPath (𝓡 3) D.val D.2.2
          ((P.generator i).tori.curve j z) ((P.generator i).tori.curve_smooth j z hz) :=
      ContinuousMap.ext (hTangent i j z hz)
    exact ⟨hPath, holonomy_of_eq_coefficientPath _ _ hPath⟩
  have hIntegrand : intrinsicIntegrand (P.generator i) A = intrinsicIntegrand (P.generator i) D :=
    intrinsicIntegrand_of_eq_holonomy (P.generator i) A D (fun j z hz => (hBoth j z hz).2)
  exact ⟨hBoth, hIntegrand, by simp only [intrinsicValue, hIntegrand]⟩

private theorem seriesValue_eq_finite_sum {K : Representative}
    (P : WeightedFamily K) (n : ℕ) (π : Perturbation)
    (hπ : ∀ i : ℕ, n ≤ i → π i = 0) (A : SmoothConnection K) :
    seriesValue P π A = ∑ i ∈ Finset.range n, coefficient P π i *
        intrinsicValue (P.generator i) A := by
  unfold seriesValue
  apply tsum_eq_sum
  intro i hi
  have hi' : n ≤ i := Nat.le_of_not_gt (fun hlt => hi (Finset.mem_range.mpr hlt))
  simp only [seriesTerm, coefficient, hπ i hi', zero_div, zero_mul]

private theorem affineLine_eval_of_vanishing {K : Representative} (A B : SmoothConnection K)
    (t : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) (hB : B.val p u = 0) :
    (affineLine A B t).val p u = A.val p u := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => B.val) (fun _ => t) p u = _
  simp only [affineTangentForm_apply, Fin.sum_univ_one, hB, smul_zero, add_zero]

theorem finiteSeriesAndPairing : FiniteSeriesAndPairing := by
  intro K P n π hπ
  refine ⟨seriesValue_eq_finite_sum P n π hπ, ?_⟩
  intro A B hB
  have hLine (t : ℝ) : seriesValue P π (affineLine A B t) = seriesValue P π A := by
    have hTangent (i : Fin n) (j : Fin (P.generator i).arity)
        (z : ℂ) (hz : ‖z‖ ≤ 1) (s : I) :
        let γ := (P.generator i).tori.curve j z
        (affineLine A B t).val (γ s) (realCurveTangent (𝓡 3) γ s) =
          A.val (γ s) (realCurveTangent (𝓡 3) γ s) :=
      affineLine_eval_of_vanishing A B t _ _
        (hB _ (curve_mem_finiteCurveSupport P i j z hz s) _)
    have hValues := (finiteCurveSupportAndHolonomy P n).2.2.2.2
      (affineLine A B t) A hTangent
    rw [seriesValue_eq_finite_sum P n π hπ (affineLine A B t),
      seriesValue_eq_finite_sum P n π hπ A]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun x => coefficient P π i * x)
      (hValues ⟨i, Finset.mem_range.mp hi⟩).2.2
  refine ⟨hLine, ?_⟩
  intro ν V hCompactTest
  have hDerivative := V.derivative π A B hCompactTest
  have hFunction : (fun t : ℝ => seriesValue P π (affineLine A B t)) =
      fun _ : ℝ => seriesValue P π A := funext hLine
  rw [hFunction] at hDerivative
  exact hDerivative.unique (hasDerivAt_const (0 : ℝ) (seriesValue P π A))

theorem actualFiniteTruncationHasItsCurveSupport : ExpectedWholeB2535 :=
  ⟨finiteCurveSupportAndHolonomy, finiteSeriesAndPairing⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
