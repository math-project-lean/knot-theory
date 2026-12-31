import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

/-!
The unchanged countable holonomy series can only see strands with nonzero
coordinates. Its original physical gradient is localized to the closure
of those exact strands in the knot complement.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open Set Function MeasureTheory Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators unitInterval Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The literal compact-time image of each original strand of index `i`. -/
def curveSupportOfIndex {K : Representative} (P : WeightedFamily K) (i : ℕ) :
    Set (Complement K) :=
  ⋃ j : Fin (P.generator i).arity,
    (P.generator i).tori.q j '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)

/-- The union of the original strands selected by the actual coefficient vector. -/
def activeCurveSupport {K : Representative} (P : WeightedFamily K) (pi : Perturbation) :
    Set (Complement K) :=
  ⋃ i : ℕ, ⋃ (_ : pi i ≠ 0), curveSupportOfIndex P i

def ExpectedWholeB2539 : Prop :=
  (∀ {K : Representative} (P : WeightedFamily K) (pi : Perturbation)
      (A B : SmoothConnection K),
    (∀ p ∈ activeCurveSupport P pi, ∀ u : TangentSpace (𝓡 3) p, B.val p u = 0) →
    (∀ t : ℝ, seriesValue P pi (affineLine A B t) = seriesValue P pi A) ∧
    ∀ {ν : ℕ} (V : SmoothGradientOutput ν P), HasCompactSupport (testNormSquare ν B) →
      (∫ p, tracePairingDensity ν (V.gradient pi A) B p ∂patchedConeMeasure K (ν : ℝ)) = 0) ∧
  (∀ {K : Representative} (P : WeightedFamily K) (pi : Perturbation) {ν : ℕ},
    (ν : ℝ) ≠ 0 → ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K),
    let G := V.gradient pi A
    let S := closure (activeCurveSupport P pi)
    (∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0) ∧
    closure {p : Complement K | ∃ u : TangentSpace (𝓡 3) p, G.val p u ≠ 0} ⊆ S ∧
    ∀ (O : Set S3), IsOpen O →
      Disjoint O (closure ((fun p : Complement K => (p : S3)) '' activeCurveSupport P pi)) →
      ∀ (p : Complement K), (p : S3) ∈ O → ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0) ∧
  (∀ {K : Representative} (D : Data K) {ν : ℕ}, (ν : ℝ) ≠ 0 →
    ∀ (V : ∀ side, SmoothGradientOutput ν (D.family side)) (side : Bool) (r : ℝ)
      (A : SmoothConnection (ASDGeometry.endKnot (K := K) side))
      (p : Complement (ASDGeometry.endKnot (K := K) side)) (u : TangentSpace (𝓡 3) p),
      (D.cutoff side r = 0 ∨ p ∉ closure (activeCurveSupport (D.family side) (D.fixed side))) →
      (D.bump side r = 0 ∨ p ∉ closure (activeCurveSupport (D.family side) (D.transition side))) →
      D.normalizedGradient ν V side r A p u = 0)

private def atomFamily {K : Representative} (P : WeightedFamily K) (i : ℕ) : WeightedFamily K :=
  ⟨fun _ => P.generator i, fun _ => P.weight i, fun _ => P.weight_pos i⟩

private theorem curvePoint_mem_curveSupportOfIndex {K : Representative}
    (P : WeightedFamily K) (i : ℕ) (j : Fin (P.generator i).arity)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (s : I) :
    (P.generator i).tori.curve j z s ∈ curveSupportOfIndex P i := by
  exact mem_iUnion.mpr ⟨j, ⟨(s, z),
    ⟨s.property, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩, rfl⟩⟩

private theorem affine_eval_of_zero {K : Representative} (A B : SmoothConnection K)
    (t : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) (hB : B.val p u = 0) :
    (affineLine A B t).val p u = A.val p u := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => B.val) (fun _ => t) p u = _
  simp only [affineTangentForm_apply, Fin.sum_univ_one, hB, smul_zero, add_zero]

private theorem intrinsicValue_eq_of_zero_on_atom {K : Representative}
    (P : WeightedFamily K) (i : ℕ) (A B : SmoothConnection K) (t : ℝ)
    (hB : ∀ p ∈ curveSupportOfIndex P i, ∀ u : TangentSpace (𝓡 3) p, B.val p u = 0) :
    intrinsicValue (P.generator i) (affineLine A B t) = intrinsicValue (P.generator i) A := by
  have hValue := (finiteCurveSupportAndHolonomy (atomFamily P i) 1).2.2.2.2
    (affineLine A B t) A (by
      intro k j z hz s
      exact affine_eval_of_zero A B t _ _
        (hB _ (curvePoint_mem_curveSupportOfIndex P i j z hz s) _))
  exact (hValue 0).2.2

private theorem seriesValue_eq_of_zero_on_activeCurves {K : Representative}
    (P : WeightedFamily K) (pi : Perturbation) (A B : SmoothConnection K)
    (hB : ∀ p ∈ activeCurveSupport P pi, ∀ u : TangentSpace (𝓡 3) p, B.val p u = 0)
    (t : ℝ) : seriesValue P pi (affineLine A B t) = seriesValue P pi A := by
  unfold seriesValue
  apply tsum_congr
  intro i
  by_cases hi : pi i = 0
  · simp only [seriesTerm, coefficient, hi, zero_div, zero_mul]
  · exact congrArg (fun x => coefficient P pi i * x)
      (intrinsicValue_eq_of_zero_on_atom P i A B t
        (fun p hp u => hB p (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hp⟩⟩) u))

private theorem tracePairing_eq_zero_of_zero_on_activeCurves {K : Representative}
    (P : WeightedFamily K) (pi : Perturbation) (A B : SmoothConnection K)
    (hB : ∀ p ∈ activeCurveSupport P pi, ∀ u : TangentSpace (𝓡 3) p, B.val p u = 0)
    {ν : ℕ} (V : SmoothGradientOutput ν P) (hCompact : HasCompactSupport (testNormSquare ν B)) :
    (∫ p, tracePairingDensity ν (V.gradient pi A) B p ∂patchedConeMeasure K (ν : ℝ)) = 0 := by
  have hDerivative := V.derivative pi A B hCompact
  have hFunction : (fun t : ℝ => seriesValue P pi (affineLine A B t)) =
      fun _ : ℝ => seriesValue P pi A := funext (seriesValue_eq_of_zero_on_activeCurves P pi A B hB)
  rw [hFunction] at hDerivative
  exact hDerivative.unique (hasDerivAt_const (0 : ℝ) (seriesValue P pi A))

private theorem eval_eq_zero_of_testNormSquare_zero {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K) (p : Complement K)
    (hZero : testNormSquare ν B p = 0) (u : TangentSpace (𝓡 3) p) :
    B.val p u = 0 := by
  unfold testNormSquare at hZero
  have hFrame (i : Fin 3) : B.val p (patchedConeFrame K (ν : ℝ) 1 p i) = 0 := by
    apply norm_eq_zero.mp
    have hle : ‖B.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ^ 2 ≤
        ∑ j : Fin 3, ‖B.val p (patchedConeFrame K (ν : ℝ) 1 p j)‖ ^ 2 := by
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j _
      exact sq_nonneg _
    rw [hZero] at hle
    by_contra hne
    exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)
  rw [← patchedConeFrame_reconstruct K hν 1 p u, patchedConeFrameMap_apply, map_sum]
  simp only [map_smul, hFrame, smul_zero, Finset.sum_const_zero]

private theorem gradient_eq_zero_off_closed_activeCurves {K : Representative}
    (P : WeightedFamily K) (pi : Perturbation) {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (V : SmoothGradientOutput ν P) (A : SmoothConnection K) :
    ∀ p ∉ closure (activeCurveSupport P pi), ∀ u : TangentSpace (𝓡 3) p,
      (V.gradient pi A).val p u = 0 := by
  apply smoothForm_eval_zero_of_compact_tracePairings hν (V.gradient pi A)
    (closure (activeCurveSupport P pi))ᶜ isClosed_closure.isOpen_compl
  intro B hCompact hSupport
  apply tracePairing_eq_zero_of_zero_on_activeCurves P pi A B _ V hCompact
  intro p hp u
  apply eval_eq_zero_of_testNormSquare_zero hν B p _ u
  by_contra hNorm
  exact hSupport (subset_tsupport _ hNorm) (subset_closure hp)

theorem actualGradientHasItsActiveCurveSupport : ExpectedWholeB2539 := by
  refine ⟨?_, ?_, ?_⟩
  · intro K P pi A B hB
    exact ⟨seriesValue_eq_of_zero_on_activeCurves P pi A B hB,
      tracePairing_eq_zero_of_zero_on_activeCurves P pi A B hB⟩
  · intro K P pi ν hν V A
    have hZero := gradient_eq_zero_off_closed_activeCurves P pi hν V A
    refine ⟨hZero, ?_, ?_⟩
    · apply closure_minimal _ isClosed_closure
      rintro p ⟨u, hu⟩
      by_contra hp
      exact hu (hZero p hp u)
    · intro O _ hDisjoint p hp u
      apply hZero p _ u
      intro hpClosed
      have hImage : (p : S3) ∈
          closure ((fun q : Complement K => (q : S3)) '' activeCurveSupport P pi) :=
        image_closure_subset_closure_image continuous_subtype_val ⟨p, hpClosed, rfl⟩
      exact Set.disjoint_left.mp hDisjoint hp hImage
  · intro K D ν hν V side r A p u hFix hTrans
    have hFixed : D.cutoff side r • ((V side).gradient (D.fixed side) A).val p u = 0 := by
      rcases hFix with h | h
      · rw [h, zero_smul]
      · rw [gradient_eq_zero_off_closed_activeCurves (D.family side) (D.fixed side) hν
          (V side) A p h u, smul_zero]
    have hTransition : D.bump side r • ((V side).gradient (D.transition side) A).val p u = 0 := by
      rcases hTrans with h | h
      · rw [h, zero_smul]
      · rw [gradient_eq_zero_off_closed_activeCurves (D.family side) (D.transition side) hν
          (V side) A p h u, smul_zero]
    simp only [Data.normalizedGradient, hFixed, hTransition, smul_zero, add_zero]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport
