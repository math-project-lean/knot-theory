import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound

universe u


section
variable {E V G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem action_at_zero
    (J : E →L[ℝ] V) (S : V →L[ℝ] E) (D : G →L[ℝ] V)
    (L R : G →L[ℝ] V →L[ℝ] V) (g : E → G)
    (hSJ : ∀ a, S (J a) = a) (hD : D (g 0) = 0)
    (hL : ∀ v, L (g 0) v = v) (hR : ∀ v, R (g 0) v = v)
    (hg : ContDiffAt ℝ 1 g 0) (a : E) :
    S (R (g 0) (L (g 0) (J a) - D (g 0))) = a ∧
    ContDiffAt ℝ 1
      (fun p : E × E => S (R (g p.2) (L (g p.2) (J p.1) - D (g p.2))))
      (a, 0) := by
  constructor
  · rw [hD, sub_zero, hL, hR, hSJ]
  have hg₂ : ContDiffAt ℝ 1 (fun p : E × E => g p.2) (a, 0) :=
    hg.comp (a, (0 : E)) contDiffAt_snd
  have hJ₁ : ContDiffAt ℝ 1 (fun p : E × E => J p.1) (a, 0) :=
    J.contDiff.contDiffAt.comp (a, (0 : E)) contDiffAt_fst
  have hLeft : ContDiffAt ℝ 1
      (fun p : E × E => L (g p.2) (J p.1)) (a, 0) :=
    (L.contDiff.contDiffAt.comp (a, (0 : E)) hg₂).clm_apply hJ₁
  have hShift : ContDiffAt ℝ 1
      (fun p : E × E => L (g p.2) (J p.1) - D (g p.2)) (a, 0) :=
    hLeft.sub (D.contDiff.contDiffAt.comp (a, (0 : E)) hg₂)
  have hRight : ContDiffAt ℝ 1
      (fun p : E × E => R (g p.2) (L (g p.2) (J p.1) - D (g p.2))) (a, 0) :=
    (R.contDiff.contDiffAt.comp (a, (0 : E)) hg₂).clm_apply hShift
  exact S.contDiff.contDiffAt.comp (a, (0 : E)) hRight

private theorem projected_equation
    (P : E →L[ℝ] E) (hP : ∀ y, P (P y) = P y) (v x : E) :
    P v - (x - P x) = 0 ↔ P v = 0 ∧ P x = x := by
  constructor
  · intro h
    have hProjected := congrArg P h
    have hv : P v = 0 := by
      simpa only [map_sub, hP, sub_self, sub_zero, map_zero] using hProjected
    have hx : x - P x = 0 := by
      rw [hv, zero_sub, neg_eq_zero] at h
      exact h
    exact ⟨hv, (sub_eq_zero.mp hx).symm⟩
  · rintro ⟨hv, hx⟩
    rw [hv, hx, sub_self, sub_zero]

private theorem action_derivative
    (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
    (D : G →L[ℝ] V) (L R : G →L[ℝ] V →L[ℝ] V) (g : E → G)
    (hSJ : ∀ a, S (J a) = a) (hD : D (g 0) = 0)
    (hL : ∀ v, L (g 0) v = v) (hR : ∀ v, R (g 0) v = v)
    (hg : ContDiffAt ℝ 1 g 0)
    (hPrincipal : ∀ x, S (D (fderiv ℝ g 0 x)) = P x) (a : E) :
    let d := fderiv ℝ g 0
    ∃ B : (E × E) →L[ℝ] E,
      HasFDerivAt
        (fun p : E × E => S (R (g p.2) (L (g p.2) (J p.1) - D (g p.2))))
        B (a, 0) ∧
      ∀ z : E × E,
        B z = z.1 + S (R (d z.2) (J a) + L (d z.2) (J a)) - P z.2 := by
  dsimp only
  let d := fderiv ℝ g 0
  let π₁ := ContinuousLinearMap.fst ℝ E E
  let π₂ := ContinuousLinearMap.snd ℝ E E
  have hg₀ : HasFDerivAt g d (0 : E) :=
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hg₂ : HasFDerivAt (fun p : E × E => g p.2)
      (d.comp π₂) (a, 0) :=
    hg₀.comp (a, (0 : E)) π₂.hasFDerivAt
  have hJ₁ : HasFDerivAt (fun p : E × E => J p.1)
      (J.comp π₁) (a, 0) :=
    J.hasFDerivAt.comp (a, (0 : E)) π₁.hasFDerivAt

  -- Differentiate both operator evaluations before simplifying the base values.
  have hLeft := (L.hasFDerivAt.comp (a, (0 : E)) hg₂).clm_apply hJ₁
  have hShift := hLeft.sub (D.hasFDerivAt.comp (a, (0 : E)) hg₂)
  have hRight := (R.hasFDerivAt.comp (a, (0 : E)) hg₂).clm_apply hShift
  have hAction := S.hasFDerivAt.comp (a, (0 : E)) hRight
  refine ⟨_, hAction, ?_⟩
  intro z
  change S (R (g 0) (L (g 0) (J z.1) + L (d z.2) (J a) - D (d z.2)) +
      R (d z.2) (L (g 0) (J a) - D (g 0))) = _
  have hDz : S (D (d z.2)) = P z.2 := hPrincipal z.2
  simp only [hL, hR, hD, sub_zero, map_add, map_sub, hSJ, hDz]
  abel

private theorem correction_derivatives
    (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
    (D : G →L[ℝ] V) (L R : G →L[ℝ] V →L[ℝ] V) (g : E → G)
    (hP : ∀ y, P (P y) = P y)
    (hSJ : ∀ a, S (J a) = a) (hD : D (g 0) = 0)
    (hL : ∀ v, L (g 0) v = v) (hR : ∀ v, R (g 0) v = v)
    (hg : ContDiffAt ℝ 1 g 0)
    (hPrincipal : ∀ x, S (D (fderiv ℝ g 0 x)) = P x) (a : E)
    (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q x = P (S (R (fderiv ℝ g 0 x) (J a) + L (fderiv ℝ g 0 x) (J a)))) :
    let Φ := fun (p : E × E) =>
      P (S (R (g p.2) (L (g p.2) (J p.1) - D (g p.2)))) - (p.2 - P p.2)
    (fderiv ℝ Φ (a, 0)).comp (ContinuousLinearMap.inl ℝ E E) = P ∧
    (fderiv ℝ Φ (a, 0)).comp (ContinuousLinearMap.inr ℝ E E) =
      -ContinuousLinearMap.id ℝ E + Q := by
  let T := fun (p : E × E) =>
    S (R (g p.2) (L (g p.2) (J p.1) - D (g p.2)))
  let Φ := fun (p : E × E) => P (T p) - (p.2 - P p.2)
  let π₂ := ContinuousLinearMap.snd ℝ E E
  obtain ⟨B, hB, hBOn⟩ := action_derivative P J S D L R g hSJ hD hL hR hg hPrincipal a
  have hPT : HasFDerivAt (fun p => P (T p)) (P.comp B) (a, 0) :=
    P.hasFDerivAt.comp (a, (0 : E)) hB
  have hP₂ : HasFDerivAt (fun p : E × E => P p.2) (P.comp π₂) (a, 0) :=
    P.hasFDerivAt.comp (a, (0 : E)) π₂.hasFDerivAt
  have hΦ : HasFDerivAt Φ (P.comp B - (π₂ - P.comp π₂)) (a, 0) :=
    hPT.sub (π₂.hasFDerivAt.sub hP₂)

  -- The lower-order term acts only in the gauge slot. Idempotence lets
  -- the two projected contributions to the principal term cancel.
  have hApplied (z : E × E) :
      fderiv ℝ Φ (a, 0) z = P z.1 + Q z.2 - z.2 := by
    rw [hΦ.fderiv]
    change P (B z) - (z.2 - P z.2) = _
    rw [hBOn z, map_sub, map_add, hP, ← hQ]
    abel
  change (fderiv ℝ Φ (a, 0)).comp (ContinuousLinearMap.inl ℝ E E) = P ∧
    (fderiv ℝ Φ (a, 0)).comp (ContinuousLinearMap.inr ℝ E E) =
      -ContinuousLinearMap.id ℝ E + Q
  constructor
  · ext x
    change fderiv ℝ Φ (a, 0) (x, 0) = P x
    simpa using hApplied (x, (0 : E))
  · ext x
    change fderiv ℝ Φ (a, 0) (0, x) = -x + Q x
    simpa only [map_zero, zero_add, sub_eq_add_neg, add_comm] using hApplied ((0 : E), x)

private theorem uniform_commutator_bound
    (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
    (L R : G →L[ℝ] V →L[ℝ] V) (d : E →L[ℝ] G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E,
      ∃ Q : E →L[ℝ] E,
        (∀ x, Q x = P (S (R (d x) (J a) + L (d x) (J a)))) ∧
        ‖Q‖ ≤ C * ‖a‖ := by
  let C := ‖P‖ * ‖S‖ * ((‖R‖ + ‖L‖) * ‖d‖ * ‖J‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun a => ?_⟩
  let ev := ContinuousLinearMap.apply ℝ V (J a)
  let Q := (P.comp S).comp ((ev.comp R).comp d + (ev.comp L).comp d)
  have hQ (x : E) : Q x = P (S (R (d x) (J a) + L (d x) (J a))) := rfl
  refine ⟨Q, hQ, Q.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun x => ?_⟩
  let m := ‖d‖ * ‖J‖ * ‖a‖ * ‖x‖
  have hOperator (K : G →L[ℝ] V →L[ℝ] V) :
      ‖K (d x) (J a)‖ ≤ ‖K‖ * m := by
    calc
      ‖K (d x) (J a)‖ ≤ ‖K (d x)‖ * ‖J a‖ := (K (d x)).le_opNorm (J a)
      _ ≤ (‖K‖ * (‖d‖ * ‖x‖)) * (‖J‖ * ‖a‖) := by
        gcongr
        · exact (K.le_opNorm (d x)).trans
            (mul_le_mul_of_nonneg_left (d.le_opNorm x) (norm_nonneg _))
        · exact J.le_opNorm a
      _ = ‖K‖ * m := by dsimp [m]; ring

  have hSum : ‖R (d x) (J a) + L (d x) (J a)‖ ≤ (‖R‖ + ‖L‖) * m := by
    calc
      ‖R (d x) (J a) + L (d x) (J a)‖
          ≤ ‖R (d x) (J a)‖ + ‖L (d x) (J a)‖ := norm_add_le _ _
      _ ≤ ‖R‖ * m + ‖L‖ * m := add_le_add (hOperator R) (hOperator L)
      _ = (‖R‖ + ‖L‖) * m := (add_mul _ _ _).symm
  rw [hQ]
  calc
    ‖P (S (R (d x) (J a) + L (d x) (J a)))‖
        ≤ ‖P‖ * ‖S (R (d x) (J a) + L (d x) (J a))‖ := P.le_opNorm _
    _ ≤ ‖P‖ * (‖S‖ * ‖R (d x) (J a) + L (d x) (J a)‖) :=
      mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖P‖ * (‖S‖ * ((‖R‖ + ‖L‖) * m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (norm_nonneg _)) (norm_nonneg _)
    _ = (C * ‖a‖) * ‖x‖ := by dsimp [C, m]; ring
end

theorem the_unconstrained_gauge_equation_has_identity_principal_part_and_one_bounded_bilinear_lower_term :
  ∀ (E V G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
      (D : G →L[ℝ] V) (L R : G →L[ℝ] V →L[ℝ] V) (g : E → G),
      (∀ x, P (P x) = P x) → (∀ a, S (J a) = a) →
      D (g 0) = 0 → (∀ v, L (g 0) v = v) → (∀ v, R (g 0) v = v) →
      ContDiffAt ℝ 1 g 0 → (∀ x, S (D (fderiv ℝ g 0 x)) = P x) →
      let T := fun (a x : E) => S (R (g x) (L (g x) (J a) - D (g x)))
      let Φ := fun (p : E × E) => P (T p.1 p.2) - (p.2 - P p.2)
      let d := fderiv ℝ g 0
      (∀ a, T a 0 = a ∧ ContDiffAt ℝ 1 (fun p : E × E => T p.1 p.2) (a,0)) ∧
      (∀ a x, Φ (a,x) = 0 ↔ P (T a x) = 0 ∧ P x = x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ContDiffAt ℝ 1 Φ (a,0) ∧
        (fderiv ℝ Φ (a,0)).comp (ContinuousLinearMap.inl ℝ E E) = P ∧
        ∃ Q : E →L[ℝ] E, (∀ x, Q x = P (S (R (d x) (J a) + L (d x) (J a)))) ∧
          ‖Q‖ ≤ C * ‖a‖ ∧ (fderiv ℝ Φ (a,0)).comp (ContinuousLinearMap.inr ℝ E E) =
            -ContinuousLinearMap.id ℝ E + Q := by
  intro E V G _ _ _ _ _ _ _ P J S D L R g hP hSJ hD hL hR hg hPrincipal
  dsimp only
  let T := fun (p : E × E) => S (R (g p.2) (L (g p.2) (J p.1) - D (g p.2)))
  let Φ := fun (p : E × E) => P (T p) - (p.2 - P p.2)
  have hT (a : E) := action_at_zero J S D L R g hSJ hD hL hR hg a
  refine ⟨hT, fun a x => projected_equation P hP (T (a, x)) x, ?_⟩
  obtain ⟨C, hC, hBound⟩ := uniform_commutator_bound P J S L R (fderiv ℝ g 0)
  refine ⟨C, hC, fun a => ?_⟩
  obtain ⟨Q, hQ, hQBound⟩ := hBound a
  have hΦ : ContDiffAt ℝ 1 Φ (a, 0) := by
    have hP₂ : ContDiffAt ℝ 1 (fun p : E × E => P p.2) (a, 0) :=
      P.contDiff.contDiffAt.comp (a, (0 : E)) contDiffAt_snd
    exact (P.contDiff.contDiffAt.comp (a, (0 : E)) (hT a).2).sub
      (contDiffAt_snd.sub hP₂)
  obtain ⟨hFirst, hSecond⟩ :=
    correction_derivatives P J S D L R g hP hSJ hD hL hR hg hPrincipal a Q hQ
  exact ⟨hΦ, hFirst, Q, hQ, hQBound, hSecond⟩

end KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound

