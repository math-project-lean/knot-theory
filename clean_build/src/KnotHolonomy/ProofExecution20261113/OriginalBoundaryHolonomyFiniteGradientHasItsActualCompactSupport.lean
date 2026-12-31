import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import Mathlib.Geometry.Manifold.BumpFunction

/-!
For the original finitely supported perturbation, the same smooth gradient
has compact support inside the actual union of selected holonomy strands.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open Set Function MeasureTheory Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

def ExpectedWholeB2536 : Prop :=
  ∀ {K : Representative} (P : WeightedFamily K) (n : ℕ) (pi : Perturbation),
    (∀ i : ℕ, n ≤ i → pi i = 0) →
    ∀ {ν : ℕ}, (ν : ℝ) ≠ 0 →
    ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K),
      let G := V.gradient pi A
      let S := closure {p : Complement K | ∃ u : TangentSpace (𝓡 3) p, G.val p u ≠ 0}
      let T := (fun p : Complement K => (p : S3)) '' S
      (∀ p ∉ finiteCurveSupport P n, ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0) ∧
      S ⊆ finiteCurveSupport P n ∧ IsCompact S ∧ IsCompact T ∧ IsClosed T ∧
      Disjoint T (range K)

/-- Local separation by the actual normalized physical trace pairing. -/
def ExpectedSeparationB2536 : Prop :=
  ∀ {K : Representative} {ν : ℕ}, (ν : ℝ) ≠ 0 →
    ∀ (G : SmoothConnection K) (U : Set (Complement K)), IsOpen U →
    (∀ B : SmoothConnection K, HasCompactSupport (testNormSquare ν B) →
      tsupport (testNormSquare ν B) ⊆ U →
      (∫ q, tracePairingDensity ν G B q ∂patchedConeMeasure K (ν : ℝ)) = 0) →
    ∀ p ∈ U, ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0

private def scaleConnection {K : Representative} (χ : Complement K → ℝ)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (G : SmoothConnection K) : SmoothConnection K :=
  ⟨fun p => χ p • G.val p,
    fun p u => su2.smul_mem (χ p) (G.2.1 p u),
    (hχ.comp (contMDiff_proj _)).smul G.2.2⟩

private theorem scaleConnection_apply {K : Representative} (χ : Complement K → ℝ)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (G : SmoothConnection K)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (scaleConnection χ hχ G).val p u = χ p • G.val p u := rfl

private def traceSquare (X : Matrix2) : ℝ :=
  -(1 / 2 : ℝ) * (Matrix.trace (X * X)).re

private theorem traceSquare_eq_sq {X : Matrix2} (hX : X ∈ su2) :
    traceSquare X = ‖toActual.symm ⟨X, hX⟩‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact (actual_inner_trace ⟨X, hX⟩ ⟨X, hX⟩).symm

private theorem traceSquare_pos {X : Matrix2} (hX : X ∈ su2) (hX0 : X ≠ 0) :
    0 < traceSquare X := by
  rw [traceSquare_eq_sq hX]
  apply sq_pos_of_ne_zero
  intro h
  have hh := congrArg toMatrix (norm_eq_zero.mp h)
  exact hX0 (by simpa only [toMatrix_symm, map_zero] using hh)

private def frameEnergy {K : Representative} (ν : ℕ) (G : SmoothConnection K)
    (p : Complement K) : ℝ :=
  ∑ i : Fin 3, traceSquare (G.val p (patchedConeFrame K (ν : ℝ) 1 p i))

private theorem frameEnergy_nonneg {K : Representative} (ν : ℕ) (G : SmoothConnection K)
    (p : Complement K) : 0 ≤ frameEnergy ν G p := by
  apply Finset.sum_nonneg
  intro i _
  rw [traceSquare_eq_sq (G.2.1 p _)]
  exact sq_nonneg _

private theorem eval_eq_zero_of_frame_eq_zero {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (G : SmoothConnection K) (p : Complement K)
    (u : TangentSpace (𝓡 3) p)
    (h : ∀ i : Fin 3, G.val p (patchedConeFrame K (ν : ℝ) 1 p i) = 0) :
    G.val p u = 0 := by
  rw [← patchedConeFrame_reconstruct K hν 1 p u, patchedConeFrameMap_apply, map_sum]
  simp only [map_smul, h, smul_zero, Finset.sum_const_zero]

private theorem eval_eq_zero_of_testNormSquare_eq_zero {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (G : SmoothConnection K) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) (h0 : testNormSquare ν G p = 0) :
    G.val p u = 0 := by
  apply eval_eq_zero_of_frame_eq_zero hν
  unfold testNormSquare at h0
  intro i
  apply norm_eq_zero.mp
  have hle : ‖G.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ^ 2 ≤
      ∑ j : Fin 3, ‖G.val p (patchedConeFrame K (ν : ℝ) 1 p j)‖ ^ 2 := by
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    exact sq_nonneg _
  rw [h0] at hle
  by_contra hne
  exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)

private theorem frameEnergy_pos {K : Representative} {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (G : SmoothConnection K) (p : Complement K) (u : TangentSpace (𝓡 3) p)
    (hG : G.val p u ≠ 0) : 0 < frameEnergy ν G p := by
  have hSome : ∃ i : Fin 3, G.val p (patchedConeFrame K (ν : ℝ) 1 p i) ≠ 0 := by
    by_contra! hAll
    exact hG (eval_eq_zero_of_frame_eq_zero hν G p u hAll)
  obtain ⟨i, hi⟩ := hSome
  have hle : traceSquare (G.val p (patchedConeFrame K (ν : ℝ) 1 p i)) ≤
      frameEnergy ν G p := by
    unfold frameEnergy
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    rw [traceSquare_eq_sq (G.2.1 p _)]
    exact sq_nonneg _
  exact (traceSquare_pos (G.2.1 p _) hi).trans_le hle

private theorem frameEnergy_continuous {K : Representative} {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (G : SmoothConnection K) : Continuous (frameEnergy ν G) := by
  unfold frameEnergy
  apply continuous_finsetSum
  intro i _
  have hMat : Continuous (fun p => G.val p (patchedConeFrame K (ν : ℝ) 1 p i)) :=
    (G.2.2.comp (patchedConeFrame_contMDiff K hν 1 i)).continuous
  have hColor : Continuous (fun p => (⟨G.val p (patchedConeFrame K (ν : ℝ) 1 p i),
      G.2.1 p _⟩ : su2)) := hMat.subtype_mk _
  simp only [traceSquare_eq_sq (G.2.1 _ _)]
  exact (toActual.symm.continuous.comp hColor).norm.pow 2

private theorem tracePairingDensity_scaleConnection {K : Representative} (ν : ℕ)
    (χ : Complement K → ℝ) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (G : SmoothConnection K)
    (p : Complement K) :
    tracePairingDensity ν G (scaleConnection χ hχ G) p = χ p * frameEnergy ν G p := by
  simp only [tracePairingDensity, frameEnergy, traceSquare, scaleConnection_apply,
    mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem scaleConnection_test_tsupport_subset {K : Representative} (ν : ℕ)
    (χ : Complement K → ℝ) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (G : SmoothConnection K) :
    tsupport (testNormSquare ν (scaleConnection χ hχ G)) ⊆ tsupport χ := by
  apply closure_mono
  intro q hq h0
  exact hq (by simp [testNormSquare, scaleConnection_apply, h0])

theorem smoothForm_eval_zero_of_compact_tracePairings : ExpectedSeparationB2536 := by
  intro K ν hν G U hU hPair p hp u
  have hpNhds : U ∈ 𝓝 p := hU.mem_nhds hp
  obtain ⟨χ, _, hχSupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) p).mem_iff.mp hpNhds
  let B := scaleConnection χ χ.contMDiff G
  have hSupport := scaleConnection_test_tsupport_subset ν χ χ.contMDiff G
  have hCompact : HasCompactSupport (testNormSquare ν B) :=
    χ.hasCompactSupport.of_isClosed_subset isClosed_closure hSupport
  have hZero := hPair B hCompact (hSupport.trans hχSupport)
  let := patchedConeMeasure_fullSupport K hν
  let := patchedConeMeasure_isFinite K (lt_of_le_of_ne (Nat.cast_nonneg ν) hν.symm)
  have hDensity : tracePairingDensity ν G B = fun q => χ q * frameEnergy ν G q :=
    funext (tracePairingDensity_scaleConnection ν χ χ.contMDiff G)
  have hContinuous : Continuous (tracePairingDensity ν G B) := by
    rw [hDensity]
    exact χ.continuous.mul (frameEnergy_continuous hν G)
  have hIntegrable : Integrable (tracePairingDensity ν G B) (patchedConeMeasure K (ν : ℝ)) :=
    hContinuous.integrable_of_hasCompactSupport (by
      rw [hDensity]
      exact χ.hasCompactSupport.mul_right)
  have hNonneg : 0 ≤ tracePairingDensity ν G B := by
    rw [hDensity]
    exact fun q => mul_nonneg χ.nonneg (frameEnergy_nonneg ν G q)
  by_contra hG
  have hPositiveAt : tracePairingDensity ν G B p ≠ 0 := by
    simp only [hDensity, χ.eq_one, one_mul]
    exact (frameEnergy_pos hν G p u hG).ne'
  exact (integral_pos_of_integrable_nonneg_nonzero
    hContinuous hIntegrable hNonneg hPositiveAt).ne' hZero

theorem actualFiniteGradientHasItsCompactSupport : ExpectedWholeB2536 := by
  intro K P n pi hpi ν hν V A
  let S := finiteCurveSupport P n
  have hS : IsCompact S := (finiteCurveSupportAndHolonomy P n).1
  have hPair := (finiteSeriesAndPairing P n pi hpi).2 A
  have hZero : ∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, (V.gradient pi A).val p u = 0 := by
    apply smoothForm_eval_zero_of_compact_tracePairings hν (V.gradient pi A) Sᶜ
      hS.isClosed.isOpen_compl
    intro B hCompact hSupport
    apply (hPair B ?_).2 V hCompact
    intro q hq u
    apply eval_eq_zero_of_testNormSquare_eq_zero hν B q u
    by_contra hq0
    exact hSupport (subset_tsupport _ hq0) hq
  let C := closure {p : Complement K | ∃ u : TangentSpace (𝓡 3) p, (V.gradient pi A).val p u ≠ 0}
  have hSubset : C ⊆ S := by
    apply closure_minimal _ hS.isClosed
    rintro p ⟨u, hu⟩
    by_contra hp
    exact hu (hZero p hp u)
  have hCompact : IsCompact C := hS.of_isClosed_subset isClosed_closure hSubset
  have hAmbient : IsCompact ((fun p : Complement K => (p : S3)) '' C) :=
    hCompact.image continuous_subtype_val
  refine ⟨hZero, hSubset, hCompact, hAmbient, hAmbient.isClosed, ?_⟩
  rw [Set.disjoint_left]
  rintro p ⟨q, _, rfl⟩
  exact point_not_mem_image q

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
