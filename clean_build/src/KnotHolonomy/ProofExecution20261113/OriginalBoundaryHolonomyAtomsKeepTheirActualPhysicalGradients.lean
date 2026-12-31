import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport

/-!
A weighted singleton has the physical gradient of its actual generator,
independently of the chosen positive divisor in the original family.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 450000

open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def ExpectedWholeB2552 : Prop :=
  ∀ (K : Representative) (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ A : SmoothConnection K,
    (∀ (P : WeightedFamily K) (i : ℕ) (V : SmoothGradientOutput ν P),
      let a : Perturbation := lp.single 1 i (P.weight i)
      let G := V.gradient a A
      let S := curveSupportOfIndex P i
      (∀ j : ℕ, coefficient P a j = if j = i then 1 else 0) ∧
      (∀ D : SmoothConnection K, seriesValue P a D = intrinsicValue (P.generator i) D) ∧
      activeCurveSupport P a = S ∧ IsCompact S ∧
      (∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0) ∧
      HasCompactSupport (testNormSquare ν G) ∧ tsupport (testNormSquare ν G) ⊆ S) ∧
    (∀ (P Q : WeightedFamily K) (i j : ℕ) (VP : SmoothGradientOutput ν P)
        (VQ : SmoothGradientOutput ν Q),
      P.generator i = Q.generator j →
      let G := VP.gradient (lp.single 1 i (P.weight i)) A
      let H := VQ.gradient (lp.single 1 j (Q.weight j)) A
      (∀ (p : Complement K) (u : TangentSpace (𝓡 3) p), G.val p u = H.val p u) ∧
      curveSupportOfIndex P i = curveSupportOfIndex Q j ∧
      tsupport (testNormSquare ν G) = tsupport (testNormSquare ν H) ∧
      ∀ (B : SmoothConnection K), HasCompactSupport (testNormSquare ν B) →
        let dG := ∫ p, tracePairingDensity ν G B p ∂patchedConeMeasure K (ν : ℝ)
        let dH := ∫ p, tracePairingDensity ν H B p ∂patchedConeMeasure K (ν : ℝ)
        dG = dH ∧
        HasDerivAt (fun t : ℝ => intrinsicValue (P.generator i) (affineLine A B t)) dG 0 ∧
        HasDerivAt (fun t : ℝ => intrinsicValue (P.generator i) (affineLine A B t)) dH 0) ∧
    (∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
      ∀ (V : SmoothGradientOutput ν P) (m : ℕ) (pi : Perturbation),
        (∀ i : ℕ, m ≤ i → pi i = 0) →
        let S := activeCurveSupport P pi
        S = (⋃ i : Fin m, ⋃ (_ : pi i ≠ 0), curveSupportOfIndex P i) ∧ IsCompact S ∧
        (∀ i : ℕ,
          (coefficient P pi i • (lp.single 1 i (P.weight i) : Perturbation)) = lp.single 1 i (pi i)) ∧
        (∀ i : ℕ, m ≤ i → coefficient P pi i = 0) ∧
        (V.gradient pi A).val =
          (∑ i ∈ Finset.range m, coefficient P pi i •
            (V.gradient (lp.single 1 i (P.weight i)) A).val) ∧
        (∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, (V.gradient pi A).val p u = 0) ∧
        HasCompactSupport (testNormSquare ν (V.gradient pi A)) ∧
        tsupport (testNormSquare ν (V.gradient pi A)) ⊆ S)

open private singleton_coefficient singleton_series_value from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor
open private affineLine_eval tracePairingIntegral tracePairingIntegral_affineLine from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity

private theorem curveSupport_isCompact {K : Representative} (P : WeightedFamily K) (i : ℕ) :
    IsCompact (curveSupportOfIndex P i) := by
  unfold curveSupportOfIndex
  apply isCompact_iUnion
  intro j
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).image_of_continuousOn
  rintro ⟨t, z⟩ hz
  have hnorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  exact ((P.generator i).tori.smooth_at j t z hnorm).continuousAt.continuousWithinAt

private theorem activeCurveSupport_weightedAtom {K : Representative} (P : WeightedFamily K) (i : ℕ) :
    activeCurveSupport P (lp.single 1 i (P.weight i)) = curveSupportOfIndex P i := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    obtain ⟨hk0, hpk⟩ := mem_iUnion.mp hk
    have he : k = i := by
      by_contra hne
      exact hk0 (lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i (P.weight i) hne)
    simpa only [he] using hpk
  · intro hp
    have hi : (lp.single 1 i (P.weight i) : Perturbation) i ≠ 0 := by
      rw [lp.single_apply_self]
      exact (P.weight_pos i).ne'
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hp⟩⟩

private theorem activeCurveSupport_of_finite_tail {K : Representative}
    (P : WeightedFamily K) (m : ℕ) (pi : Perturbation) (hTail : ∀ i, m ≤ i → pi i = 0) :
    activeCurveSupport P pi = ⋃ i : Fin m, ⋃ (_ : pi i ≠ 0), curveSupportOfIndex P i := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨hi0, hpi⟩ := mem_iUnion.mp hi
    have hiRange : i < m := lt_of_not_ge (fun h => hi0 (hTail i h))
    exact mem_iUnion.mpr ⟨⟨i, hiRange⟩, mem_iUnion.mpr ⟨hi0, hpi⟩⟩
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨hi0, hpi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i.val, mem_iUnion.mpr ⟨hi0, hpi⟩⟩

private theorem testNormSquare_support_of_zero_off {K : Representative} (ν : ℕ)
    (G : SmoothConnection K) {S : Set (Complement K)} (hS : IsCompact S)
    (hZero : ∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0) :
    HasCompactSupport (testNormSquare ν G) ∧ tsupport (testNormSquare ν G) ⊆ S := by
  have hSub : tsupport (testNormSquare ν G) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro p hp
    by_contra h
    exact hp (by simp [testNormSquare, hZero p h])
  exact ⟨hS.of_isClosed_subset (isClosed_tsupport _) hSub, hSub⟩

private theorem weightedAtom_hasDerivAt {K : Representative} {ν : ℕ}
    (P : WeightedFamily K) (V : SmoothGradientOutput ν P) (i : ℕ) (A B : SmoothConnection K)
    (hB : HasCompactSupport (testNormSquare ν B)) :
    HasDerivAt (fun t : ℝ => intrinsicValue (P.generator i) (affineLine A B t))
      (∫ p, tracePairingDensity ν (V.gradient (lp.single 1 i (P.weight i)) A) B p
        ∂patchedConeMeasure K (ν : ℝ)) 0 := by
  have d := V.derivative (lp.single 1 i (P.weight i)) A B hB
  simpa only [singleton_series_value] using d

private theorem weightedAtoms_gradient_eq {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (A : SmoothConnection K)
    (P Q : WeightedFamily K) (i j : ℕ) (VP : SmoothGradientOutput ν P)
    (VQ : SmoothGradientOutput ν Q) (hGen : P.generator i = Q.generator j) :
    VP.gradient (lp.single 1 i (P.weight i)) A = VQ.gradient (lp.single 1 j (Q.weight j)) A := by
  let G := VP.gradient (lp.single 1 i (P.weight i)) A
  let H := VQ.gradient (lp.single 1 j (Q.weight j)) A
  let R := affineLine G H (-1)
  have hTests (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B)) :
      tracePairingIntegral ν R B = 0 := by
    have hP := weightedAtom_hasDerivAt P VP i A B hB
    have hQ := weightedAtom_hasDerivAt Q VQ j A B hB
    rw [← hGen] at hQ
    have hSame : tracePairingIntegral ν G B = tracePairingIntegral ν H B := hP.unique hQ
    have hG := VP.integrable (lp.single 1 i (P.weight i)) A B hB
    have hH := VQ.integrable (lp.single 1 j (Q.weight j)) A B hB
    change tracePairingIntegral ν (affineLine G H (-1)) B = 0
    rw [(tracePairingIntegral_affineLine ν G H B (-1) hG hH).2, hSame]
    ring
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change G.val p u = H.val p u
  apply sub_eq_zero.mp
  have hZero := smoothForm_eval_zero_of_compact_tracePairings (ν := ν) hν R Set.univ isOpen_univ
    (fun B hB _ => hTests B hB) p (mem_univ p) u
  simpa only [R, affineLine_eval, neg_smul, one_smul, sub_eq_add_neg] using hZero

private theorem coefficient_smul_weightedAtom {K : Representative} (P : WeightedFamily K)
    (pi : Perturbation) (i : ℕ) :
    (coefficient P pi i • (lp.single 1 i (P.weight i) : Perturbation)) = lp.single 1 i (pi i) := by
  apply lp.ext
  funext j
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self, coefficient, div_mul_cancel₀ _ (P.weight_pos i).ne']
  · simp only [lp.single_apply_ne _ _ _ h, mul_zero]

private theorem indexCurveSupport_eq_of_generator_eq {K : Representative}
    (P Q : WeightedFamily K) (i j : ℕ) (hGen : P.generator i = Q.generator j) :
    curveSupportOfIndex P i = curveSupportOfIndex Q j := by
  let curveUnion (R : IntrinsicGenerator K) : Set (Complement K) :=
    ⋃ k : Fin R.arity, R.tori.q k '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
  change curveUnion (P.generator i) = curveUnion (Q.generator j)
  exact congrArg curveUnion hGen

theorem the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients :
    ExpectedWholeB2552 := by
  intro K ν hν A
  refine ⟨?_, ?_, ?_⟩
  · intro P i V
    let a : Perturbation := lp.single 1 i (P.weight i)
    have hCurve := curveSupport_isCompact P i
    have hActive := activeCurveSupport_weightedAtom P i
    have hZero := (actualGradientHasItsActiveCurveSupport.2.1 P a hν V A).1
    rw [hActive, hCurve.isClosed.closure_eq] at hZero
    exact ⟨fun j => singleton_coefficient P i j, fun D => singleton_series_value P i D,
      hActive, hCurve, hZero,
      testNormSquare_support_of_zero_off ν (V.gradient a A) hCurve hZero⟩
  · intro P Q i j VP VQ hGen
    have hGrad := weightedAtoms_gradient_eq hν A P Q i j VP VQ hGen
    refine ⟨fun p u => congrArg (fun F : SmoothConnection K => F.val p u) hGrad,
      indexCurveSupport_eq_of_generator_eq P Q i j hGen,
      congrArg (fun F : SmoothConnection K => tsupport (testNormSquare ν F)) hGrad, ?_⟩
    intro B hB
    have hP := weightedAtom_hasDerivAt P VP i A B hB
    have hQ := weightedAtom_hasDerivAt Q VQ j A B hB
    rw [← hGen] at hQ
    exact ⟨hP.unique hQ, hP, hQ⟩
  · intro P hP V m pi hTail
    have hActive := activeCurveSupport_of_finite_tail P m pi hTail
    have hS : IsCompact (activeCurveSupport P pi) := by
      rw [hActive]
      apply isCompact_iUnion
      intro i
      apply isCompact_iUnion
      intro _
      exact curveSupport_isCompact P i
    have hZero := (actualGradientHasItsActiveCurveSupport.2.1 P pi hν V A).1
    rw [hS.isClosed.closure_eq] at hZero
    have hLinear := actualGradientKeepsItsActualFiniteLinearity.{0} P hP hν V A
    have hCoords (i : ℕ) : pi i = if i < m then pi i else 0 := by
      split_ifs with hi
      · rfl
      · exact hTail i (Nat.le_of_not_gt hi)
    have hFinite := (hLinear.2.2.2.2 m pi pi hCoords).2
    have hSum : (V.gradient pi A).val =
        ∑ i ∈ Finset.range m, coefficient P pi i • (V.gradient (lp.single 1 i (P.weight i)) A).val := by
      rw [hFinite]
      apply Finset.sum_congr rfl
      intro i _
      rw [← coefficient_smul_weightedAtom P pi i]
      exact hLinear.2.2.1 (coefficient P pi i) (lp.single 1 i (P.weight i))
    exact ⟨hActive, hS, coefficient_smul_weightedAtom P pi,
      fun i hi => by simp only [coefficient, hTail i hi, zero_div], hSum, hZero,
      testNormSquare_support_of_zero_off ν (V.gradient pi A) hS hZero⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
