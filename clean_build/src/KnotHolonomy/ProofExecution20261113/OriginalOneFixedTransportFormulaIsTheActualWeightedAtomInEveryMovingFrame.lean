import KnotHolonomy.ProofExecution20261113.OriginalTheSignedPrefixAndThePeriodAreTheSameParameterizedEndTransport
import KnotHolonomy.ProofExecution20261113.OriginalTheFixedSheetsGiveTheFullOrderedGradientIncludingTheJointSeam
import KnotHolonomy.ProofExecution20261113.OriginalEveryClockBankIsOneSmoothTupleInTheTrueSignedMovingFrame
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000000
set_option maxRecDepth 75000
set_option synthInstance.maxHeartbeats 2200000
set_option synthInstance.maxSize 4500
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open B2900ActualCommonArcPhysicalGeometry B2900ActualCommonArcTransport
open B2900ActualCommonArcDoubledMatrixSupport
open OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalSignedNativeTransportDuhamel
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open private actualNativeSU2_inverse_is_star from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private traceDualOfActualLieRead traceDualOfActualLieRead_reads_exactly
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalTheSignedPrefixAndThePeriodAreTheSameParameterizedEndTransport OriginalTheFixedSheetsGiveTheFullOrderedGradientIncludingTheJointSeam OriginalEveryClockBankIsOneSmoothTupleInTheTrueSignedMovingFrame
open OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private weightedAtom_hasDerivAt from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
open private affineLine_eval tracePairingIntegral tracePairingIntegral_affineLine from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
set_option maxHeartbeats 370000000
set_option maxRecDepth 120000
set_option synthInstance.maxHeartbeats 4400000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedTransportFormulaIsTheActualWeightedAtomInEveryMovingFrame

private theorem identify_atom {K : Representative} {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (G : IntrinsicGenerator K) (P : WeightedFamily K) (i : ℕ) (hi : P.generator i = G)
    (V : SmoothGradientOutput ν P) (A Z : SmoothConnection K)
    (hZ : ∀ B : SmoothConnection K,
      Integrable (tracePairingDensity ν Z B) (patchedConeMeasure K (ν:ℝ)) ∧
      HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
        (∫ p, tracePairingDensity ν Z B p ∂patchedConeMeasure K (ν:ℝ)) 0) :
    V.gradient (lp.single 1 i (P.weight i)) A = Z := by
  let Y := V.gradient (lp.single 1 i (P.weight i)) A
  let D := affineLine Y Z (-1)
  have hTests (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B)) :
      tracePairingIntegral ν D B = 0 := by
    have hY := weightedAtom_hasDerivAt P V i A B hB
    rw [hi] at hY
    have hSame : tracePairingIntegral ν Y B = tracePairingIntegral ν Z B :=
      hY.unique (hZ B).2
    have hint := V.integrable (lp.single 1 i (P.weight i)) A B hB
    change tracePairingIntegral ν (affineLine Y Z (-1)) B = 0
    rw [(tracePairingIntegral_affineLine ν Y Z B (-1) hint (hZ B).1).2, hSame]
    ring
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change Y.val p u = Z.val p u
  apply sub_eq_zero.mp
  have hZero := smoothForm_eval_zero_of_compact_tracePairings (ν := ν) hν D Set.univ isOpen_univ
    (fun B hB _ => hTests B hB) p (mem_univ p) u
  simpa only [D, affineLine_eval, neg_smul, one_smul, sub_eq_add_neg] using hZero

theorem the_true_weighted_atom_is_a_smooth_finite_readout_of_signed_paths_and_whole_periods :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (R : ℝ), 0 < R → R < 1 → ContDiff ℝ ∞ G.disk_density.density →
      (∀ z : ℂ, R ≤ ‖z‖ → G.disk_density.density z = 0) →
    let I := Option (Fin G.arity)
    let slot := fun (u : I) => u.getD ⟨0,G.arity_pos⟩
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (i : Fin G.arity) (z : ℂ) (a t : ℝ) => G.tori.q i (a * t, z)
    let launch := fun (i : Fin G.arity) (z : ℂ) (a : ℝ) (A : SmoothConnection K) (J : Matrix2) =>
      ∃ U : ℝ → Matrix2, U 0 = 1 ∧ U 1 = J ∧
        ∀ t ∈ I₀, U t ∈ SU2 ∧ HasDerivWithinAt U
          (-(A.val (path i z a t) (realCurveTangent (𝓡 3) (path i z a) t) * U t)) I₀ t
    ∃ (δ : ℝ) (m : I → ℕ)
      (H : ∀ u, Fin (m u) → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
      (b : ∀ u, Fin (m u) → Complement K → ℝ)
      (Φ : I → (Fin G.arity → Matrix2) → Matrix2)
      (d : I → Fin 3 → ℝ × ℂ → ℝ),
      0 < δ ∧ δ < G.tori.eta ∧ δ ≤ 1/4 ∧
      (∀ (u : I) j, let a := G.tori.q (slot u)
        (H u j).source ⊆ {x : ℝ × ℂ | ‖x.2‖ < 1} ∧
        EqOn (H u j) a (H u j).source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H u j).symm (H u j).target ∧
        (∀ p ∈ (H u j).target, a ((H u j).symm p) = p) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (b u j) ∧ HasCompactSupport (b u j) ∧
        tsupport (b u j) ⊆ (H u j).target ∧
        ∀ p ∈ tsupport (b u j), let x := (H u j).symm p
          ‖x.2‖ ≤ R ∧ Option.elim u (|x.1| < δ) (fun _ => x.1 ∈ Ioo (0:ℝ) 1)) ∧
      (∀ u, ContDiff ℝ ∞ (Φ u) ∧ (∀ Q, Φ u Q ∈ su2) ∧
        ∀ k, ContDiffOn ℝ ∞ (d u k) ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) ∧
    ((∀ (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) (a : ℝ),
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (path i z a) ∧
      path i z a 0 = G.tori.q ⟨0,G.arity_pos⟩ (0,z) ∧
      path i z a 1 = G.tori.q i (a,z) ∧
      path i z 1 1 = G.tori.q ⟨0,G.arity_pos⟩ (0,z) ∧
      ∀ A : SmoothConnection K,
        launch i z 1 A (intrinsicHolonomyTuple G A z hz i : Matrix2) ∧
        (a ∈ Icc (-δ) 1 → launch i z a A (nativeSlotSeamTransport G A z hz δ i a))) ∧
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (O : Set X) (a : X → ℝ) (z : X → ℂ),
      ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ z O → (∀ x ∈ O, ‖z x‖ < 1) →
      ∀ i, ContMDiffOn 𝓘(ℝ,X × ℝ) (𝓡 3) ∞
        (fun h => path i (z h.1) (a h.1) h.2) (O ×ˢ Set.univ)) ∧
      ∀ (P : WeightedFamily K) (i₀ : ℕ), P.generator i₀ = G →
        ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K)
          (p : Complement K) (g : SU2) (k : Fin 3),
        let Y := V.gradient (lp.single 1 i₀ (P.weight i₀)) A
        (g : Matrix2) * Y.val p (patchedConeFrame K (ν:ℝ) 1 p k) * (g : Matrix2)ᴴ =
          ∑ u : I, ∑ j, let x := (H u j).symm p
            if hz : ‖x.2‖ < 1 then
              let U := nativeSlotSeamTransport G A x.2 hz.le δ (slot u) x.1
              let J := (g : Matrix2) * U
              b u j p • d u k x • Φ u (fun i =>
                J * (intrinsicHolonomyTuple G A x.2 hz.le i : Matrix2) * Jᴴ)
            else 0 := by
  classical
  intro K ν hν G R hR hR1 hρ hρ0 I slot I₀ path launch
  obtain ⟨δ, m, H, b, hδ, hη, hδ4, hsheets, hformula⟩ :=
    one_fixed_finite_physical_formula_recovers_the_genuine_signed_gradient_for_every_background
      ν hν G R hR hR1 hρ hρ0
  obtain ⟨Φ, d, hsmooth, hread⟩ :=
    one_smooth_reading_of_the_actual_transports_gives_every_conjugated_joint_or_single_bank ν hν G
  have hpath :=
    the_actual_signed_prefix_and_the_whole_period_have_one_unitary_ordinary_differential_equation
      G δ hδ hδ4
  refine ⟨δ, m, H, b, Φ, d, hδ, hη, hδ4, hsheets, hsmooth, hpath, ?_⟩
  intro P i₀ hi V A p g k Y
  obtain ⟨Z, hZ, hpair⟩ := hformula A
  have hYZ : Y = Z := identify_atom hν G P i₀ hi V A Z hpair
  rw [hYZ, hZ p k, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hp : p ∈ tsupport (b u j)
  · have hx := (hsheets u j).2.2.2.2.2.2.2 p hp
    have hz : ‖((H u j).symm p).2‖ < 1 := hx.1.trans_lt hR1
    have hc := (hread δ hδ hη hδ4 u ((H u j).symm p) hz hx.2 A).2 g k
    dsimp only
    rw [dite_eq_left hz, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun M : Matrix2 => b u j p • M) hc
  · have hb : b u j p = 0 := image_eq_zero_of_notMem_tsupport hp
    by_cases hz : ‖((H u j).symm p).2‖ < 1
    · simp only [dite_eq_left hz, hb, zero_smul, mul_zero, zero_mul]
    · simp only [dite_eq_right hz, hb, zero_smul, mul_zero, zero_mul]

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedTransportFormulaIsTheActualWeightedAtomInEveryMovingFrame
