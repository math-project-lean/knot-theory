import KnotHolonomy.FullContracts20261013.CobordismPerturbationData
import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolevZero
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout

/-!
The original compact tests have regular-cover zero extensions and physical L2
jets. For the legacy coordinate-valued jet, admission also needs its actual
strong measurability, which is stated on that exact map.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff BigOperators Topology Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open BoundaryTransport FixedConeBridge GaugeGeometry HolonomyPerturbation ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open BoundaryOrbifoldSobolev CobordismPerturbations CovariantSobolev FloerGeometricContracts FloerPerturbations
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The unchanged order-`k` admission target. -/
def FullCoreAdmissionB2542 : Prop :=
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ) (B : SmoothConnection K),
    HasCompactSupport (testNormSquare n B) →
    ∃ b : Core K n ell hn A k,
      b.val = nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2 ∧
      ∀ p v, matrixOneForm b.val p v = B.val p v

/-- The actual cover, measurable physical jets and precise legacy admission boundary. -/
def ExpectedWholeB2542 : Prop :=
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A B : SmoothConnection K), HasCompactSupport (testNormSquare n B) →
    let b := nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
    (∀ p v, matrixOneForm b p v = B.val p v) ∧
    OrbifoldSmooth K n ell (oneAsExtended K b) ∧
    (∀ j : ℕ,
      (∀ p ∉ tsupport (testNormSquare n B), oneJet K n hn A.val A.property.1 b j p = 0) ∧
      MemLp (oneNativeJet K n hn A.val A.property.1 A.property.2 (oneAsExtended K b) j) 2
        (patchedConeMeasure K (n : ℝ)) ∧
      (MemLp (oneJet K n hn A.val A.property.1 b j) 2 (patchedConeMeasure K (n : ℝ)) ↔
        AEStronglyMeasurable (oneJet K n hn A.val A.property.1 b j)
          (patchedConeMeasure K (n : ℝ)))) ∧
    (∀ k : ℕ,
      (∀ j : Fin k, AEStronglyMeasurable (oneJet K n hn A.val A.property.1 b (j.val + 1))
        (patchedConeMeasure K (n : ℝ))) →
      ∃ c : Core K n ell hn A k, c.val = b ∧ ∀ p v, matrixOneForm c.val p v = B.val p v) ∧
    ∃ c : Core K n ell hn A 0, c.val = b ∧
      ∀ a : Core K n ell hn A 0, ∃ cLine : ℝ → Core K n ell hn A 0,
        ∀ t, (cLine t).val = a.val + t • c.val ∧
          coreConnection A (cLine t).val = affineLine (coreConnection A a.val) B t

private theorem nativeTest_toMatrix {K : Representative} (B : SmoothConnection K)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    matrixOneForm (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2) p v =
      B.val p v :=
  nativeMatrixOneForm_toMatrix K B.val B.property.1 p v

private theorem test_eq_zero_outside_support {K : Representative} {n : ℕ}
    (hn : (n : ℝ) ≠ 0) (B : SmoothConnection K) (p : Complement K)
    (hp : p ∉ tsupport (testNormSquare n B)) :
    nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2 p = 0 := by
  have h0 : testNormSquare n B p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hFrame (i : Fin 3) : B.val p (patchedConeFrame K (n : ℝ) 1 p i) = 0 := by
    unfold testNormSquare at h0
    apply norm_eq_zero.mp
    have hle : ‖B.val p (patchedConeFrame K (n : ℝ) 1 p i)‖ ^ 2 ≤
        ∑ j : Fin 3, ‖B.val p (patchedConeFrame K (n : ℝ) 1 p j)‖ ^ 2 := by
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j _
      exact sq_nonneg _
    rw [h0] at hle
    by_contra hne
    exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)
  apply ContinuousLinearMap.ext
  intro v
  apply toActual.injective
  apply Subtype.val_injective
  change matrixOneForm (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2) p v =
    toMatrix 0
  rw [nativeTest_toMatrix, map_zero, ← patchedConeFrame_reconstruct K hn 1 p v,
    patchedConeFrameMap_apply, map_sum]
  simp only [map_smul, hFrame, smul_zero, Finset.sum_const_zero]

private theorem compact_support_avoids_small_tube (K : Representative) {S : Set (Complement K)}
    (hS : IsCompact S) :
    ∃ R : ℝ, 0 < R ∧ R ≤ innerRadius K ∧
      ∀ x : Source, ‖x.2‖ < R → tubeMap K x ∉ (fun p : Complement K => (p : S3)) '' S := by
  let T := (fun p : Complement K => (p : S3)) '' S
  have hT : IsClosed T := (hS.image continuous_subtype_val).isClosed
  have hAway (s : Circle) : K s ∉ T := by
    rintro ⟨p, _, hp⟩
    exact (point_not_mem_image p) ⟨s, hp.symm⟩
  let U := tubeMap K ⁻¹' Tᶜ
  have hU : IsOpen U := hT.isOpen_compl.preimage (tubeMap_contMDiff K).continuous
  have hEach (s : Circle) (_ : s ∈ (Set.univ : Set Circle)) : U ∈ 𝓝 s ×ˢ 𝓝 (0 : E2) := by
    rw [← nhds_prod_eq]
    apply hU.mem_nhds
    change tubeMap K (s, 0) ∉ T
    rw [tubeMap_zero]
    exact hAway s
  obtain ⟨V, hV, W, hW, hprod⟩ := Filter.mem_prod_iff.mp
    (isCompact_univ.mem_nhdsSet_prod_of_forall hEach)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨min ε (innerRadius K), lt_min hε (innerRadius_pos K), min_le_right _ _, ?_⟩
  intro x hx
  apply hprod
  refine ⟨subset_of_mem_nhdsSet hV (Set.mem_univ _), hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.trans_le (min_le_left _ _)

private theorem nativeTest_zero_over_smaller_cover {K : Representative} {n : ℕ}
    (hn : (n : ℝ) ≠ 0) (B : SmoothConnection K)
    (hB : HasCompactSupport (testNormSquare n B)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ innerRadius K ∧
      ∀ (m : ℕ) (x : nativeTubeSourceOpen K), ‖x.1.2‖ < R →
        nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
          (nativeTubeCoveredParam K m x) = 0 := by
  obtain ⟨R, hR, hRi, hAway⟩ := compact_support_avoids_small_tube K hB
  refine ⟨R, hR, hRi, ?_⟩
  intro m x hx
  apply test_eq_zero_outside_support hn B
  intro hmem
  have hc : ‖((nativeTubeSourceCover K m x : nativeTubeSourceOpen K) : Source).2‖ < R := by
    simpa only [nativeTubeSourceCover_coe, tubeSourceCover, NormalCone.coverMap_norm] using hx
  exact hAway _ hc ⟨nativeTubeCoveredParam K m x, hmem, rfl⟩

private theorem compactTest_regularCover {K : Representative} {n : ℕ}
    (hn : (n : ℝ) ≠ 0) (ell : ℕ) (B : SmoothConnection K)
    (hB : HasCompactSupport (testNormSquare n B)) :
    OrbifoldSmooth K n ell
      (oneAsExtended K (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2)) := by
  obtain ⟨R, hR, hRi, hZero⟩ := nativeTest_zero_over_smaller_cover hn B hB
  refine ⟨R, hR, hRi, (0 : Source → RealForm), contMDiffOn_const, ?_⟩
  intro x hx
  have hField : smoothNativeField K
      (oneAsExtended K (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2))
      (nativeTubeCoveredParam K n x) = 0 := by
    apply Prod.ext
    · rfl
    · exact hZero n x hx
  simp only [Pi.zero_apply, regularCoverCoefficients, coveredExtendedCoefficients, hField]
  simpa only [regularCoverCoefficients, coveredExtendedCoefficients, Pi.zero_apply] using
    (regularCoverCoefficients_zero K n ell x).symm

private theorem iteratedJet_eqOn {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) {a b : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) 1}
    {U : Set (Complement K)} (hU : IsOpen U) (h : ∀ p ∈ U, a p = b p) (j : ℕ) :
    ∀ X, EqOn
      (iteratedCovariantJet HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
        (normConnection K A.val A.property.1) a j X)
      (iteratedCovariantJet HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
        (normConnection K A.val A.property.1) b j X) U := by
  induction j with
  | zero =>
      intro X p hp
      exact congrArg (fun L => L (fun i => X i p)) (h p hp)
  | succ j ih =>
      intro X p hp
      let first : Fin (tensorRank 1 (j + 1)) := (0 : Fin (tensorRank 1 j + 1))
      let tail : Fin (tensorRank 1 j) → VectorField (n := 3) (M := Complement K) :=
        fun i => X i.succ
      let g := BoundaryConeMetric.metric K (n : ℝ) hn
      let D := normConnection K A.val A.property.1
      let fa : Complement K → HilbertSU2 := iteratedCovariantJet HilbertSU2 g D a j tail
      let fb : Complement K → HilbertSU2 := iteratedCovariantJet HilbertSU2 g D b j tail
      have hlocal : fa =ᶠ[𝓝 p] fb := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih tail hq
      have hDer : D fa p (X first p) = D fb p (X first p) := by
        change hilbertNativeAdjointConnection (𝓡 3) A.val A.property.1 fa p (X first p) =
          hilbertNativeAdjointConnection (𝓡 3) A.val A.property.1 fb p (X first p)
        rw [hilbertNativeAdjointConnection_apply, hilbertNativeAdjointConnection_apply]
        have hDiff : mfderiv (𝓡 3) 𝓘(ℝ, HilbertSU2) fa p =
            mfderiv (𝓡 3) 𝓘(ℝ, HilbertSU2) fb p := hlocal.mfderiv_eq
        have hMv : mvfderiv (𝓡 3) fa p = mvfderiv (𝓡 3) fb p := by
          unfold mvfderiv
          rw [hDiff]
          rfl
        rw [hMv, hlocal.eq_of_nhds]
      change D fa p (X first p) -
          (∑ i, iteratedCovariantJet HilbertSU2 g D a j
            (Function.update tail i (leviCivitaFormula g (tail i) (X first))) p) =
        D fb p (X first p) -
          (∑ i, iteratedCovariantJet HilbertSU2 g D b j
            (Function.update tail i (leviCivitaFormula g (tail i) (X first))) p)
      rw [hDer]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact ih _ hp

private theorem test_jetAt_zero {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A B : SmoothConnection K) (j : ℕ) (p : Complement K)
    (hp : p ∉ tsupport (testNormSquare n B)) (v : Fin (tensorRank 1 j) → TangentSpace (𝓡 3) p) :
    jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (normConnection K A.val A.property.1)
      (oneTensor K (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2)) j p v = 0 := by
  let a := oneTensor K (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2)
  have h : ∀ q ∈ (tsupport (testNormSquare n B))ᶜ, a q = 0 := by
    intro q hq
    apply ContinuousMultilinearMap.ext
    intro w
    change nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2 q (w 0) = 0
    rw [test_eq_zero_outside_support hn B q hq]
    rfl
  have hEq := iteratedJet_eqOn n hn A (isClosed_tsupport (testNormSquare n B)).isOpen_compl h j
    (fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) (v i)) hp
  change jetAt HilbertSU2 _ _ a j p v = jetAt HilbertSU2 _ _ 0 j p v at hEq
  rwa [jetAt_zero] at hEq

private theorem originalJet_zero_outside {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A B : SmoothConnection K) (j : ℕ) (p : Complement K)
    (hp : p ∉ tsupport (testNormSquare n B)) :
    oneJet K n hn A.val A.property.1
      (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2) j p = 0 := by
  unfold oneJet weightedJet
  simp only [test_jetAt_zero n hn A B j p hp, metricFiberCoefficient_zero, mul_zero]
  rfl

private theorem nativeJet_zero_outside {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A B : SmoothConnection K) (j : ℕ) (p : Complement K)
    (hp : p ∉ tsupport (testNormSquare n B)) :
    oneNativeJet K n hn A.val A.property.1 A.property.2
      (oneAsExtended K (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2)) j p = 0 := by
  let u := oneAsExtended K (nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2)
  have hT : oneJetTensor K n hn A.val A.property.1 A.property.2 u j p = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (⇑(oneJetTensor K n hn A.val A.property.1 A.property.2 u j p)) v = 0
    rw [oneJetTensor_full_value]
    exact test_jetAt_zero n hn A B j p hp v
  change nativeReadout K (n : ℝ) hn
    (oneJetTensor K n hn A.val A.property.1 A.property.2 u j) p = 0
  rw [nativeReadout_full_value]
  simp only [hT, zero_apply, inner_zero_left]
  rfl

private theorem nativeJet_memLp_and_legacy_iff {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare n B)) (j : ℕ) :
    let b := nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
    MemLp (oneNativeJet K n hn A.val A.property.1 A.property.2 (oneAsExtended K b) j) 2
        (patchedConeMeasure K (n : ℝ)) ∧
    (MemLp (oneJet K n hn A.val A.property.1 b j) 2 (patchedConeMeasure K (n : ℝ)) ↔
      AEStronglyMeasurable (oneJet K n hn A.val A.property.1 b j)
        (patchedConeMeasure K (n : ℝ))) := by
  let b := nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
  let u := oneAsExtended K b
  let T := oneJetTensor K n hn A.val A.property.1 A.property.2 u j
  let J := oneNativeJet K n hn A.val A.property.1 A.property.2 u j
  let _ : IsFiniteMeasure (patchedConeMeasure K (n : ℝ)) :=
    patchedConeMeasure_isFinite K (lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn))
  have hJ : Continuous J := (nativeReadout_contMDiff K (n : ℝ) hn (tensorRank 1 j) T
    (oneJetTensor_smooth K n hn A.val A.property.1 A.property.2 u j)).continuous
  have hSupport : HasCompactSupport J := by
    apply hB.of_isClosed_subset (isClosed_tsupport J)
    apply closure_minimal _ (isClosed_tsupport (testNormSquare n B))
    intro p hp
    by_contra h
    exact hp (nativeJet_zero_outside n hn A B j p h)
  have hLp := hJ.memLp_of_hasCompactSupport (p := 2) (μ := patchedConeMeasure K (n : ℝ)) hSupport
  refine ⟨hLp, MemLp.aestronglyMeasurable, ?_⟩
  intro hLegacy
  apply hLp.congr_norm hLegacy
  apply Eventually.of_forall
  intro p
  have hT : (⇑(T p)) = fun v => jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
      (normConnection K A.val A.property.1) (oneTensor K b) j p v :=
    oneJetTensor_full_value K n hn A.val A.property.1 A.property.2 u j p
  have hOrig := weightedJet_eq_smul_originalTensorReadout HilbertSU2
    (BoundaryConeMetric.metric K (n : ℝ) hn) (normConnection K A.val A.property.1)
    coefficientBasis (fun _ => 1) (oneTensor K b) j p (T p) hT.symm
  change ‖nativeReadout K (n : ℝ) hn T p‖ = ‖weightedJet HilbertSU2 _ _ _ (fun _ => 1) _ j p‖
  rw [hOrig, one_smul]
  exact nativeReadout_point_norm K (n : ℝ) hn (tensorRank 1 j) T p

private theorem coreConnection_affineLine {K : Representative} (A B : SmoothConnection K)
    (a b : ConeSmoothOneForm K HilbertSU2) (t : ℝ)
    (hb : ∀ p v, matrixOneForm b p v = B.val p v) :
    coreConnection A (a + t • b) = affineLine (coreConnection A a) B t := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change A.val p v + toMatrix ((a + t • b) p v) =
    affineTangentForm (𝓡 3) (coreConnection A a).val
      (fun _ : Fin 1 => B.val) (fun _ => t) p v
  rw [affineTangentForm_apply, Fin.sum_univ_one]
  change A.val p v + toMatrix (a p v + t • b p v) =
    A.val p v + toMatrix (a p v) + t • B.val p v
  rw [map_add, map_smul, ← add_assoc]
  rw [show toMatrix (b p v) = B.val p v from hb p v]

private theorem add_compact_direction_regularCover {K : Representative} {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (ell : ℕ) (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare n B))
    (a : ConeSmoothOneForm K HilbertSU2) (ha : OrbifoldSmooth K n ell (oneAsExtended K a))
    (t : ℝ) :
    OrbifoldSmooth K n ell (oneAsExtended K
      (a + t • nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2)) := by
  obtain ⟨r, hr, hri, hTest⟩ := nativeTest_zero_over_smaller_cover hn B hB
  obtain ⟨R, hR, hRi, F, hF, hMatch⟩ := ha
  let δ := min r R
  refine ⟨δ, lt_min hr hR, (min_le_right r R).trans hRi, F, hF.mono ?_, ?_⟩
  · intro x hx
    exact hx.trans_le (min_le_right r R)
  · intro x hx
    have hxSmall : ‖x.1.2‖ < r := hx.trans_le (min_le_left r R)
    have hxOrig : ‖x.1.2‖ < R := hx.trans_le (min_le_right r R)
    have heval : smoothNativeField K (oneAsExtended K
        (a + t • nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2))
          (nativeTubeCoveredParam K n x) =
      smoothNativeField K (oneAsExtended K a) (nativeTubeCoveredParam K n x) := by
      apply Prod.ext
      · rfl
      · change a (nativeTubeCoveredParam K n x) +
          t • nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
            (nativeTubeCoveredParam K n x) = a (nativeTubeCoveredParam K n x)
        rw [hTest n x hxSmall, smul_zero, add_zero]
    simpa only [regularCoverCoefficients, coveredExtendedCoefficients, heval] using hMatch x hxOrig

/-- Core linearity already supplied by a boundary model yields the literal affine line
through two directions already in that same core. -/
theorem actualCoreAffineLine_of_linearity {K : Representative} (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A B : SmoothConnection K) (k : ℕ) (h : CoreLinearityGoal K n ell hn A k)
    (a b : Core K n ell hn A k) (hb : ∀ p v, matrixOneForm b.val p v = B.val p v) :
    ∃ cLine : ℝ → Core K n ell hn A k, ∀ t,
      (cLine t).val = a.val + t • b.val ∧
        coreConnection A (cLine t).val = affineLine (coreConnection A a.val) B t := by
  have hMembers (t : ℝ) : ∃ c : Core K n ell hn A k, c.val = a.val + t • b.val := by
    obtain ⟨bt, hbt⟩ := h.2.2 t b
    obtain ⟨c, hc⟩ := h.2.1 a bt
    exact ⟨c, hc.trans (congrArg (fun y => a.val + y) hbt)⟩
  choose cLine hLine using hMembers
  exact ⟨cLine, fun t => ⟨hLine t, by rw [hLine t]; exact coreConnection_affineLine A B a.val b.val t hb⟩⟩

theorem actualCompactTestsSupplyTheirCoreReadouts : ExpectedWholeB2542 := by
  intro K n ell hn A B hB
  let b := nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
  have hMatrix : ∀ p v, matrixOneForm b p v = B.val p v := nativeTest_toMatrix B
  have hCover : OrbifoldSmooth K n ell (oneAsExtended K b) := compactTest_regularCover hn ell B hB
  refine ⟨hMatrix, hCover, ?_, ?_, ?_⟩
  · intro j
    exact ⟨originalJet_zero_outside n hn A B j, nativeJet_memLp_and_legacy_iff n hn A B hB j⟩
  · intro k hmeas
    let bCore : Core K n ell hn A k :=
      ⟨b, hCover, fun j => (nativeJet_memLp_and_legacy_iff n hn A B hB (j.val + 1)).2.mpr (hmeas j)⟩
    exact ⟨bCore, rfl, hMatrix⟩
  · let bCore : Core K n ell hn A 0 := ⟨b, hCover, fun i => Fin.elim0 i⟩
    refine ⟨bCore, rfl, ?_⟩
    intro a
    let cLine (t : ℝ) : Core K n ell hn A 0 :=
      ⟨a.val + t • b, add_compact_direction_regularCover hn ell B hB a.val a.property.1 t,
        fun i => Fin.elim0 i⟩
    exact ⟨cLine, fun t => ⟨rfl, coreConnection_affineLine A B a.val b t hMatrix⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts
