import KnotHolonomy.ProofExecution20261113.OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
import KnotHolonomy.ProofExecution20261113.OriginalTheLastQuaternionRampGivesTheseSameRowsAndReturnsTheIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open OriginalTheLastQuaternionRampGivesTheseSameRowsAndReturnsTheIdentity
open private first_metric_read_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionReadRecoversEveryOriginalGaugeTestAtTheOuterEnd

universe u

/-- Equality of the four coefficients kills the full metric difference.
The endpoint and the coefficient basis are held fixed on both sides. -/
private theorem read_eq_of_equal_rows
    {F : Type*} [NormedAddCommGroup F]
    (x y : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
    (a b : F)
    (hdist : ‖x - y‖ = ‖a - b‖)
    (hrows : ∀ i : Fin 4, y i = x i) :
    a = b := by
  have hy : y = x := by
    apply PiLp.ext
    exact hrows
  have hzero : ‖x - y‖ = 0 := norm_eq_zero.mpr (sub_eq_zero.mpr hy.symm)
  exact sub_eq_zero.mp (norm_eq_zero.mp (hdist.symm.trans hzero))

/-- The fixed read is imaginary and separates actual tensor values at the
end point. No identification between the two tangent frames is needed. -/
private theorem end_rows_determine_value :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ (T T' : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y), 1 < p.1 →
      let z := (p.2.val, r p.1)
      let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
      let q := ASDGeometry.endPoint G e z hp
      (∀ i : Fin 4, (X T p i).re = 0) ∧
      ((∀ i : Fin 4, X T' p i = X T p i) → T q = T' q) := by
  intro K disk ν omega S hGeom hν e ψ hψ
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
    actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
  let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
    WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
  refine fun T T' p ht => ?_
  let z := (p.2.val, r p.1)
  let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
  let q := ASDGeometry.endPoint G e z hp
  have hread :=
    the_four_end_rows_measure_exactly_the_same_zero_slot_difference
      S hGeom hν e ψ hψ T T' p ht
  refine ⟨hread.2.2, ?_⟩
  intro hrows
  let read := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
  have heq : read (T q) = read (T' q) :=
    read_eq_of_equal_rows (X T p) (X T' p) (read (T q)) (read (T' q))
      hread.2.1 hrows
  exact first_metric_read_injective (V := ASDAdjoint.Fiber E)
    S.metricData.metric ASDDomains.coefficientBasis q heq

/-- The same normalized derivative is recovered from any admissible
moving frame. Its endpoint computation uses just the identity frame. -/
private theorem recover_rows_and_endpoint
    (w : Quaternion ℝ) (r x y : Fin 4 → Quaternion ℝ) (θ d : ℝ)
    (hx : ∀ k, (x k).re = 0) :
    let V := (1 - θ) • w + θ • (1 : Quaternion ℝ)
    let D := fun k => (1 - θ) • r k - θ • x k +
      (if k = 0 then d else 0) • (1 - w)
    let P := ‖V‖⁻¹ • V
    let b := fun k => -((‖V‖⁻¹ • (D k - ⟪P, D k⟫_ℝ • P)) * star P)
    (∀ s : ℝ, 0 < s →
      ∀ M G H : Matrix (Fin 4) (Fin 4) ℝ,
      Mᵀ * M = (s ^ 2) • G → H * G = 1 →
      ∀ A : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ,
      A 1 = 1 → (∀ a b, A (a * b) = A a * A b) →
      let F := (1 - θ) • A w + θ • (1 : Quaternion ℝ)
      let R := fun i =>
        (1 - θ) • (∑ k, M k i • A (r k)) - θ • (∑ k, M k i • A (x k)) +
          (d * M 0 i) • (1 - A w)
      let P' := ‖F‖⁻¹ • F
      let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P', R i⟫_ℝ • P')) * star P')
      (∀ i, α i = ∑ k, M k i • A (y k)) → y = b) ∧
    (y = b → θ = 1 → d = 0 → P = 1 ∧ ∀ i, y i = x i) := by
  intro V D P b
  constructor
  · intro s hs M G H hgram hinv A hA hmul F R P' α hα
    have hframe :=
      the_last_quaternion_ramp_gives_these_same_rows_and_returns_the_identity
        s hs M G H hgram hinv A hA hmul w r x θ d hx
    exact hframe.2.2.1 y hα
  · intro hy hθ hd
    let I : Matrix (Fin 4) (Fin 4) ℝ := 1
    have hgram : Iᵀ * I = ((1 : ℝ) ^ 2) • I := by simp [I]
    have hinv : I * I = 1 := by simp [I]
    let A := LinearIsometryEquiv.refl ℝ (Quaternion ℝ)
    have hend :=
      the_last_quaternion_ramp_gives_these_same_rows_and_returns_the_identity
        1 zero_lt_one I I I hgram hinv A rfl (fun _ _ => rfl) w r x θ d hx
    obtain ⟨hP, hb⟩ := hend.2.2.2 hθ hd
    exact ⟨hP, fun i => congrFun (hy.trans hb) i⟩

/-- Recover the original gauge tests from a single equality of quaternion
rows, using the full tensor value before evaluating any metric direction. -/
theorem one_quaternion_read_recovers_every_original_gauge_test_at_the_outer_end :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let J := S.adjoint
    let g := S.metricData.metric
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ (T T' : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y), 1 < p.1 →
      let z := (p.2.val, r p.1)
      let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
      let q := ASDGeometry.endPoint G e z hp
      ∀ (w : Quaternion ℝ) (r : Fin 4 → Quaternion ℝ) (θ d : ℝ),
      let x : Fin 4 → Quaternion ℝ := fun i => X T p i
      let y : Fin 4 → Quaternion ℝ := fun i => X T' p i
      let V := (1 - θ) • w + θ • (1 : Quaternion ℝ)
      let D := fun k => (1 - θ) • r k - θ • x k +
        (if k = 0 then d else 0) • (1 - w)
      let P := ‖V‖⁻¹ • V
      let b := fun k => -((‖V‖⁻¹ • (D k - ⟪P, D k⟫_ℝ • P)) * star P)
      (∀ s : ℝ, 0 < s →
        ∀ M G H : Matrix (Fin 4) (Fin 4) ℝ,
        Mᵀ * M = (s ^ 2) • G → H * G = 1 →
        ∀ A : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ,
        A 1 = 1 → (∀ a b, A (a * b) = A a * A b) →
        let F := (1 - θ) • A w + θ • (1 : Quaternion ℝ)
        let R := fun i =>
          (1 - θ) • (∑ k, M k i • A (r k)) - θ • (∑ k, M k i • A (x k)) +
            (d * M 0 i) • (1 - A w)
        let P' := ‖F‖⁻¹ • F
        let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P', R i⟫_ℝ • P')) * star P')
        (∀ i, α i = ∑ k, M k i • A (y k)) → y = b) ∧
      (y = b → θ = 1 → d = 0 →
        P = 1 ∧ T q = T' q ∧
          ∀ i : Fin 4, op q (T q (fun _ => v q i)) =
            op q (T' q (fun _ => v q i))) := by
  intro K disk ν omega S hGeom hν e ψ hψ
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let J := S.adjoint
  let g := S.metricData.metric
  let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
    (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
  let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
    actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
  let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
    WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
  refine fun T T' p ht => ?_
  let z := (p.2.val, r p.1)
  let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
  let q := ASDGeometry.endPoint G e z hp
  have hvalue := end_rows_determine_value S hGeom hν e ψ hψ T T' p ht
  refine fun w rows θ d => ?_
  let x : Fin 4 → Quaternion ℝ := fun i => X T p i
  let y : Fin 4 → Quaternion ℝ := fun i => X T' p i
  have hrecovery := recover_rows_and_endpoint w rows x y θ d hvalue.1
  refine ⟨hrecovery.1, ?_⟩
  intro hy hθ hd
  obtain ⟨hP, hrows⟩ := hrecovery.2 hy hθ hd
  have hT : T q = T' q := hvalue.2 hrows
  refine ⟨hP, hT, ?_⟩
  intro i
  rw [hT]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let J := S.adjoint
    let g := S.metricData.metric
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ (T T' : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y), 1 < p.1 →
      let z := (p.2.val, r p.1)
      let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
      let q := ASDGeometry.endPoint G e z hp
      ∀ (w : Quaternion ℝ) (r : Fin 4 → Quaternion ℝ) (θ d : ℝ),
      let x : Fin 4 → Quaternion ℝ := fun i => X T p i
      let y : Fin 4 → Quaternion ℝ := fun i => X T' p i
      let V := (1 - θ) • w + θ • (1 : Quaternion ℝ)
      let D := fun k => (1 - θ) • r k - θ • x k +
        (if k = 0 then d else 0) • (1 - w)
      let P := ‖V‖⁻¹ • V
      let b := fun k => -((‖V‖⁻¹ • (D k - ⟪P, D k⟫_ℝ • P)) * star P)
      (∀ s : ℝ, 0 < s →
        ∀ M G H : Matrix (Fin 4) (Fin 4) ℝ,
        Mᵀ * M = (s ^ 2) • G → H * G = 1 →
        ∀ A : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ,
        A 1 = 1 → (∀ a b, A (a * b) = A a * A b) →
        let F := (1 - θ) • A w + θ • (1 : Quaternion ℝ)
        let R := fun i =>
          (1 - θ) • (∑ k, M k i • A (r k)) - θ • (∑ k, M k i • A (x k)) +
            (d * M 0 i) • (1 - A w)
        let P' := ‖F‖⁻¹ • F
        let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P', R i⟫_ℝ • P')) * star P')
        (∀ i, α i = ∑ k, M k i • A (y k)) → y = b) ∧
      (y = b → θ = 1 → d = 0 →
        P = 1 ∧ T q = T' q ∧
          ∀ i : Fin 4, op q (T q (fun _ => v q i)) =
            op q (T' q (fun _ => v q i))) := one_quaternion_read_recovers_every_original_gauge_test_at_the_outer_end.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionReadRecoversEveryOriginalGaugeTestAtTheOuterEnd
