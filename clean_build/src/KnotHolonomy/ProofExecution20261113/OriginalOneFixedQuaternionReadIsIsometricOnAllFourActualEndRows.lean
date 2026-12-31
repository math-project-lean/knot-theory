import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRescaledTransportKillsTheQuaternionTimeRow
import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointNorm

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
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open private recover_lie from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualRescaledTransportKillsTheQuaternionTimeRow
open private actualNativeColourFromSameFramedAction from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
open private endMatrix endMatrix_mem endMatrix_action matrixAction from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows

universe u

attribute [local instance] LieRing.ofAssociativeRing

private theorem hilbert_read_norm
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ))
    (h : SU2HilbertTrace.HilbertSU2) :
    ‖ψ (SU2HilbertTrace.toMatrix h)‖ = ‖h‖ := by
  obtain ⟨ρ, _, hρ, _, _, _, _, _, htrace, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 su2.zero_mem su2.zero_mem
  let A := SU2HilbertTrace.toMatrix h
  have hA : A ∈ su2 := (SU2HilbertTrace.toActual h).property
  have hinv := recover_lie ρ ψ hρ hψ A hA
  have hstar : star A = -A := by
    rw [Matrix.star_eq_conjTranspose]
    exact ((mem_su2 A).mp hA).1
  have heq := htrace (ψ A) (ψ A)
  rw [hinv, hstar, neg_mul, Matrix.trace_neg, Complex.neg_re,
    real_inner_self_eq_norm_sq] at heq
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    (heq.symm.trans (SU2HilbertTrace.neg_trace_square_re h))

private theorem norm_of_four_rows
    (η : SU2HilbertTrace.HilbertSU2 →L[ℝ] Quaternion ℝ)
    (hη : ∀ h, ‖η h‖ = ‖h‖)
    (w : PiLp 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2)) :
    ‖(WithLp.toLp 2 (fun i : Fin 4 => η (w i)) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [hη]

private theorem literal_action
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G e z hp
      ∀ (a : ASDAdjoint.Fiber E q) (v : E.Fiber q),
        matrixAction (SU2HilbertTrace.toMatrix
          (AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear E e q a)))
          (ASDReference.endCoefficient E e q v) =
        ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ a v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro z hp a v
  let q := ASDGeometry.endPoint G e z hp
  let B : su2 := ⟨endMatrix E e z hp a, endMatrix_mem E e z hp a⟩
  have h := actualNativeColourFromSameFramedAction E e z hp a B
    (endMatrix_action E e z hp a)
  have hread : SU2HilbertTrace.toMatrix
      (AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E e q a)) = (B : Matrix2) :=
    (congrArg SU2HilbertTrace.toMatrix h).trans (SU2HilbertTrace.toMatrix_symm B)
  rw [hread]
  exact endMatrix_action E e z hp a v

theorem one_fixed_quaternion_read_is_isometric_on_all_four_actual_end_rows :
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
    (∀ h, ‖η h‖ = ‖h‖) ∧
    ∀ T : ASDAdjoint.CovariantTensor E 1,
      (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → Continuous (X T)) ∧
      ∀ (p : ℝ × Y) (_ht : 1 < p.1),
      let z := (p.2.val, r p.1)
      let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
      let q := ASDGeometry.endPoint G e z hp
      ‖X T p‖ = ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)‖ ∧
      ∀ i : Fin 4,
        let a := T q (fun _ => actualEndMetricFrame S e z hp 1 i)
        let A := SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E e q a))
        X T p i = ψ A ∧
        ∀ v : E.Fiber q, matrixAction A (ASDReference.endCoefficient E e q v) =
          ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ a v) := by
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
  have hη : ∀ h, ‖η h‖ = ‖h‖ := hilbert_read_norm ψ hψ
  refine ⟨hη, ?_⟩
  intro T
  constructor
  · intro hT
    have hr : Continuous r := (continuous_const.max continuous_id).subtype_mk _
    have hc : Continuous (actualEndRankOneCoefficients E e (ν : ℝ) 1 T) :=
      (original_rank_one_end_coefficients_are_jointly_smooth
        E S.adjoint e hν.ne' 1 T hT).continuous
    have hrow : Continuous (row T) :=
      hc.comp (continuous_snd.prodMk (hr.comp continuous_fst))
    have hi (i : Fin 4) : Continuous (fun p => η (row T p i)) :=
      η.continuous.comp ((PiLp.continuous_apply 2 _ i).comp hrow)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Quaternion ℝ)).comp
      (continuous_pi hi)
  intro p ht
  let z := (p.2.val, r p.1)
  let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
  let q := ASDGeometry.endPoint G e z hp
  constructor
  · have ht' : 1 < (r p.1).val := ht.trans_le (le_max_right 1 p.1)
    have hn := same_original_joint_end_coefficients_have_the_exact_native_metric_norm
      S hGeom hν e 1 T (p.2, ⟨(r p.1).val, ht'⟩)
    exact (norm_of_four_rows η hη (row T p)).trans hn
  intro i
  let v : Fin 1 → TangentSpace (𝓡 4) q := fun _ => actualEndMetricFrame S e z hp 1 i
  let a := T q v
  let I : ASDAdjoint.AdjointModel → SU2HilbertTrace.HilbertSU2 :=
    AdjointModelIdentification.modelIdentification.val
  have hraw (j : Fin 4) :
      row T p j = I (originalActualAdjointEndCoefficient E e q
        (T q (fun _ => actualEndMetricFrame S e z hp 1 j))) := by
    cases j using Fin.cases with
    | zero =>
      exact actualEndRankOneCoefficients_apply E e (ν : ℝ) 1 T (p.2, r p.1) 0
    | succ k =>
      exact actualEndRankOneCoefficients_apply E e (ν : ℝ) 1 T (p.2, r p.1) k.succ
  have hrow : row T p i = I (originalActualAdjointEndCoefficientLinear E e q a) := by
    calc
      row T p i = I (originalActualAdjointEndCoefficient E e q a) :=
        hraw i
      _ = I (originalActualAdjointEndCoefficientLinear E e q a) :=
        (congrArg I (original_actual_adjoint_end_coefficient_linear_full_value
          E e q a)).symm
  exact ⟨congrArg η hrow, literal_action E e z hp a⟩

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
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    (∀ h, ‖η h‖ = ‖h‖) ∧
    ∀ T : ASDAdjoint.CovariantTensor E 1,
      (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → Continuous (X T)) ∧
      ∀ (p : ℝ × Y) (_ht : 1 < p.1),
      let z := (p.2.val, r p.1)
      let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
      let q := ASDGeometry.endPoint G e z hp
      ‖X T p‖ = ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)‖ ∧
      ∀ i : Fin 4,
        let a := T q (fun _ => actualEndMetricFrame S e z hp 1 i)
        let A := SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E e q a))
        X T p i = ψ A ∧
        ∀ v : E.Fiber q, matrixAction A (ASDReference.endCoefficient E e q v) =
          ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ a v) := one_fixed_quaternion_read_is_isometric_on_all_four_actual_end_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
