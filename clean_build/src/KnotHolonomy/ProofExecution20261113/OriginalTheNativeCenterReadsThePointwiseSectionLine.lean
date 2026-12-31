import KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsBothCenterCurvatures

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped _root_.Topology Matrix ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 159000
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
open KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsBothCenterCurvatures

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNativeCenterReadsThePointwiseSectionLine

universe u

open private actualFrame gamma gamma_basis frameColumn from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private nativeMatrixOnEnd originalInverseChart nativeFrameConjugate_matrix_reads_same_basis from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

private theorem columnAtCenter
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : ASDConfiguration.SmoothSU2Connection E)
    (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv E p
    (∑ i : Fin 4, (J.symm v) i • originalNativeMatrixColumn E A p i x₀) =
      nativeMatrixOnEnd (gamma E A p p v) := by
  intro x₀ J
  let L := nativeMatrixOnEnd.comp
    (referenceFrameCoefficient E A p (originalInverseChart p) x₀)
  have hv : (∑ i : Fin 4, (J.symm v) i • rbasis i) = J.symm v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, rbasis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (J.symm v)
  have hL : (∑ i : Fin 4, (J.symm v) i • L (rbasis i)) = L (J.symm v) := by
    simpa only [map_sum, map_smul] using congrArg L hv
  refine hL.trans ?_
  let q := originalInverseChart p x₀
  have hq : q = p := original_relative_native_actual_center_chart_reads_its_own_point p
  change nativeMatrixOnEnd (gamma E A p q (J (J.symm v))) = _
  rw [J.apply_symm_apply, hq]

private theorem centerDifference
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (A B : ASDConfiguration.SmoothSU2Connection E)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    let x := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv E q
    let U := actualFrame E q q
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map U.symm
    let D := U.symm.conjStarAlgEquiv (gamma E A q q v - gamma E B q q v)
    (∑ l : Fin 4, (J.symm v) l •
      (originalNativeMatrixColumn E A q l x - originalNativeMatrixColumn E B q l x)) =
        LinearMap.toMatrix o.toBasis o.toBasis D.toLinearMap := by
  intro x J U o D
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [columnAtCenter E A q v, columnAtCenter E B q v, ← map_sub]
  exact (nativeFrameConjugate_matrix_reads_same_basis U _).symm

/-- Only the actual frame sections are tested. No additivity or homogeneity
of the putative generator is used at this stage. -/
private theorem onFrameColumns
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (A B : ASDConfiguration.SmoothSU2Connection E)
    (q : ASDGeometry.Complement G)
    (H : E.Fiber q → E.Fiber q) (a : TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (h : ∀ σ v, A.val.val σ q v = B.val.val σ q v + a v • H (σ q))
    (v : TangentSpace (𝓡 4) q) :
    let U := actualFrame E q q
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map U.symm
    let D := U.symm.conjStarAlgEquiv (gamma E A q q v - gamma E B q q v)
    ∀ i, D (o i) = a v • H (o i) := by
  intro U o D i
  change U.symm ((gamma E A q q v - gamma E B q q v)
    (U (U.symm (EuclideanSpace.basisFun (Fin 2) ℂ i)))) =
      a v • H (frameColumn E q i q)
  rw [U.apply_symm_apply, _root_.sub_apply, gamma_basis, gamma_basis]
  change U.symm (U (A.val.val (frameColumn E q i) q v) -
    U (B.val.val (frameColumn E q i) q v)) = _
  rw [← map_sub, U.symm_apply_apply, h, add_sub_cancel_left]

section BasisRead
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def readColumns (o : Basis (Fin 2) ℂ V) (H : V → V) : RankMatrix :=
  fun i j => o.repr (H (o j)) i

private theorem readLinear (o : Basis (Fin 2) ℂ V) (H : V → V)
    (L : V →ₗ[ℂ] V) (hL : ∀ w, L w = H w) :
    readColumns o H = LinearMap.toMatrix o o L := by
  apply Matrix.ext
  intro i j
  simp only [readColumns, LinearMap.toMatrix_apply, hL]

private theorem readScaled [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (o : Basis (Fin 2) ℂ V) (H : V → V)
    (D : V →ₗ[ℂ] V) (r : ℝ) (h : ∀ j, D (o j) = r • H (o j)) :
    LinearMap.toMatrix o o D = r • readColumns o H := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply, h]
  exact congrArg (fun c : Fin 2 →₀ ℂ => c i)
    (map_smul (o.repr.toLinearMap.restrictScalars ℝ) r (H (o j)))

private theorem readSquare (o : Basis (Fin 2) ℂ V) (H : V → V)
    (L : V →ₗ[ℂ] V) (hL : ∀ w, L w = H w) (hsq : ∀ w, H (H w) = -w) :
    readColumns o H * readColumns o H = -1 := by
  have hLL : L * L = -(1 : Module.End ℂ V) := by
    apply LinearMap.ext
    intro w
    change L (L w) = -w
    rw [hL, hL, hsq]
  rw [readLinear o H L hL, ← LinearMap.toMatrix_mul, hLL, map_neg,
    LinearMap.toMatrix_one]

end BasisRead

/-- A matrix giving the action in a second frame determines a linear
operator on the fiber. Transport the action, not the entries. -/
private theorem linearActionFromCoordinates
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (C : V ≃ₗ[ℂ] SU2Model) (T : RankMatrix) (H : V → V)
    (h : ∀ w, T *ᵥ (fun k => C w k) = (fun k => C (H w) k)) :
    ∃ L : V →ₗ[ℂ] V, ∀ w, L w = H w := by
  let c : V →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun w k => C w k
      map_add' := by
        intro v w
        exact congrArg (fun z : SU2Model => fun k => z k) (map_add C v w)
      map_smul' := by
        intro r w
        exact congrArg (fun z : SU2Model => fun k => z k) (map_smul C r w) }
  have hc : Function.Injective c := by
    intro v w hvw
    apply C.injective
    apply PiLp.ext
    intro i
    exact congrFun hvw i
  have hT (v : V) : T *ᵥ c v = c (H v) := h v
  have hadd (v w : V) : H (v + w) = H v + H w := by
    apply hc
    calc
      c (H (v + w)) = T *ᵥ c (v + w) := (hT _).symm
      _ = T *ᵥ (c v + c w) := by rw [map_add]
      _ = T *ᵥ c v + T *ᵥ c w := Matrix.mulVec_add _ _ _
      _ = c (H v + H w) := by rw [hT, hT, map_add]
  have hscale (r : ℂ) (v : V) : H (r • v) = r • H v := by
    apply hc
    calc
      c (H (r • v)) = T *ᵥ c (r • v) := (hT _).symm
      _ = T *ᵥ (r • c v) := by rw [map_smul]
      _ = r • (T *ᵥ c v) := Matrix.mulVec_smul _ _ _
      _ = c (r • H v) := by rw [hT, map_smul]
  let L : V →ₗ[ℂ] V :=
    { toFun := H
      map_add' := hadd
      map_smul' := hscale }
  exact ⟨L, fun _ => rfl⟩

/-- Read the same operator in the center basis. This equality is tested
against all vectors, not only the individual frame columns. -/
private theorem readAction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (o : Basis (Fin 2) ℂ V) (H : V → V)
    (L : V →ₗ[ℂ] V) (hL : ∀ w, L w = H w) (w : V) :
    readColumns o H *ᵥ (fun i => o.repr w i) = (fun i => o.repr (H w) i) := by
  rw [readLinear o H L hL, ← hL w]
  exact LinearMap.toMatrix_mulVec_repr o o L w

section Products
variable {W : Type*} (P : W → RankMatrix) (a : W → ℝ) (M : RankMatrix)

private theorem commuteOnLine (h : ∀ v, P v = a v • M) (v w : W) :
    P v * P w = P w * P v := by
  rw [h v, h w, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_comm (a v)]

private theorem productOnLine (h : ∀ v, P v = a v • M) (hsq : M * M = -1)
    (v w : W) :
    P v * P w = (a v * a w) • (-1 : RankMatrix) := by
  rw [h v, h w, smul_mul_assoc, mul_smul_comm, smul_smul, hsq]

private theorem normalizedTrace (hsq : M * M = -1) :
    Matrix.trace (M * M) = -2 := by
  rw [hsq]
  norm_num [Matrix.trace, Fin.sum_univ_two]

private theorem traceOnLine (h : ∀ v, P v = a v • M) (hsq : M * M = -1)
    (v w : W) :
    (Matrix.trace (P v * P w)).re = -2 * (a v * a w) := by
  have ht := normalizedTrace M hsq
  rw [hsq] at ht
  rw [productOnLine P a M h hsq v w, Matrix.trace_smul, ht, Complex.smul_re, smul_eq_mul]
  norm_num
  ring

private theorem kernelOnLine (h : ∀ v, P v = a v • M) (hsq : M * M = -1)
    (v : W) : P v = 0 ↔ a v = 0 := by
  constructor
  · intro hv
    have hh := traceOnLine P a M h hsq v v
    rw [hv, zero_mul, Matrix.trace_zero, Complex.zero_re] at hh
    by_contra hne
    nlinarith [sq_pos_of_ne_zero hne]
  · intro hv
    rw [h, hv, zero_smul]

private theorem recoverCoefficient (h : ∀ v, P v = a v • M) (hsq : M * M = -1)
    (v : W) :
    (Matrix.trace (P v * M)).re = -2 * a v := by
  rw [h, smul_mul_assoc, Matrix.trace_smul, normalizedTrace M hsq, Complex.smul_re, smul_eq_mul]
  norm_num
  ring

private theorem equalOnLine
    (h : ∀ v, P v = a v • M)
    (hsq : M * M = -1)
    (v w : W) :
    P v = P w ↔ a v = a w := by
  constructor
  · intro hvw
    have hv := recoverCoefficient P a M h hsq v
    have hw := recoverCoefficient P a M h hsq w
    rw [hvw, hw] at hv
    linarith
  · intro hav
    rw [h v, h w, hav]

end Products

/-- The coefficient read on an arbitrary tangent is formed with the inverse
of the actual chart differential. Its distinguished generator is fixed
by frame columns even at a zero of the one-form. -/
theorem theNativeCenterReadsThePointwiseSectionLine :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (A B : ASDConfiguration.SmoothSU2Connection E)
    (q : ASDGeometry.Complement G)
    (H : E.Fiber q → E.Fiber q) (a : TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ σ v, A.val.val σ q v = B.val.val σ q v + a v • H (σ q)) →
    let x := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv E q
    let A₀ := originalNativeMatrixColumn E A q
    let B₀ := originalNativeMatrixColumn E B q
    let P := fun v : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm v) l • (A₀ l x - B₀ l x)
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map
      (show E.Fiber q ≃ₗᵢ[ℂ] SU2Model from
        KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrame
          E q.val q.val).symm
    ∃ M : RankMatrix,
      (∀ v, P v = a v • M) ∧
      (∀ i j, M i j = o.toBasis.repr (H (o j)) i) ∧
      (∀ v w, P v * P w = P w * P v) ∧
      (∀ v w, P (v + w) = P v + P w) ∧
      (∀ (r : ℝ) v, P (r • v) = r • P v) ∧
      (∀ v, a v = 0 → P v = 0) ∧
      (∀ v, a v ≠ 0 → M = (a v)⁻¹ • P v) ∧
      (∀ N : RankMatrix, (∀ v, P v = a v • N) → (∃ v, a v ≠ 0) → M = N) ∧
      ∀ (C : E.Fiber q ≃ₗ[ℂ] SU2Model) (T : RankMatrix),
      (∀ w, T *ᵥ (fun k => C w k) = (fun k => C (H w) k)) →
      (∀ w, M *ᵥ (fun i => o.toBasis.repr w i) =
        (fun i => o.toBasis.repr (H w) i)) ∧
      ((∀ w, H (H w) = -w) →
        M * M = -1 ∧
        Matrix.trace (M * M) = -2 ∧
        (∀ v w, P v * P w = (a v * a w) • (-1 : RankMatrix)) ∧
        (∀ v w, (Matrix.trace (P v * P w)).re = -2 * (a v * a w)) ∧
        (∀ v, P v = 0 ↔ a v = 0) ∧
        (∀ v w, P v = P w ↔ a v = a w) ∧
        (∀ v, (Matrix.trace (P v * M)).re = -2 * a v)) := by
  intro K d G E A B q H a h x J A₀ B₀ P o
  let M := readColumns o.toBasis H
  have hP (v : TangentSpace (𝓡 4) q) : P v = a v • M := by
    let U := actualFrame E q q
    let D := U.symm.conjStarAlgEquiv (gamma E A q q v - gamma E B q q v)
    have hD : ∀ i, D.toLinearMap (o.toBasis i) = a v • H (o.toBasis i) :=
      onFrameColumns E A B q H a h v
    exact (centerDifference E A B q v).trans
      (readScaled o.toBasis H D.toLinearMap (a v) hD)
  have recover (v : TangentSpace (𝓡 4) q) (hv : a v ≠ 0) :
      M = (a v)⁻¹ • P v := by
    rw [hP, smul_smul, inv_mul_cancel₀ hv, one_smul]
  refine ⟨M, hP, fun _ _ => rfl, commuteOnLine P a M hP, ?_, ?_, ?_,
    recover, ?_, ?_⟩
  · intro v w
    rw [hP, map_add, add_smul, hP v, hP w]
  · intro r v
    rw [hP, map_smul, smul_eq_mul, mul_smul, hP v]
  · intro v hv
    rw [hP, hv, zero_smul]
  · intro N hN hv
    obtain ⟨v, hne⟩ := hv
    rw [recover v hne, hN, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · intro C T hT
    obtain ⟨L, hL⟩ := linearActionFromCoordinates C T H hT
    refine ⟨readAction o.toBasis H L hL, ?_⟩
    intro hH
    have hsq : M * M = -1 := readSquare o.toBasis H L hL hH
    exact ⟨hsq, normalizedTrace M hsq, productOnLine P a M hP hsq,
      traceOnLine P a M hP hsq, kernelOnLine P a M hP hsq,
      equalOnLine P a M hP hsq, recoverCoefficient P a M hP hsq⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (A B : ASDConfiguration.SmoothSU2Connection E)
    (q : ASDGeometry.Complement G)
    (H : E.Fiber q → E.Fiber q) (a : TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ σ v, A.val.val σ q v = B.val.val σ q v + a v • H (σ q)) →
    let x := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv E q
    let A₀ := originalNativeMatrixColumn E A q
    let B₀ := originalNativeMatrixColumn E B q
    let P := fun v : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm v) l • (A₀ l x - B₀ l x)
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map
      (show E.Fiber q ≃ₗᵢ[ℂ] SU2Model from
        KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrame
          E q.val q.val).symm
    ∃ M : RankMatrix,
      (∀ v, P v = a v • M) ∧
      (∀ i j, M i j = o.toBasis.repr (H (o j)) i) ∧
      (∀ v w, P v * P w = P w * P v) ∧
      (∀ v w, P (v + w) = P v + P w) ∧
      (∀ (r : ℝ) v, P (r • v) = r • P v) ∧
      (∀ v, a v = 0 → P v = 0) ∧
      (∀ v, a v ≠ 0 → M = (a v)⁻¹ • P v) ∧
      (∀ N : RankMatrix, (∀ v, P v = a v • N) → (∃ v, a v ≠ 0) → M = N) ∧
      ∀ (C : E.Fiber q ≃ₗ[ℂ] SU2Model) (T : RankMatrix),
      (∀ w, T *ᵥ (fun k => C w k) = (fun k => C (H w) k)) →
      (∀ w, M *ᵥ (fun i => o.toBasis.repr w i) =
        (fun i => o.toBasis.repr (H w) i)) ∧
      ((∀ w, H (H w) = -w) →
        M * M = -1 ∧
        Matrix.trace (M * M) = -2 ∧
        (∀ v w, P v * P w = (a v * a w) • (-1 : RankMatrix)) ∧
        (∀ v w, (Matrix.trace (P v * P w)).re = -2 * (a v * a w)) ∧
        (∀ v, P v = 0 ↔ a v = 0) ∧
        (∀ v w, P v = P w ↔ a v = a w) ∧
        (∀ v, (Matrix.trace (P v * M)).re = -2 * a v)) := theNativeCenterReadsThePointwiseSectionLine.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheNativeCenterReadsThePointwiseSectionLine
