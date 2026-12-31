import KnotHolonomy.ProofExecution20261113.OriginalTheActualFiberNeedsOnlyThreeCommutatorActionsForTheAngularDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open scoped InnerProductSpace
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 coordinateMatrix)
local notation "H" => HilbertSU2
open KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
open private framed_commutator model_bracket from KnotHolonomy.ProofExecution20261113.OriginalTheActualFiberNeedsOnlyThreeCommutatorActionsForTheAngularDifference
open private read_model from KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualFiberReadRespectsTheAxisBracketAndQuarterTurn

universe u

/-- In dimension two the trace of the square determines the whole
square of a trace-free matrix. The trace here is complex-valued. -/
private theorem twice_square (j : H) :
    toMatrix j * toMatrix j + toMatrix j * toMatrix j =
      Matrix.trace (toMatrix j * toMatrix j) • (1 : Matrix2) := by
  apply Matrix.ext
  intro i l
  fin_cases i <;> fin_cases l <;>
    simp [toMatrix_apply, coordinateMatrix, Matrix.trace,
      Fin.sum_univ_two] <;> ring

private theorem unit_square (j : H) (hj : ‖j‖ = 1) :
    toMatrix j * toMatrix j = -1 := by
  have hs := twice_square j
  have ht : Matrix.trace (toMatrix j * toMatrix j) • (1 : Matrix2) =
      (-2 * ⟪j,j⟫_ℝ : ℝ) • (1 : Matrix2) := by
    rw [trace_product]
    apply Matrix.ext
    intro i l
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [ht, real_inner_self_eq_norm_sq, hj, one_pow, mul_one] at hs
  calc
    toMatrix j * toMatrix j =
        (1 / 2 : ℝ) • (toMatrix j * toMatrix j + toMatrix j * toMatrix j) := by
      (module)
    _ = (1 / 2 : ℝ) • ((-2 : ℝ) • (1 : Matrix2)) := by rw [hs]
    _ = -1 := by
      rw [smul_smul, show (1 / 2 : ℝ) * (-2) = -1 by norm_num, neg_one_smul]

/-- The physical equation is given on individual vectors. Read each
composition on the same vector so the two occurrences of the axis
act on their prescribed sides. -/
private theorem framed_turn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : F ≃ₗᵢ[ℂ] SU2Model)
    (j x z : F →L[ℂ] F) (J X Z : SU2Model →L[ℂ] SU2Model)
    (hj : ∀ w, J w = U (j (U.symm w)))
    (hx : ∀ w, X w = U (x (U.symm w)))
    (hz : ∀ w, Z w = U (z (U.symm w)))
    (h : ∀ t, (2 : ℂ) • z t =
      (x t - x (j t)) + (j (x t) - j (x (j t)))) :
    Z.toLinearMap + Z.toLinearMap =
      (X.toLinearMap - X.toLinearMap.comp J.toLinearMap) +
      (J.toLinearMap.comp X.toLinearMap -
        J.toLinearMap.comp (X.toLinearMap.comp J.toLinearMap)) := by
  apply LinearMap.ext
  intro w
  change Z w + Z w = (X w - X (J w)) + (J (X w) - J (X (J w)))
  have hXJ : X (J w) = U (x (j (U.symm w))) := by
    rw [hx, hj, U.symm_apply_apply]
  have hJX : J (X w) = U (j (x (U.symm w))) := by
    rw [hj, hx, U.symm_apply_apply]
  have hJXJ : J (X (J w)) = U (j (x (j (U.symm w)))) := by
    rw [hj, hXJ, U.symm_apply_apply]
  have hu := congrArg U (h (U.symm w))
  rw [two_smul, map_add, map_add, map_sub, map_sub] at hu
  rw [hJXJ, hJX, hXJ, hx, hz]
  exact hu

private abbrev basis₂ := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

/-- Matrix multiplication in this basis is composition, including the
term where the middle endomorphism is acted on twice. -/
private theorem turn_columns (J X Z : SU2Model →ₗ[ℂ] SU2Model)
    (h : Z + Z = (X - X.comp J) + (J.comp X - J.comp (X.comp J))) :
    let m := LinearMap.toMatrix basis₂ basis₂
    m Z + m Z = (m X - m X * m J) + (m J * m X - m J * (m X * m J)) := by
  intro m
  have ht := congrArg (LinearMap.toMatrix basis₂ basis₂) h
  simp only [map_add, map_sub, LinearMap.toMatrix_comp basis₂ basis₂ basis₂] at ht
  exact ht

/-- Collect the four terms before introducing the real normalization.
This computation does not require the axis to have unit norm. -/
private theorem collect_turn (J X Z : Matrix2)
    (h : Z + Z = (X - X * J) + (J * X - J * (X * J))) :
    Z + Z = ((1 : Matrix2) + J) * X * (1 - J) := by
  calc
    Z + Z = (X - X * J) + (J * X - J * (X * J)) := h
    _ = X * (1 - J) + J * (X * (1 - J)) := by
      rw [mul_sub X, mul_one, mul_sub J]
    _ = (1 + J) * (X * (1 - J)) := by rw [add_mul, one_mul]
    _ = _ := (mul_assoc _ _ _).symm

private theorem normalized_turn (J X Z : Matrix2)
    (h : Z + Z = ((1 : Matrix2) + J) * X * (1 - J)) :
    Z = ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + J)) * X *
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - J)) := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  calc
    Z = (1 / 2 : ℝ) • (Z + Z) := by (module)
    _ = (1 / 2 : ℝ) • (((1 : Matrix2) + J) * X * (1 - J)) := by rw [h]
    _ = _ := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hr]

private theorem model_turn (j x z : ASDAdjoint.AdjointModel)
    (h :
      let J := (ASDAdjoint.AdjointFiber.toEnd SU2Model j).toLinearMap
      let X := (ASDAdjoint.AdjointFiber.toEnd SU2Model x).toLinearMap
      let Z := (ASDAdjoint.AdjointFiber.toEnd SU2Model z).toLinearMap
      Z + Z = (X - X.comp J) + (J.comp X - J.comp (X.comp J))) :
    toMatrix (modelLinearEquiv z) =
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (modelLinearEquiv j))) *
      toMatrix (modelLinearEquiv x) *
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (modelLinearEquiv j))) := by
  apply normalized_turn
  apply collect_turn
  rw [read_model z, read_model x, read_model j]
  exact turn_columns
    (ASDAdjoint.AdjointFiber.toEnd SU2Model j).toLinearMap
    (ASDAdjoint.AdjointFiber.toEnd SU2Model x).toLinearMap
    (ASDAdjoint.AdjointFiber.toEnd SU2Model z).toLinearMap h

theorem the_same_actual_fiber_read_respects_the_axis_bracket_and_quarter_turn :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    ∃ color : ∀ q : P, ASDAdjoint.Fiber E q ≃ₗ[ℝ] HilbertSU2,
    ∀ q : P,
      let V := ASDAdjoint.Fiber E q
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : V => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      let I := color q
      (∀ x y : V, ⟪I x,I y⟫_ℝ = ⟪x,y⟫_ℝ) ∧
      (∀ j : V, ‖j‖ = 1 → toMatrix (I j) * toMatrix (I j) = -1) ∧
      (∀ x y z : V, isC x y z → I z = adjoint (toActual (I x)) (I y)) ∧
      ∀ j x z : V,
        (∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op j t)) + (op j (op x t) - op j (op x (op j t)))) →
        toMatrix (I z) =
          ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (I j))) * toMatrix (I x) *
          ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (I j))) := by
  intro K disk ν omega S W P E
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let frameAt : ∀ q : P, ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel :=
    fun q => frameIsometry E S.adjoint q q
      (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q)
  let readAt : ∀ q : P, ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] H :=
    fun q => (frameAt q).trans modelIdentification.val
  refine ⟨fun q => (readAt q).toLinearEquiv, ?_⟩
  intro q V op isC I
  let τ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hq : q ∈ τ.baseSet :=
    mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := S.adjoint.unitaryFrame q q hq
  let f : V ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel := frameAt q
  have frame (x : V) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (f x) =
        ASDAdjoint.conjugateInFrame E q U x :=
    S.adjoint.frame_conjugation q q hq x
  have action (x : V) (w : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (f x) w =
        U (op x (U.symm w)) := by
    exact congrArg (fun T : SU2Model →L[ℂ] SU2Model => T w) (frame x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact (readAt q).inner_map_map x y
  · intro j hj
    exact unit_square (readAt q j) (((readAt q).norm_map j).trans hj)
  · intro x y z h
    exact model_bracket (f x) (f y) (f z)
      (framed_commutator U (op x) (op y) (op z)
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f x))
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f y))
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f z))
        (action x) (action y) (action z) h)
  · intro j x z h
    exact model_turn (f j) (f x) (f z)
      (framed_turn U (op j) (op x) (op z)
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f j))
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f x))
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f z))
        (action j) (action x) (action z) h)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    ∃ color : ∀ q : P, ASDAdjoint.Fiber E q ≃ₗ[ℝ] HilbertSU2,
    ∀ q : P,
      let V := ASDAdjoint.Fiber E q
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : V => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      let I := color q
      (∀ x y : V, ⟪I x,I y⟫_ℝ = ⟪x,y⟫_ℝ) ∧
      (∀ j : V, ‖j‖ = 1 → toMatrix (I j) * toMatrix (I j) = -1) ∧
      (∀ x y z : V, isC x y z → I z = adjoint (toActual (I x)) (I y)) ∧
      ∀ j x z : V,
        (∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op j t)) + (op j (op x t) - op j (op x (op j t)))) →
        toMatrix (I z) =
          ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (I j))) * toMatrix (I x) *
          ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (I j))) := the_same_actual_fiber_read_respects_the_axis_bracket_and_quarter_turn.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualFiberReadRespectsTheAxisBracketAndQuarterTurn
