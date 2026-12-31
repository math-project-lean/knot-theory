import KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAdjointDirectionsGiveTheSameExactExteriorCancellation
import KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame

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
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAdjointDirectionsGiveTheSameExactExteriorCancellation
local notation "H" => HilbertSU2

open KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
open private read_model read_product from KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFiberNeedsOnlyThreeCommutatorActionsForTheAngularDifference

universe u

/-- Read the three actions in one unitary frame. The product order is
fixed by testing each action on the same vector. -/
private theorem framed_commutator
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : F ≃ₗᵢ[ℂ] SU2Model)
    (x y z : F →L[ℂ] F) (X Y Z : SU2Model →L[ℂ] SU2Model)
    (hx : ∀ w, X w = U (x (U.symm w)))
    (hy : ∀ w, Y w = U (y (U.symm w)))
    (hz : ∀ w, Z w = U (z (U.symm w)))
    (h : ∀ a, z a = x (y a) - y (x a)) :
    Z.toLinearMap =
      X.toLinearMap.comp Y.toLinearMap - Y.toLinearMap.comp X.toLinearMap := by
  apply LinearMap.ext
  intro w
  change Z w = X (Y w) - Y (X w)
  rw [hz, h, map_sub, hx (Y w), hy (X w), hx w, hy w,
    U.symm_apply_apply, U.symm_apply_apply]

/-- The matrix description of the Hilbert bracket is faithful. -/
private theorem identify_bracket (x y z : H)
    (h : toMatrix z = toMatrix x * toMatrix y - toMatrix y * toMatrix x) :
    z = adjoint (toActual x) y := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix z = toMatrix (adjoint (toActual x) y)
  rw [toMatrix_adjoint, toActual_coe]
  exact h

private theorem model_bracket (x y z : ASDAdjoint.AdjointModel)
    (h : (ASDAdjoint.AdjointFiber.toEnd SU2Model z).toLinearMap =
      (ASDAdjoint.AdjointFiber.toEnd SU2Model x).toLinearMap.comp
        (ASDAdjoint.AdjointFiber.toEnd SU2Model y).toLinearMap -
      (ASDAdjoint.AdjointFiber.toEnd SU2Model y).toLinearMap.comp
        (ASDAdjoint.AdjointFiber.toEnd SU2Model x).toLinearMap) :
    modelLinearEquiv z =
      adjoint (toActual (modelLinearEquiv x)) (modelLinearEquiv y) := by
  apply identify_bracket
  rw [read_product x y, read_product y x, read_model z, h, map_sub]

/-- Transport only the algebraic data at the point, retaining the
inner product used to define the angular coefficient. -/
private theorem transport_angular_difference
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] H) (j n A B X Y D : F) (α β : ℝ)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1)
    (hX : e X = adjoint (toActual (e n)) (e A))
    (hY : e Y = adjoint (toActual (e n)) (e B))
    (hD : e (β • n - α • j - D) = adjoint (toActual (e A)) (e B)) :
    let c := ⟪n, j⟫_ℝ
    let u := n + j
    let db := ⟪X, B⟫_ℝ - ⟪Y, A⟫_ℝ + ⟪u, D⟫_ℝ
    |⟪X, j⟫_ℝ| ≤ 2 * ‖A‖ ∧
    (1 + c ≠ 0 →
      (1 + c)⁻¹ * db - ((1 + c)⁻¹) ^ 2 *
        (⟪X, j⟫_ℝ * ⟪u, B⟫_ℝ - ⟪Y, j⟫_ℝ * ⟪u, A⟫_ℝ) = β - α) := by
  have hj' : ‖e j‖ = 1 := (e.norm_map j).trans hj
  have hn' : ‖e n‖ = 1 := (e.norm_map n).trans hn
  have hcurv :
      e D + adjoint (toActual (e A)) (e B) = β • e n - α • e j := by
    rw [← hD, map_sub, map_sub, map_smul, map_smul, add_comm, sub_add_cancel]
  have ha :=
    (the_two_unit_adjoint_directions_give_the_same_exact_exterior_cancellation
      (e j) (e n) (e A) (e B)).2.2 hj' hn'
  have hbound : |⟪adjoint (toActual (e n)) (e A), e j⟫_ℝ| ≤ 2 * ‖e A‖ :=
    ha.2.2.1
  have hdiff := (ha.2.2.2.2 α β (e D) hcurv).2
  change 1 + ⟪e n, e j⟫_ℝ ≠ 0 →
      (1 + ⟪e n, e j⟫_ℝ)⁻¹ *
        (⟪adjoint (toActual (e n)) (e A), e B⟫_ℝ -
          ⟪adjoint (toActual (e n)) (e B), e A⟫_ℝ + ⟪e n + e j, e D⟫_ℝ) -
      ((1 + ⟪e n, e j⟫_ℝ)⁻¹) ^ 2 *
        (⟪adjoint (toActual (e n)) (e A), e j⟫_ℝ * ⟪e n + e j, e B⟫_ℝ -
         ⟪adjoint (toActual (e n)) (e B), e j⟫_ℝ * ⟪e n + e j, e A⟫_ℝ) =
      β - α at hdiff
  rw [← hX, e.inner_map_map, e.norm_map] at hbound
  rw [← hX, ← hY, ← map_add e n j] at hdiff
  simp only [e.inner_map_map] at hdiff
  exact ⟨hbound, hdiff⟩

theorem the_actual_fiber_needs_only_three_commutator_actions_for_the_angular_difference :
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
    ∀ q : P,
      let V := ASDAdjoint.Fiber E q
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : V => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ (j n A B X Y D : V) (α β : ℝ),
        ‖j‖ = 1 → ‖n‖ = 1 →
        isC n A X → isC n B Y → isC A B (β • n - α • j - D) →
        let c := ⟪n, j⟫_ℝ
        let u := n + j
        let db := ⟪X, B⟫_ℝ - ⟪Y, A⟫_ℝ + ⟪u, D⟫_ℝ
        |⟪X, j⟫_ℝ| ≤ 2 * ‖A‖ ∧
        (1 + c ≠ 0 →
          (1 + c)⁻¹ * db - ((1 + c)⁻¹) ^ 2 *
            (⟪X, j⟫_ℝ * ⟪u, B⟫_ℝ - ⟪Y, j⟫_ℝ * ⟪u, A⟫_ℝ) = β - α) := by
  intro K disk ν omega S W P E q V op isC j n A B X Y D α β hj hn hX hY hD c u db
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
  let τ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hq : q ∈ τ.baseSet :=
    mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := S.adjoint.unitaryFrame q q hq
  let f : V ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel :=
    frameIsometry E S.adjoint q q hq
  let e : V ≃ₗᵢ[ℝ] H := f.trans modelIdentification.val
  have frame (x : V) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (f x) =
        ASDAdjoint.conjugateInFrame E q U x :=
    S.adjoint.frame_conjugation q q hq x
  have action (x : V) (w : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (f x) w =
        U (op x (U.symm w)) := by
    exact congrArg (fun T : SU2Model →L[ℂ] SU2Model => T w) (frame x)
  have read (x y z : V) (h : isC x y z) :
      e z = adjoint (toActual (e x)) (e y) := by
    exact model_bracket (f x) (f y) (f z)
      (framed_commutator U (op x) (op y) (op z)
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f x))
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f y))
        (ASDAdjoint.AdjointFiber.toEnd SU2Model (f z))
        (action x) (action y) (action z) h)
  exact transport_angular_difference e j n A B X Y D α β hj hn
    (read n A X hX) (read n B Y hY) (read A B _ hD)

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
    ∀ q : P,
      let V := ASDAdjoint.Fiber E q
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : V => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ (j n A B X Y D : V) (α β : ℝ),
        ‖j‖ = 1 → ‖n‖ = 1 →
        isC n A X → isC n B Y → isC A B (β • n - α • j - D) →
        let c := ⟪n, j⟫_ℝ
        let u := n + j
        let db := ⟪X, B⟫_ℝ - ⟪Y, A⟫_ℝ + ⟪u, D⟫_ℝ
        |⟪X, j⟫_ℝ| ≤ 2 * ‖A‖ ∧
        (1 + c ≠ 0 →
          (1 + c)⁻¹ * db - ((1 + c)⁻¹) ^ 2 *
            (⟪X, j⟫_ℝ * ⟪u, B⟫_ℝ - ⟪Y, j⟫_ℝ * ⟪u, A⟫_ℝ) = β - α) := the_actual_fiber_needs_only_three_commutator_actions_for_the_angular_difference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFiberNeedsOnlyThreeCommutatorActionsForTheAngularDifference
