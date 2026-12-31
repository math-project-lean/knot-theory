import KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereHasItsActualDeterminantNormalizedCharts
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection

noncomputable section
open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff Manifold
open KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup actualFiniteDeckLift)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereDeckSuppliesItsActualAxialSpectralInputs

set_option linter.unusedVariables false in
def ExpectedWholeB2504 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν], 0 < 2 * ell → 2 * ell < ν →
  ∀ (Zr : VectorBundleCore ℝ S4 ASDSectors.SU2Model Bool)
    (Zc : VectorBundleCore ℂ S4 ASDSectors.SU2Model Bool)
    (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (Δ : ASDSectors.SU2Model [⋀^Fin 2]→L[ℂ] ℂ),
    Zr.toFiberBundleCore = Zc.toFiberBundleCore →
    N.Fiber = Zr.Fiber →
    HEq N.totalTopology Zr.toTopologicalSpace →
    HEq N.fiberBundle Zr.fiberBundle →
    HEq N.complexVectorBundle Zc.vectorBundle →
    (∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
    (∀ p, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
    (∀ p, HEq (N.determinant p) Δ) →
    (∀ v w : ASDSectors.SU2Model, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
    (∀ (i j : Bool) (p : S4), p ∈ Zc.baseSet i → p ∈ Zc.baseSet j →
      ∀ v w : ASDSectors.SU2Model,
        Δ ![Zc.coordChange i j p v, Zc.coordChange i j p w] = Δ ![v,w]) →
    let θ := 2 * Real.pi / (ν : ℝ)
    let deckAngle := fun d : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : S4) => RoundS4CyclicGeometry.sphereRotate (deckAngle d) p
    let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
    ∀ (read : ∀ i p, p ∈ Zc.baseSet i → N.Fiber p ≃L[ℂ] ASDSectors.SU2Model)
      (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
    (∀ d i p, p ∈ Zc.baseSet i ↔ move d p ∈ Zc.baseSet i) →
    (∀ d i p (hp : p ∈ Zc.baseSet i) (hm : move d p ∈ Zc.baseSet i) v,
      read i (move d p) hm (lift d p v) =
        Matrix.toEuclideanLin (actualFiniteDeckLift ν ell d : Matrix2) (read i p hp v)) →
    ∃ liftGen : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (RoundS4CyclicGeometry.sphereRotate θ p),
      (∀ p, HEq (liftGen p) (lift gen p)) ∧
      (∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) ∧
      (∀ a : S4,
        let chart := S4LocalTwistedCharts.fundamentalChart N a
        ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
          N.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
            v 0 * w 1 - v 1 * w 0) ∧
      let AxisGeom := ↥RoundS4CyclicGeometry.axis
      let fixedDeck : (p : AxisGeom) → N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber (p : S4) :=
        fun p => Eq.mp
          (congrArg (fun y : S4 => N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber y)
            (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
          (liftGen (p : S4))
      let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
      let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
      ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)),
        fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1

open scoped Matrix InnerProductSpace
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
  (deckGauge circleDiagonal_coe)

private theorem generator_matrix (ν ell : ℕ) [NeZero ν]
    (hPos : 0 < 2 * ell) (hLess : 2 * ell < ν) (hVal : (1 : ZMod ν).val = 1) :
    let θ := 2 * Real.pi / (ν : ℝ)
    (actualFiniteDeckLift ν ell (Multiplicative.ofAdd (1 : ZMod ν)) : Matrix2) =
      !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
         0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))] := by
  let θ : ℝ := 2 * Real.pi / (ν : ℝ)
  let c : Circle := (ASDAdjoint.deckCircle ν 1 ^ ell)⁻¹
  let A : Matrix2 := actualFiniteDeckLift ν ell (Multiplicative.ofAdd (1 : ZMod ν))
  have hCoordinates : A = !![(c : ℂ), 0; 0, (c : ℂ)⁻¹] := by
    change (deckGauge ell (ASDAdjoint.deckCircle ν (Int.ofNat ((1 : ZMod ν).val))) :
      Matrix2) = _
    rw [hVal]
    exact circleDiagonal_coe c
  have hPhase : Circle.exp ((ell : ℝ) * θ) = c⁻¹ := by
    simp [θ, c, ASDAdjoint.deckCircle]
  have hOther : (c : ℂ)⁻¹ = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) := by
    rw [← Circle.coe_inv, ← hPhase, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
    congr 1
    ring
  have hFirst : (c : ℂ) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) := by
    rw [← inv_inv (c : ℂ), hOther, ← Complex.exp_neg]
    congr 1
    ring
  have hOrdered :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection.the_actual_noncentral_deck_generator_has_its_ordered_distinct_pair
      ν ell hPos hLess
  change A = !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
                0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hCoordinates, hFirst]
  · exact hOrdered.2.2.2.2.1
  · exact hOrdered.2.2.2.2.2
  · simp [hCoordinates, hOther]

private theorem matrix_coordinate (M : Matrix2) (v : ASDSectors.SU2Model) (i : Fin 2) :
    (Matrix.toEuclideanLin M v) i = M i 0 * v 0 + M i 1 * v 1 := by
  rw [Matrix.toLpLin_apply]
  change (M *ᵥ v.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem diagonal_on_basis (a b : ℂ) :
    let u := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (Matrix.toEuclideanLin (!![a,0;0,b] : Matrix2) (u 0) = a • u 0) ∧
    (Matrix.toEuclideanLin (!![a,0;0,b] : Matrix2) (u 1) = b • u 1) := by
  dsimp only [OrthonormalBasis.coe_toBasis]
  constructor <;> ext j <;> fin_cases j <;>
    simp [matrix_coordinate, EuclideanSpace.basisFun_apply]

private theorem eigenbasis_of_model_read {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (R : F ≃L[ℂ] ASDSectors.SU2Model) (L : F ≃ₗᵢ[ℂ] F) (a b : ℂ)
    (hRead : ∀ v, R (L v) = Matrix.toEuclideanLin (!![a,0;0,b] : Matrix2) (R v)) :
    ∃ e : Basis (Fin 2) ℂ F, L (e 0) = a • e 0 ∧ L (e 1) = b • e 1 := by
  let u := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let e : Basis (Fin 2) ℂ F := u.map R.symm.toLinearEquiv
  have he (j : Fin 2) : R (e j) = u j := R.apply_symm_apply (u j)
  have hEigen := diagonal_on_basis a b
  refine ⟨e, R.injective ?_, R.injective ?_⟩
  · simpa only [hRead, R.map_smul, he] using hEigen.1
  · simpa only [hRead, R.map_smul, he] using hEigen.2

private theorem eigenbasis_of_chart {N : ASDSectors.NativeSU2Bundle.{0} S4}
    {W : Bool → Set S4}
    (read : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] ASDSectors.SU2Model)
    (i : Bool) {p q r : S4} (hp : p ∈ W i) (hq : q ∈ W i)
    (hMove : q = r) (hFixed : r = p) (L : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q)
    (a b : ℂ)
    (hRead : ∀ v, read i q hq (L v) =
      Matrix.toEuclideanLin (!![a,0;0,b] : Matrix2) (read i p hp v)) :
    let lifted := Eq.mp (congrArg (fun y : S4 => N.Fiber p ≃ₗᵢ[ℂ] N.Fiber y) hMove) L
    let fixed := Eq.mp (congrArg (fun y : S4 => N.Fiber p ≃ₗᵢ[ℂ] N.Fiber y) hFixed) lifted
    ∃ e : Basis (Fin 2) ℂ (N.Fiber p), fixed (e 0) = a • e 0 ∧ fixed (e 1) = b • e 1 := by
  subst r
  subst q
  exact eigenbasis_of_model_read (read i p hp) L a b hRead

private theorem transport_lift_with_spectrum (N : ASDSectors.NativeSU2Bundle.{0} S4)
    {W : Bool → Set S4} (indexAt : S4 → Bool) (cover : ∀ p, p ∈ W (indexAt p))
    (read : ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] ASDSectors.SU2Model)
    (move rotate : S4 → S4)
    (hMove : ∀ p, move p = rotate p)
    (hFixed : ∀ p : ↥RoundS4CyclicGeometry.axis, rotate (p : S4) = (p : S4))
    (lift : ∀ p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move p))
    (hStable : ∀ i p, p ∈ W i → move p ∈ W i)
    (a b : ℂ)
    (hRead : ∀ i p (hp : p ∈ W i) (hm : move p ∈ W i) v,
      read i (move p) hm (lift p v) =
        Matrix.toEuclideanLin (!![a,0;0,b] : Matrix2) (read i p hp v)) :
    ∃ liftGen : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p),
      (∀ p, HEq (liftGen p) (lift p)) ∧
      ∀ p : ↥RoundS4CyclicGeometry.axis,
        let fixed := Eq.mp
          (congrArg (fun y : S4 => N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber y) (hFixed p))
          (liftGen (p : S4))
        ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)),
          fixed (e 0) = a • e 0 ∧ fixed (e 1) = b • e 1 := by
  let lifted (p : S4) : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p) :=
    Eq.mp (congrArg (fun y : S4 => N.Fiber p ≃ₗᵢ[ℂ] N.Fiber y) (hMove p)) (lift p)
  refine ⟨lifted, fun p => cast_heq _ _, ?_⟩
  intro p
  exact eigenbasis_of_chart (N := N) read (indexAt p) (cover p) (hStable _ _ (cover p))
    (hMove p) (hFixed p) (lift p) a b (hRead _ _ _ _)

set_option maxHeartbeats 600000 in
private theorem same_lift_and_spectrum (ν ell : ℕ) [NeZero ν]
    (hPos : 0 < 2 * ell) (hLess : 2 * ell < ν)
    (Zc : VectorBundleCore ℂ S4 ASDSectors.SU2Model Bool)
    (N : ASDSectors.NativeSU2Bundle.{0} S4) :
    let θ := 2 * Real.pi / (ν : ℝ)
    let deckAngle := fun d : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : S4) => RoundS4CyclicGeometry.sphereRotate (deckAngle d) p
    let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
    ∀ (read : ∀ i p, p ∈ Zc.baseSet i → N.Fiber p ≃L[ℂ] ASDSectors.SU2Model)
      (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
    (∀ d i p, p ∈ Zc.baseSet i ↔ move d p ∈ Zc.baseSet i) →
    (∀ d i p (hp : p ∈ Zc.baseSet i) (hm : move d p ∈ Zc.baseSet i) v,
      read i (move d p) hm (lift d p v) =
        Matrix.toEuclideanLin (actualFiniteDeckLift ν ell d : Matrix2) (read i p hp v)) →
    ∃ liftGen : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (RoundS4CyclicGeometry.sphereRotate θ p),
      (∀ p, HEq (liftGen p) (lift gen p)) ∧
      let AxisGeom := ↥RoundS4CyclicGeometry.axis
      let fixedDeck : (p : AxisGeom) → N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber (p : S4) :=
        fun p => Eq.mp
          (congrArg (fun y : S4 => N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber y)
            (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
          (liftGen (p : S4))
      let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
      let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
      ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)),
        fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1 := by
  intro θ deckAngle move gen read lift hStable hRead
  let _ : Fact (1 < ν) := ⟨by omega⟩
  have hVal : (1 : ZMod ν).val = 1 := ZMod.val_one ν
  have hAngle : deckAngle gen = θ := by
    change 2 * Real.pi * (((1 : ZMod ν).val : ℕ) : ℝ) / (ν : ℝ) = θ
    rw [hVal, Nat.cast_one, mul_one]
  have hMove (p : S4) : move gen p = RoundS4CyclicGeometry.sphereRotate θ p :=
    congrArg (fun angle : ℝ => RoundS4CyclicGeometry.sphereRotate angle p) hAngle
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
  have hMatrix : (actualFiniteDeckLift ν ell gen : Matrix2) = !![eigFirst,0;0,eigOther] :=
    generator_matrix ν ell hPos hLess hVal
  exact transport_lift_with_spectrum N Zc.indexAt Zc.mem_baseSet_at read (move gen)
    (RoundS4CyclicGeometry.sphereRotate θ) hMove
    (fun p => RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property) (lift gen)
    (fun i p => (hStable gen i p).mp) eigFirst eigOther
    (fun i p hp hm v => by rw [← hMatrix]; exact hRead gen i p hp hm v)

set_option maxHeartbeats 600000 in
theorem the_same_selected_sphere_deck_supplies_its_actual_axial_spectral_inputs :
    ExpectedWholeB2504 := by
  unfold ExpectedWholeB2504
  intro ν ell _ hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
    hNorm hInner hDetEq hDetModel hTransition θ deckAngle move gen read lift hStable hRead
  obtain ⟨liftGen, hSame, hEigen⟩ := same_lift_and_spectrum ν ell hPos hLess Zc N
    read lift hStable hRead
  have hCharts :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereHasItsActualDeterminantNormalizedCharts.the_original_selected_sphere_has_its_actual_determinant_normalized_charts
  have hDet := hCharts.2 Zr Zc N Δ hCore hFiber hTopology hBundle hComplex hNorm hInner
    hDetEq hDetModel hTransition
  exact ⟨liftGen, hSame, hCharts.1, fun a p hp => (hDet a p hp).2, hEigen⟩


end KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereDeckSuppliesItsActualAxialSpectralInputs
