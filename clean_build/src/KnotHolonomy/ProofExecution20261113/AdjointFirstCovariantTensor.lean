import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.FiniteTensoriality

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "ADJOINT_FIRST_COVARIANT_TENSOR:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.CovariantSobolev
universe u v
variable {n p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {V : M → Type v} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

omit [IsManifold (𝓡 n) ∞ M] in
/-- Exact section-level scalar linearity in one original tensor slot. -/
theorem tensorEvaluation_update_smul
    (T : Tensor (n := n) (V := V) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (f : M → ℝ) (Z : VectorField (n := n) (M := M)) :
    (fun x => T x (fun j => (Function.update Y i (f • Z)) j x)) =
      f • (fun x => T x (fun j => (Function.update Y i Z) j x)) := by
  funext x
  have h1 : (fun j => (Function.update Y i (f • Z)) j x) =
      Function.update (fun j => Y j x) i (f x • Z x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have h2 : (fun j => (Function.update Y i Z) j x) =
      Function.update (fun j => Y j x) i (Z x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  change T x _ = f x • T x _
  rw [h1, h2, ContinuousMultilinearMap.map_update_smul]

omit [IsManifold (𝓡 n) ∞ M] in
/-- Exact section-level additivity in one original tensor slot. -/
theorem tensorEvaluation_update_add
    (T : Tensor (n := n) (V := V) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (Z W : VectorField (n := n) (M := M)) :
    (fun x => T x (fun j => (Function.update Y i (Z + W)) j x)) =
      (fun x => T x (fun j => (Function.update Y i Z) j x)) +
      (fun x => T x (fun j => (Function.update Y i W) j x)) := by
  funext x
  have h1 : (fun j => (Function.update Y i (Z + W)) j x) =
      Function.update (fun j => Y j x) i (Z x + W x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have h2 : (fun j => (Function.update Y i Z) j x) =
      Function.update (fun j => Y j x) i (Z x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have h3 : (fun j => (Function.update Y i W) j x) =
      Function.update (fun j => Y j x) i (W x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  change T x _ = T x _ + T x _
  rw [h1, h2, h3, ContinuousMultilinearMap.map_update_add]

run_cmd Lean.logInfo "ADJOINT_FIRST_COVARIANT_TENSOR:SLOT_IDENTITIES_DRAFT_NOT_PASS"

section Construction
universe w
variable (F : Type w) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
variable (hEval : ∀ {p : ℕ} (T : Tensor (n := n) (V := V) p), SmoothTensor F T →
  ∀ (q : M) (Y : Fin p → VectorField (n := n) (M := M)),
  (∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
    (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q) →
  MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
    (fun x => (⟨x, T x (fun j => Y j x)⟩ : TotalSpace F V)) q)
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor

include hEval in
/-- Actual coefficient-connection Leibniz rule in an old tensor slot. -/
theorem connectionEvaluation_update_smul
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Z X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    A (fun x => T x (fun j => (Function.update Y i (f • Z)) j x)) q (X q) =
      f q • A (fun x => T x (fun j => (Function.update Y i Z) j x)) q (X q) +
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
        ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))) •
          T q (fun j => (Function.update Y i Z) j q) := by
  have hσ := hEval T hT q (Function.update Y i Z) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hZ
    · simpa [Function.update, hj] using hY j)
  rw [tensorEvaluation_update_smul T Y i f Z,
    A.isCovariantDerivativeOnUniv.leibniz hσ hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, mvfderiv]
  rfl

include hEval in
/-- Actual coefficient-connection additivity in an old tensor slot. -/
theorem connectionEvaluation_update_add
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (Z W X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) q) :
    A (fun x => T x (fun j => (Function.update Y i (Z + W)) j x)) q (X q) =
      A (fun x => T x (fun j => (Function.update Y i Z) j x)) q (X q) +
      A (fun x => T x (fun j => (Function.update Y i W) j x)) q (X q) := by
  have hσ := hEval T hT q (Function.update Y i Z) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hZ
    · simpa [Function.update, hj] using hY j)
  have hτ := hEval T hT q (Function.update Y i W) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hW
    · simpa [Function.update, hj] using hY j)
  rw [tensorEvaluation_update_add T Y i Z W,
    A.isCovariantDerivativeOnUniv.add hσ hτ]
  simp only [add_apply]

/-- The original LC correction sum produces the one required Leibniz term. -/
theorem correction_update_smul (g : SmoothMetric (n := n) M) (q : M)
    (T : Tensor (n := n) (V := V) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Z X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (f • Z)) j
      (leviCivitaFormula g ((Function.update Y i (f • Z)) j) X)) k q)) =
    f q • (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i Z) j
      (leviCivitaFormula g ((Function.update Y i Z) j) X)) k q)) +
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
      ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))) •
      T q (fun k => (Function.update Y i Z) k q) := by
  classical
  let v : Fin p → TangentSpace (𝓡 n) q := fun j => (Function.update Y i Z) j q
  let w : Fin p → TangentSpace (𝓡 n) q := fun j =>
    leviCivitaFormula g ((Function.update Y i Z) j) X q
  let d : ℝ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
    ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))
  have hv : (fun j => (Function.update Y i (f • Z)) j q) =
      Function.update v i (f q • v i) := by
    funext j
    by_cases hj : j = i <;> simp [v, Function.update, hj]
  have hw (j : Fin p) :
      leviCivitaFormula g ((Function.update Y i (f • Z)) j) X q =
        if j = i then f q • w j + d • v i else w j := by
    by_cases hj : j = i
    · subst j
      simpa [v, w, d, Function.update] using leviCivitaFormula_smul g q f hf Z X hZ
    · simp [w, Function.update, hj]
  have hs : (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (f • Z)) j
      (leviCivitaFormula g ((Function.update Y i (f • Z)) j) X)) k q)) =
      ∑ j : Fin p, T q (Function.update (Function.update v i (f q • v i)) j
        (if j = i then f q • w j + d • v i else w j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate, hv, hw]
  rw [hs, FirstCovariantTensor.correction_scale_algebra (V q) q (T q) v w i (f q) d]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [update_evaluate]

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CORRECTION_ACTUAL_SMUL_NOT_PASS"
/-- The actual LC correction sum is additive in one differentiated slot. -/
theorem correction_update_add (g : SmoothMetric (n := n) M) (q : M)
    (T : Tensor (n := n) (V := V) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (Z W X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) q) :
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (Z + W)) j
      (leviCivitaFormula g ((Function.update Y i (Z + W)) j) X)) k q)) =
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i Z) j
      (leviCivitaFormula g ((Function.update Y i Z) j) X)) k q)) +
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i W) j
      (leviCivitaFormula g ((Function.update Y i W) j) X)) k q)) := by
  classical
  let v : Fin p → TangentSpace (𝓡 n) q := fun j => (Function.update Y i Z) j q
  let w : Fin p → TangentSpace (𝓡 n) q := fun j =>
    leviCivitaFormula g ((Function.update Y i Z) j) X q
  have hv : (fun j => (Function.update Y i (Z + W)) j q) =
      Function.update v i (v i + W q) := by
    funext j
    by_cases hj : j = i <;> simp [v, Function.update, hj]
  have hw (j : Fin p) :
      leviCivitaFormula g ((Function.update Y i (Z + W)) j) X q =
        if j = i then w j + leviCivitaFormula g W X q else w j := by
    by_cases hj : j = i
    · subst j
      simpa [w, Function.update] using leviCivitaFormula_add g q Z W X hZ hW
    · simp [w, Function.update, hj]
  have hvW : (fun j => (Function.update Y i W) j q) = Function.update v i (W q) := by
    funext j
    by_cases hj : j = i <;> simp [v, Function.update, hj]
  have hwW (j : Fin p) : leviCivitaFormula g ((Function.update Y i W) j) X q =
      if j = i then leviCivitaFormula g W X q else w j := by
    by_cases hj : j = i <;> simp [w, Function.update, hj]
  have hs : (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (Z + W)) j
      (leviCivitaFormula g ((Function.update Y i (Z + W)) j) X)) k q)) =
      ∑ j : Fin p, T q (Function.update (Function.update v i (v i + W q)) j
        (if j = i then w j + leviCivitaFormula g W X q else w j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate, hv, hw]
  have hsZ : (∑ j : Fin p, T q (Function.update v j (w j))) =
      ∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i Z) j
        (leviCivitaFormula g ((Function.update Y i Z) j) X)) k q) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate]
  have hsW : (∑ j : Fin p, T q (Function.update (Function.update v i (W q)) j
      (if j = i then leviCivitaFormula g W X q else w j))) =
      ∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i W) j
        (leviCivitaFormula g ((Function.update Y i W) j) X)) k q) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate, hvW, hwW]
  rw [hs, FirstCovariantTensor.correction_add_algebra (V q) q (T q) v w i (W q) (leviCivitaFormula g W X q), hsZ, hsW]

/-- The original first step, with its derivative direction and old slots separated. -/
def firstStep (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p)
    (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (q : M) : V q :=
  A (fun x => T x (fun j => Y j x)) q (X q) -
    ∑ j : Fin p, T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) X)) k q)

/-- The separated expression is exactly the original step, not a replacement formula. -/
theorem covariantStep_eq_firstStep (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p)
    (X : Fin (p + 1) → VectorField (n := n) (M := M)) (q : M) :
    covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q =
      firstStep F g A T (X 0) (fun j => X j.succ) q := rfl

include hEval in
/-- The literal induced first step is scalar-linear in each old slot at q. -/
theorem firstStep_update_smul (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Z X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    firstStep F g A T X (Function.update Y i (f • Z)) q =
      f q • firstStep F g A T X (Function.update Y i Z) q := by
  unfold firstStep
  rw [connectionEvaluation_update_smul F hEval A T hT q Y i hY f hf Z X hZ,
    correction_update_smul g q T Y i f hf Z X hZ]
  rw [smul_sub]
  abel

include hEval in
/-- The literal induced first step is additive in each old slot at q. -/
theorem firstStep_update_add (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (Z W X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) q) :
    firstStep F g A T X (Function.update Y i (Z + W)) q =
      firstStep F g A T X (Function.update Y i Z) q +
      firstStep F g A T X (Function.update Y i W) q := by
  unfold firstStep
  rw [connectionEvaluation_update_add F hEval A T hT q Y i hY Z W X hZ hW,
    correction_update_add g q T Y i Z W X hZ hW]
  abel

include hEval in
/-- Tensoriality in each old slot is supplied by the original A and LC formula. -/
theorem firstStep_oldSlot_tensorialAt (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (X : VectorField (n := n) (M := M)) :
    TensorialAt (𝓡 n) (Model n)
      (fun Z => firstStep F g A T X (Function.update Y i Z) q) q where
  smul := fun hf hZ => firstStep_update_smul F hEval g A T hT q Y i hY _ hf _ X hZ
  add := fun hZ hW => firstStep_update_add F hEval g A T hT q Y i hY _ _ X hZ hW

/-- The literal first step is scalar-linear in its direction field. -/
theorem firstStep_direction_smul (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M))
    (f : M → ℝ) (X : VectorField (n := n) (M := M)) :
    firstStep F g A T (f • X) Y q = f q • firstStep F g A T X Y q := by
  have hc (j : Fin p) :
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) (f • X))) k q) =
      f q • T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) X)) k q) := by
    rw [update_evaluate, leviCivitaFormula_direction_smul,
      ContinuousMultilinearMap.map_update_smul, ← update_evaluate]
  unfold firstStep
  simp only [hc, ← Finset.smul_sum, smul_sub]
  congr 1
  change (A (fun x => T x (fun j => Y j x)) q) (f q • X q) = _
  exact map_smul (A (fun x => T x (fun j => Y j x)) q) (f q) (X q)

/-- The literal first step is additive in its direction field. -/
theorem firstStep_direction_add (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M))
    (X W : VectorField (n := n) (M := M)) :
    firstStep F g A T (X + W) Y q = firstStep F g A T X Y q + firstStep F g A T W Y q := by
  have hc (j : Fin p) :
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) (X + W))) k q) =
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) X)) k q) +
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) W)) k q) := by
    rw [update_evaluate, leviCivitaFormula_direction_add,
      ContinuousMultilinearMap.map_update_add, ← update_evaluate, ← update_evaluate]
  unfold firstStep
  simp only [Pi.add_apply, map_add, hc, Finset.sum_add_distrib]
  abel

/-- Tensoriality in the direction slot follows from the actual linear maps. -/
theorem firstStep_direction_tensorialAt (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) :
    TensorialAt (𝓡 n) (Model n) (fun X => firstStep F g A T X Y q) q where
  smul := fun _ _ => firstStep_direction_smul F g A T q Y _ _
  add := fun _ _ => firstStep_direction_add F g A T q Y _ _

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:DIRECTION_TENSORIAL_NOT_PASS"

include hEval in
/-- Every actual slot of the literal original first step is tensorial at q. -/
theorem generic_covariantStep_separately_tensorial (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : M) :
    FiniteTensoriality.SeparatelyTensorial q
      (fun X => covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q) := by
  intro X hX i
  cases i using Fin.cases with
  | zero =>
    have heq : (fun Z => covariantStep F g A p (fun Y x => T x (fun j => Y j x))
        (Function.update X 0 Z) q) =
        (fun Z => firstStep F g A T Z (fun j => X j.succ) q) := by
      funext Z
      rw [covariantStep_eq_firstStep]
      simp
    rw [heq]
    exact firstStep_direction_tensorialAt F g A T q (fun j => X j.succ)
  | succ i =>
    have heq : (fun Z => covariantStep F g A p (fun Y x => T x (fun j => Y j x))
        (Function.update X i.succ Z) q) =
        (fun Z => firstStep F g A T (X 0) (Function.update (fun j => X j.succ) i Z) q) := by
      funext Z
      rw [covariantStep_eq_firstStep]
      simp only [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · have hsucc : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective p h)
        simp [Function.update, hj, hsucc]
    rw [heq]
    exact firstStep_oldSlot_tensorialAt F hEval g A T hT q (fun j => X j.succ) i
      (fun j => hX j.succ) (X 0)


end Construction

section Actual
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Finite interpolation of the literal original first covariant step. -/
def firstTensor :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) => TangentSpace (𝓡 4) q)
        (ASDAdjoint.Fiber E q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q
  exact FiniteTensoriality.pointTensor q
    (fun X => CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p
      (fun Y x => T x (fun j => Y j x)) X q)

theorem covariantStep_separately_tensorial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      FiniteTensoriality.SeparatelyTensorial q
        (fun X => CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q
  exact generic_covariantStep_separately_tensorial ASDAdjoint.AdjointModel
    (AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J) g D T hT q

-- Conditional helpers; the actual tensoriality supplier is declared above.
theorem firstTensor_full_value_of_tensorial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      FiniteTensoriality.SeparatelyTensorial q
        (fun X => CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) →
      ⇑(firstTensor E J g D T hT q) =
        fun v => CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D T 1 q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q hSep
  exact FiniteTensoriality.pointTensor_full_value q _ hSep

theorem covariantStep_eq_firstTensor_of_tensorial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      FiniteTensoriality.SeparatelyTensorial q
        (fun X => CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) →
      ∀ (X : Fin (p + 1) → CovariantSobolev.VectorField
        (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
      CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p
        (fun Y x => T x (fun j => Y j x)) X q =
        firstTensor E J g D T hT q (fun i => X i q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q hSep X hX
  exact (FiniteTensoriality.pointTensor_apply q _ hSep X hX).symm

theorem firstTensor_full_value :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      ⇑(firstTensor E J g D T hT q) =
        fun v => CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D T 1 q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q
  exact firstTensor_full_value_of_tensorial E J g D T hT q
    (covariantStep_separately_tensorial E J g D T hT q)

theorem covariantStep_eq_firstTensor :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      ∀ (X : Fin (p + 1) → CovariantSobolev.VectorField
        (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
      CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p
        (fun Y x => T x (fun j => Y j x)) X q =
        firstTensor E J g D T hT q (fun i => X i q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q X hX
  exact covariantStep_eq_firstTensor_of_tensorial E J g D T hT q
    (covariantStep_separately_tensorial E J g D T hT q) X hX

end Actual
run_cmd Lean.logInfo "ADJOINT_FIRST_COVARIANT_TENSOR:PARTIAL_DRAFT_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
run_cmd Lean.logInfo "ADJOINT_FIRST_COVARIANT_TENSOR:SOURCE_EOF_NOT_PASS"
