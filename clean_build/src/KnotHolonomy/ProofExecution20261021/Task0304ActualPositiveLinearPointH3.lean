import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Tactic.FinCases

/-! Positive real linear automorphisms act trivially on the actual origin-relative H3.
The GL+ path, literal punctured homotopy, and canonical LES diagram are constructed
inside this consumer. This source draft has not been elaborated. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology unitInterval
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace M779MatrixPath

private abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) ℝ


open Matrix

/-- The actual six elementary matrices acting on two chosen Fin 3 coordinates.
No positivity of c is required; only its invertibility is used. -/
private theorem diag2n_decompose_fin3
    {i j : Fin 3} (hij : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij c hc =
      Matrix.SpecialLinearGroup.transvection hij c *
      Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij c *
      Matrix.SpecialLinearGroup.transvection hij (-1) *
      Matrix.SpecialLinearGroup.transvection hij.symm 1 *
      Matrix.SpecialLinearGroup.transvection hij (-1) := by
  classical
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp_all [Matrix.SpecialLinearGroup.diag2n_coe,
      Matrix.SpecialLinearGroup.transvection_coe,
      mul_add, add_mul, Matrix.diagonal_apply,
      Matrix.single_apply, Matrix.one_apply,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]
  all_goals exact (hij rfl).elim


/-- The elementary path never changes determinant: every value is an actual SL matrix. -/
private def transvectionPath {i j : Fin 3} (hij : i ≠ j) (b : ℝ) :
    Path (1 : SL3) (Matrix.SpecialLinearGroup.transvection hij b) where
  toFun t := Matrix.SpecialLinearGroup.transvection hij ((t : ℝ) * b)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun t : I =>
      (1 : Matrix3) + Matrix.single i j ((t : ℝ) * b))
    apply continuous_matrix
    intro k l
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  source' := by simp
  target' := by simp

private theorem joined_transvection {i j : Fin 3} (hij : i ≠ j) (b : ℝ) :
    Joined (1 : SL3) (Matrix.SpecialLinearGroup.transvection hij b) :=
  ⟨transvectionPath hij b⟩

/-- SL3 is joined to the identity by multiplying actual elementary paths.
Negative entries in a two-coordinate diagonal cause no problem. -/
private theorem joined_SL3_one (S : SL3) : Joined (1 : SL3) S := by
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
    (fun g : SL3 => Joined (1 : SL3) g) S ?_ ?_ ?_
  · intro i j hij c hc
    rw [diag2n_decompose_fin3 hij c hc]
    have h1 := joined_transvection hij c
    have h2 := joined_transvection hij.symm (-c⁻¹)
    have h3 := joined_transvection hij c
    have h4 := joined_transvection hij (-1)
    have h5 := joined_transvection hij.symm 1
    have h6 := joined_transvection hij (-1)
    simpa only [one_mul] using
      (((((h1.mul h2).mul h3).mul h4).mul h5).mul h6)
  · intro i j hij b
    exact joined_transvection hij b
  · intro A B hA hB
    simpa only [one_mul] using hA.mul hB

private def positiveDiagonal (d : ℝ) (t : I) : Matrix3 :=
  Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1 - (t : ℝ)) + (t : ℝ) * d else 1)

private theorem continuous_positiveDiagonal (d : ℝ) : Continuous (positiveDiagonal d) := by
  unfold positiveDiagonal
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [if_pos hi]
    fun_prop
  · simp only [if_neg hi]
    exact continuous_const

private theorem det_positiveDiagonal (d : ℝ) (t : I) :
    (positiveDiagonal d t).det = (1 - (t : ℝ)) + (t : ℝ) * d := by
  simp [positiveDiagonal, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem positiveDiagonal_det_pos {d : ℝ} (hd : 0 < d) (t : I) :
    0 < (positiveDiagonal d t).det := by
  rw [det_positiveDiagonal]
  by_cases ht0 : (t : ℝ) = 0
  · simp [ht0]
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    have hrest : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    exact add_pos_of_nonneg_of_pos hrest (mul_pos ht hd)

/-- Every actual real 3x3 positive-determinant matrix has a path from the identity
whose matrices all have positive determinant. No A-to-I straight segment is used. -/
private theorem exists_positive_matrix_path (M : Matrix3) (hM : 0 < M.det) :
    ∃ p : Path (1 : Matrix3) M, ∀ t : I, 0 < (p t).det := by
  classical
  let d : ℝ := M.det
  have hd : 0 < d := hM
  let Dinv : Matrix3 := Matrix.diagonal (fun i : Fin 3 => if i = 0 then d⁻¹ else 1)
  have hDinv : Dinv.det = d⁻¹ := by
    simp [Dinv, Matrix.det_diagonal, Fin.prod_univ_succ]
  let S : SL3 := ⟨Dinv * M, by
    rw [Matrix.det_mul, hDinv]
    change d⁻¹ * d = 1
    exact inv_mul_cancel₀ (ne_of_gt hd)⟩
  let pS : Path (1 : SL3) S := (joined_SL3_one S).somePath
  have hDDinv : positiveDiagonal d 1 * Dinv = 1 := by
    rw [show positiveDiagonal d 1 =
      Matrix.diagonal (fun i : Fin 3 => if i = 0 then d else 1) by
        simp [positiveDiagonal]]
    change Matrix.diagonal (fun i : Fin 3 => if i = 0 then d else 1) *
      Matrix.diagonal (fun i : Fin 3 => if i = 0 then d⁻¹ else 1) = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hfun :
        (fun i : Fin 3 => (if i = 0 then d else 1) * (if i = 0 then d⁻¹ else 1)) =
          (fun _ : Fin 3 => (1 : ℝ)) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi, ne_of_gt hd]
    rw [hfun]
    exact Matrix.diagonal_one
  let p : Path (1 : Matrix3) M :=
    { toFun := fun t => positiveDiagonal d t * (pS t : Matrix3)
      continuous_toFun :=
        (continuous_positiveDiagonal d).mul
          (continuous_subtype_val.comp pS.continuous)
      source' := by
        rw [pS.source]
        simp [positiveDiagonal]
      target' := by
        rw [pS.target]
        change positiveDiagonal d 1 * (Dinv * M) = M
        rw [← Matrix.mul_assoc, hDDinv, Matrix.one_mul] }
  refine ⟨p, ?_⟩
  intro t
  change 0 < (positiveDiagonal d t * (pS t : Matrix3)).det
  rw [Matrix.det_mul]
  have hS : (pS t : Matrix3).det = 1 := (pS t).property
  rw [hS, mul_one]
  exact positiveDiagonal_det_pos hd t

end M779MatrixPath

namespace M779PairLES

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev LiftedSpace : Type u := ULift.{u} E3
private abbrev origin : LiftedSpace.{u} := ULift.up (0 : E3)
private abbrev punctureSet : Set LiftedSpace.{u} :=
  Set.ofPred (fun y : LiftedSpace.{u} => y ≠ origin.{u})
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}
private abbrev P0 : SSetPair.{u} := actualSingularPair LiftedSpace.{u} punctureSet.{u}
private abbrev Q0 : ChainComplex (ModuleCat.{u} ℚ) ℕ := (P0.{u}).chainComplex RQ.{u}
private abbrev Pi : (C.{u}).obj (TopCat.of LiftedSpace.{u}) ⟶ Q0.{u} := (P0.{u}).chainComplexπ RQ.{u}

private def liftedMap (A : E3 ≃L[ℝ] E3) :
    TopCat.of LiftedSpace.{u} ⟶ TopCat.of LiftedSpace.{u} :=
  TopCat.ofHom
    ⟨fun y : LiftedSpace.{u} => ULift.up (A y.down),
      continuous_uliftUp.comp (A.continuous.comp continuous_uliftDown)⟩

private theorem liftedMap_ne_origin (A : E3 ≃L[ℝ] E3)
    (y : LiftedSpace.{u}) (hy : y ≠ origin.{u}) :
    (liftedMap.{u} A) y ≠ origin := by
  intro h
  apply hy
  have hd := congrArg (fun z : LiftedSpace.{u} => z.down) h
  change A y.down = 0 at hd
  have hzero : y.down = 0 := A.injective (by simpa only [map_zero] using hd)
  cases y with
  | up z =>
      change z = 0 at hzero
      cases hzero
      rfl

private def punctureMap (A : E3 ≃L[ℝ] E3) :
    TopCat.of ↥(punctureSet.{u}) ⟶ TopCat.of ↥(punctureSet.{u}) :=
  TopCat.ofHom
    ⟨fun y => ⟨(liftedMap.{u} A) y.val, liftedMap_ne_origin.{u} A y.val y.property⟩,
      ((liftedMap.{u} A).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem inclusion_square (A : E3 ≃L[ℝ] E3) :
    punctureMap.{u} A ≫ actualSubsetInclusion LiftedSpace.{u} punctureSet.{u} =
      actualSubsetInclusion LiftedSpace.{u} punctureSet.{u} ≫ liftedMap.{u} A := by
  ext y
  rfl

private def pairMap (A : E3 ≃L[ℝ] E3) : P0.{u} ⟶ P0.{u} :=
  SSetPair.homMk (TopCat.toSSet.map (punctureMap.{u} A))
    (TopCat.toSSet.map (liftedMap.{u} A)) (by
      change TopCat.toSSet.map (punctureMap.{u} A) ≫
          TopCat.toSSet.map (actualSubsetInclusion LiftedSpace.{u} punctureSet.{u}) =
        TopCat.toSSet.map (actualSubsetInclusion LiftedSpace.{u} punctureSet.{u}) ≫
          TopCat.toSSet.map (liftedMap.{u} A)
      simpa only [CategoryTheory.Functor.map_comp] using
        congrArg (fun f => TopCat.toSSet.map f) (inclusion_square.{u} A))

/-- The M687 supplier is used only for ambient H3 zero. In particular, neither
its cokernel Rel nor its ball maps are identified with the present Q0.{u}. -/
private theorem ambient_h3_zero :
    IsZero (((C.{u}).obj (TopCat.of LiftedSpace.{u})).homology 3) := by
  have hs :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3.actual_euclidean_ball_relative_h3_local_generators.{u}
  dsimp only at hs
  rcases hs with ⟨hSE, eta, hPi, hEtaDelta, hAmbientH3, hAmbientH2, hRest⟩
  exact hAmbientH3

private theorem origin_delta_mono :
    Mono ((P0.{u}).homologyδ RQ.{u} 3 2 (by decide)) := by
  exact ((P0.{u}).shortExact_chainComplexShortComplex RQ.{u}).mono_δ
    3 2 (by decide) ambient_h3_zero.{u}

private def pairShortComplexMap {P P' : SSetPair.{u}} (f : P ⟶ P') :
    P.chainComplexShortComplex RQ.{u} ⟶ P'.chainComplexShortComplex RQ.{u} where
  τ₁ := SSet.chainComplexMap ((SSetPair.forget.map f).left) RQ.{u}
  τ₂ := SSet.chainComplexMap ((SSetPair.forget.map f).right) RQ.{u}
  τ₃ := SSetPair.chainComplexMap f RQ.{u}
  comm₁₂ :=
    ((SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{u} ℚ)).app RQ.{u}).naturality f
  comm₂₃ :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app RQ.{u}).naturality f

private theorem pair_h3_identity (f : P0.{u} ⟶ P0.{u})
    (hLeft : SSet.homologyMap ((SSetPair.forget.map f).left) RQ.{u} 2 = 𝟙 _) :
    SSetPair.homologyMap f RQ.{u} 3 = 𝟙 _ := by
  have hn := HomologicalComplex.HomologySequence.δ_naturality
    (pairShortComplexMap.{u} f)
    ((P0.{u}).shortExact_chainComplexShortComplex RQ.{u})
    ((P0.{u}).shortExact_chainComplexShortComplex RQ.{u}) 3 2 (by decide)
  change (P0.{u}).homologyδ RQ.{u} 3 2 (by decide) ≫
      SSet.homologyMap ((SSetPair.forget.map f).left) RQ.{u} 2 =
    SSetPair.homologyMap f RQ.{u} 3 ≫ (P0.{u}).homologyδ RQ.{u} 3 2 (by decide) at hn
  dsimp only [SSetPair.forget, CategoryTheory.MorphismProperty.Arrow.forget,
    CategoryTheory.MorphismProperty.Comma.forget] at hLeft hn
  rw [hLeft, Category.comp_id] at hn
  letI : Mono ((P0.{u}).homologyδ RQ.{u} 3 2 (by decide)) := origin_delta_mono.{u}
  apply (cancel_mono ((P0.{u}).homologyδ RQ.{u} 3 2 rfl)).1
  simpa only [Category.id_comp] using hn.symm

/-- Internal geometric interface: main must construct H; this is not a public
provider assumption and does not assert that such a homotopy has been supplied. -/
private theorem relative_map_identity (A : E3 ≃L[ℝ] E3)
    (H : TopCat.Homotopy (punctureMap.{u} A) (𝟙 _)) :
    ∃ F : Q0.{u} ⟶ Q0.{u},
      Pi.{u} ≫ F = (C.{u}).map (liftedMap.{u} A) ≫ Pi.{u} ∧
      HomologicalComplex.homologyMap F 3 = 𝟙 _ := by
  have hH := H.congr_homologyMap_singularChainComplexFunctor RQ.{u} 2
  have hLeft :
      SSet.homologyMap ((SSetPair.forget.map (pairMap.{u} A)).left) RQ.{u} 2 = 𝟙 _ := by
    change SSet.homologyMap (TopCat.toSSet.map (punctureMap.{u} A)) RQ.{u} 2 =
      SSet.homologyMap (TopCat.toSSet.map
        (𝟙 (TopCat.of ↥(punctureSet.{u})))) RQ.{u} 2 at hH
    change SSet.homologyMap (TopCat.toSSet.map (punctureMap.{u} A)) RQ.{u} 2 = 𝟙 _
    simpa only [CategoryTheory.Functor.map_id, SSet.homologyMap_id] using hH
  refine ⟨SSetPair.chainComplexMap (pairMap.{u} A) RQ.{u}, ?_, ?_⟩
  · exact
      (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app RQ.{u}).naturality
        (pairMap.{u} A)).symm
  · exact pair_h3_identity.{u} (pairMap.{u} A) hLeft

end M779PairLES

namespace M779Geometry

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev matrix3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev basis3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
private abbrev coordinates : E3 ≃L[ℝ] (Fin 3 → ℝ) :=
  basis3.equivFun.toContinuousLinearEquiv

private abbrev matrixOf (A : E3 ≃L[ℝ] E3) : matrix3 :=
  LinearMap.toMatrix basis3 basis3 A.toLinearEquiv.toLinearMap

private theorem matrixOf_det (A : E3 ≃L[ℝ] E3) :
    (matrixOf A).det = LinearMap.det A.toLinearEquiv.toLinearMap := by
  exact LinearMap.det_toMatrix basis3 A.toLinearEquiv.toLinearMap

private def matrixAction (M : matrix3) (x : E3) : E3 :=
  coordinates.symm (Matrix.mulVec M (coordinates x))

private theorem matrixAction_one (x : E3) : matrixAction 1 x = x := by
  simp [matrixAction]

private theorem matrixAction_matrixOf (A : E3 ≃L[ℝ] E3) (x : E3) :
    matrixAction (matrixOf A) x = A x := by
  change basis3.equivFun.symm
    (Matrix.mulVec (LinearMap.toMatrix basis3 basis3 A.toLinearEquiv.toLinearMap)
      (basis3.repr x)) = A x
  rw [LinearMap.toMatrix_mulVec_repr]
  exact basis3.equivFun.symm_apply_apply (A x)

private theorem matrixAction_ne_zero (M : matrix3) (hM : M.det ≠ 0)
    (x : E3) (hx : x ≠ 0) : matrixAction M x ≠ 0 := by
  intro hzero
  have hunit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hM)
  have hinj : Function.Injective (fun v : Fin 3 → ℝ => Matrix.mulVec M v) :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have heq : Matrix.mulVec M (coordinates x) = Matrix.mulVec M (0 : Fin 3 → ℝ) := by
    have h := congrArg coordinates hzero
    simpa only [matrixAction, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, Matrix.mulVec_zero] using h
  have hxcoord : coordinates x = coordinates (0 : E3) := by
    simpa only [map_zero] using hinj heq
  exact hx (coordinates.injective hxcoord)

private theorem matrixAction_continuous (p : unitInterval → matrix3)
    (hp : Continuous p) :
    Continuous (fun q : unitInterval × E3 => matrixAction (p q.1) q.2) := by
  have hM : Continuous (fun q : unitInterval × E3 => p q.1) :=
    hp.comp continuous_fst
  have hx : Continuous (fun q : unitInterval × E3 => coordinates q.2) :=
    coordinates.continuous.comp continuous_snd
  exact coordinates.symm.continuous.comp (hM.matrix_mulVec hx)

/-- The reversed actual GL+ path gives the ordinary homotopy on the literal puncture.
Every intermediate matrix is invertible; no straight segment from A to the identity is used. -/
private def puncturedHomotopyOfMatrixPath
    (A : E3 ≃L[ℝ] E3) (p : Path (1 : matrix3) (matrixOf A))
    (hp : ∀ t, 0 < (p t).det) :
    TopCat.Homotopy (M779PairLES.punctureMap.{u} A) (𝟙 _) where
  toFun q :=
    ⟨ULift.up (matrixAction (p.symm q.1) q.2.val.down), by
      intro hz
      have hx : q.2.val.down ≠ (0 : E3) := by
        intro hx0
        apply q.2.property
        apply ULift.ext
        exact hx0
      have hn : matrixAction (p.symm q.1) q.2.val.down ≠ 0 :=
        matrixAction_ne_zero _ (ne_of_gt (hp _)) _ hx
      exact hn (congrArg ULift.down hz)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_uliftUp.comp
    have hM : Continuous (fun q : unitInterval × ↥(M779PairLES.punctureSet.{u}) =>
        p.symm q.1) := p.symm.continuous.comp continuous_fst
    have hx : Continuous (fun q : unitInterval × ↥(M779PairLES.punctureSet.{u}) =>
        coordinates q.2.val.down) :=
      coordinates.continuous.comp
        (continuous_uliftDown.comp (continuous_subtype_val.comp continuous_snd))
    exact coordinates.symm.continuous.comp (hM.matrix_mulVec hx)
  map_zero_left z := by
    apply Subtype.ext
    apply ULift.ext
    change matrixAction (p.symm 0) z.val.down = A z.val.down
    simpa only [Path.source] using matrixAction_matrixOf A z.val.down
  map_one_left z := by
    apply Subtype.ext
    apply ULift.ext
    change matrixAction (p.symm 1) z.val.down = z.val.down
    simpa only [Path.target] using matrixAction_one z.val.down

private theorem exists_punctured_homotopy (A : E3 ≃L[ℝ] E3)
    (hA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap) :
    Nonempty (TopCat.Homotopy (M779PairLES.punctureMap.{u} A) (𝟙 _)) := by
  have hM : 0 < (matrixOf A).det := by rw [matrixOf_det]; exact hA
  obtain ⟨p, hp⟩ := M779MatrixPath.exists_positive_matrix_path (matrixOf A) hM
  exact ⟨puncturedHomotopyOfMatrixPath A p hp⟩

end M779Geometry

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveLinearPointH3

theorem actual_positive_linear_point_h3 :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
let o : Y := ULift.up (0 : E)
let P0 : SSetPair.{u} :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    Y (Set.ofPred (fun y : Y => y ≠ o))
let Q0 := P0.chainComplex (C := ModuleCat.{u} ℚ) R
∀ A : E ≃L[ℝ] E, 0 < LinearMap.det A.toLinearEquiv.toLinearMap →
  let a : TopCat.of Y ⟶ TopCat.of Y := TopCat.ofHom
    ⟨fun y : Y => ULift.up (A y.down),
      continuous_uliftUp.comp (A.continuous.comp continuous_uliftDown)⟩
  ∃ F : Q0 ⟶ Q0,
    P0.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ F =
      C.map a ≫ P0.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    HomologicalComplex.homologyMap F 3 = 𝟙 (Q0.homology 3) := by
  dsimp only
  intro A hA
  obtain ⟨H⟩ := M779Geometry.exists_punctured_homotopy.{u} A hA
  exact M779PairLES.relative_map_identity.{u} A H

end KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveLinearPointH3
