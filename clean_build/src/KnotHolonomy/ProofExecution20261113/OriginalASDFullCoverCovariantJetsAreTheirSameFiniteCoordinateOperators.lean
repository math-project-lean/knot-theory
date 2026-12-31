import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1427:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_79986dfa5b42_B1427_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open scoped InnerProductSpace

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel

private abbrev Slot (p : ℕ) := TensorHSReadout.Index 4 (Module.finrank ℝ Ad) p
private abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ (Slot p)
private abbrev Axis (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)
private abbrev ColorBasis := stdOrthonormalBasis ℝ Ad
private abbrev ModelBasis := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev CoverTensor := OriginalCoverTensorSpace

private def coordinateLinear (p : ℕ) : CoverTensor p →ₗ[ℝ] Coordinates p where
  toFun T := WithLp.toLp 2 fun a => ColorBasis.repr (T (fun j => Axis (a.1 j))) a.2
  map_add' T S := by
    apply PiLp.ext
    intro a
    change ColorBasis.repr ((T+S) (fun j => Axis (a.1 j))) a.2 =
      ColorBasis.repr (T (fun j => Axis (a.1 j))) a.2 +
        ColorBasis.repr (S (fun j => Axis (a.1 j))) a.2
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ Ad)) => v.ofLp a.2)
      (map_add ColorBasis.repr (T (fun j => Axis (a.1 j))) (S (fun j => Axis (a.1 j))))
  map_smul' c T := by
    apply PiLp.ext
    intro a
    change ColorBasis.repr ((c • T) (fun j => Axis (a.1 j))) a.2 =
      c * ColorBasis.repr (T (fun j => Axis (a.1 j))) a.2
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ Ad)) => v.ofLp a.2)
      (map_smul ColorBasis.repr c (T (fun j => Axis (a.1 j))))

private theorem coordinateLinear_value (p : ℕ) (T : CoverTensor p) (a : Slot p) :
    (coordinateLinear p T).ofLp a = ColorBasis.repr (T (fun j => Axis (a.1 j))) a.2 :=
  rfl

private theorem coordinateLinear_injective (p : ℕ) :
    Function.Injective (coordinateLinear p) := by
  intro T S h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => ModelBasis.toBasis)
  intro w
  apply ColorBasis.repr.injective
  apply PiLp.ext
  intro i
  have hp := congrArg (fun v : Coordinates p => v.ofLp (w,i)) h
  simpa only [coordinateLinear_value, OrthonormalBasis.coe_toBasis,
    ContinuousMultilinearMap.coe_coe, EuclideanSpace.basisFun_apply] using hp

run_cmd recordBoundary "LITERAL_COORDINATE_READS_INJECT_ALL_ORDERED_SLOTS"

private def coordinateTensor (p : ℕ) (a : Slot p) : CoverTensor p :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (ColorBasis a.2)).compContinuousLinearMap
    (fun j => EuclideanSpace.proj (a.1 j))

private theorem coordinateTensor_read (p : ℕ) (a b : Slot p) :
    (coordinateLinear p (coordinateTensor p a)).ofLp b = if a = b then 1 else 0 := by
  classical
  rw [coordinateLinear_value]
  have hval : coordinateTensor p a (fun j => Axis (b.1 j)) =
      (∏ j : Fin p, (Axis (b.1 j)).ofLp (a.1 j)) • ColorBasis a.2 := by
    rw [coordinateTensor, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply]
    rfl
  rw [hval]
  by_cases hw : a.1 = b.1
  · have hp : (∏ j : Fin p, (Axis (b.1 j)).ofLp (a.1 j)) = 1 := by
      simp [hw, Axis, PiLp.single_apply]
    rw [hp, one_smul, ColorBasis.repr_self]
    by_cases hf : a.2 = b.2
    · have hab := Prod.ext hw hf
      simp [hab]
    · have hab : a ≠ b := fun h => hf (congrArg Prod.snd h)
      simp [hab, Ne.symm hf]
  · have hbad : ∃ j : Fin p, a.1 j ≠ b.1 j := by
      by_contra! h
      exact hw (funext h)
    obtain ⟨j,hj⟩ := hbad
    have hp : (∏ k : Fin p, (Axis (b.1 k)).ofLp (a.1 k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [Axis, hj]
    have hab : a ≠ b := fun h => hw (congrArg Prod.fst h)
    rw [hp, zero_smul, map_zero, ite_eq_right hab]
    rfl

private theorem coordinateLinear_surjective (p : ℕ) :
    Function.Surjective (coordinateLinear p) := by
  classical
  intro v
  refine ⟨∑ a : Slot p, v.ofLp a • coordinateTensor p a, ?_⟩
  apply PiLp.ext
  intro i
  have h (a : Slot p) :
      (coordinateLinear p (v.ofLp a • coordinateTensor p a)).ofLp i =
        if a = i then v.ofLp a else 0 := by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, coordinateTensor_read, mul_ite,
      mul_one, mul_zero]
  let proj : Coordinates p →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i
  change proj (coordinateLinear p (∑ a : Slot p, v.ofLp a • coordinateTensor p a)) = proj v
  rw [map_sum, map_sum]
  change (∑ a : Slot p, (coordinateLinear p (v.ofLp a • coordinateTensor p a)).ofLp i) = v.ofLp i
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

run_cmd recordBoundary "ORDERED_MONOMIALS_REALIZE_ARBITRARY_COORDINATES"

private def coverCoordinates (p : ℕ) : CoverTensor p ≃L[ℝ] Coordinates p := by
  have hInjective := coordinateLinear_injective p
  letI : FiniteDimensional ℝ (CoverTensor p) :=
    FiniteDimensional.of_injective (coordinateLinear p) hInjective
  exact (LinearEquiv.ofBijective (coordinateLinear p)
    ⟨hInjective, coordinateLinear_surjective p⟩).toContinuousLinearEquiv

private theorem coverCoordinates_value (p : ℕ) (T : CoverTensor p) (a : Slot p) :
    (coverCoordinates p T).ofLp a = ColorBasis.repr (T (fun j => Axis (a.1 j))) a.2 :=
  coordinateLinear_value p T a

run_cmd recordBoundary "LITERAL_ORDERED_COORDINATE_EQUIVALENCE"

private abbrev coordD {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Fin 4 → V) (i : Fin 4) (f : V → F) (x : V) : F :=
  fderiv ℝ f x (d i)

private def orderedD {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Fin 4 → V) (w : List (Fin 4)) (f : V → F) : V → F :=
  w.foldr (coordD d) f

private theorem coordD_smooth {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Fin 4 → V) (i : Fin 4)
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (coordD d i f) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem orderedD_smooth {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Fin 4 → V)
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    (w : List (Fin 4)) : ContDiffOn ℝ ∞ (orderedD d w f) U := by
  induction w with
  | nil => exact hf
  | cons a w h => exact coordD_smooth d a hU h

private theorem coordD_sum {I V F : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Fin 4 → V) (a : Fin 4) (h : I → V → F) (x : V)
    (hd : ∀ i, DifferentiableAt ℝ (h i) x) :
    coordD d a (fun y => ∑ i, h i y) x = ∑ i, coordD d a (h i) x := by
  unfold coordD
  rw [fderiv_fun_sum (fun i _ => hd i), sum_apply]

private theorem sum_cons_words {F : Type*} [AddCommMonoid F] (n : ℕ)
    (f : (Fin (n+1) → Fin 4) → F) :
    (∑ w, f w) = ∑ a : Fin 4, ∑ w : Fin n → Fin 4, f (Fin.cons a w) := by
  let e : (Fin (n+1) → Fin 4) ≃ (Fin 4 × (Fin n → Fin 4)) :=
    { toFun := fun w => (w 0, Fin.tail w)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := by
        rintro ⟨a, w⟩
        simp }
  calc
    (∑ w, f w) = ∑ p : Fin 4 × (Fin n → Fin 4), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv e _ _ fun w => congrArg f (Fin.cons_self_tail w).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_move_direction {F : Type*} [AddCommMonoid F] {k : ℕ}
    (f : Fin 4 → (j : Fin (k+1)) → (Fin j.val → Fin 4) → F) :
    (∑ a, ∑ j, ∑ w, f a j w) = ∑ j, ∑ w, ∑ a, f a j w := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem next_ordered_coefficients {V F G H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : Fin 4 → V) {U : Set V} (hU : IsOpen U) (k : ℕ)
    (coeff : (j : Fin (k+1)) → (Fin j.val → Fin 4) → V → (F →L[ℝ] G))
    (hc : ∀ j w, ContDiffOn ℝ ∞ (coeff j w) U)
    (A : Fin 4 → V → (G →L[ℝ] H)) (B : V → (G →L[ℝ] H))
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hB : ContDiffOn ℝ ∞ B U) :
    ∃ c' : (j : Fin (k+2)) → (Fin j.val → Fin 4) → V → (F →L[ℝ] H),
      (∀ j w, ContDiffOn ℝ ∞ (c' j w) U) ∧
      ∀ (f : V → F) (prev : V → G), ContDiffOn ℝ ∞ f U →
        (∀ x ∈ U, prev x = ∑ j, ∑ w, coeff j w x (orderedD d (List.ofFn w) f x)) →
        ∀ x ∈ U, (∑ a, A a x (coordD d a prev x)) + B x (prev x) =
          ∑ j, ∑ w, c' j w x (orderedD d (List.ofFn w) f x) := by
  let stay (j : Fin (k+1)) (w : Fin j.val → Fin 4) (x : V) : F →L[ℝ] H :=
    (∑ a : Fin 4, (A a x).comp (coordD d a (coeff j w) x)) + (B x).comp (coeff j w x)
  let keep : (j : Fin (k+2)) → (Fin j.val → Fin 4) → V → (F →L[ℝ] H) :=
    Fin.lastCases (motive := fun j => (Fin j.val → Fin 4) → V → (F →L[ℝ] H))
      (fun _ _ => 0) stay
  let raise : (j : Fin (k+2)) → (Fin j.val → Fin 4) → V → (F →L[ℝ] H) :=
    Fin.cases (motive := fun j => (Fin j.val → Fin 4) → V → (F →L[ℝ] H))
      (fun _ _ => 0) (fun j w x => (A (w (0 : Fin (j.val+1))) x).comp (coeff j (Fin.tail w) x))
  refine ⟨fun j w x => keep j w x + raise j w x,?_,?_⟩
  · have hk : ∀ j w, ContDiffOn ℝ ∞ (keep j w) U := by
      intro j
      refine Fin.lastCases (motive := fun i => ∀ w, ContDiffOn ℝ ∞ (keep i w) U) ?_ ?_ j
      · intro w
        simpa only [keep, Fin.lastCases_last] using
          (contDiffOn_const (c := (0 : F →L[ℝ] H)) (s := U))
      · intro i w
        simp only [keep, Fin.lastCases_castSucc, stay]
        exact (ContDiffOn.sum (fun a _ => (hA a).clm_comp (coordD_smooth d a hU (hc i w)))).add
          (hB.clm_comp (hc i w))
    have hr : ∀ j w, ContDiffOn ℝ ∞ (raise j w) U := by
      intro j
      refine Fin.cases (motive := fun i => ∀ w, ContDiffOn ℝ ∞ (raise i w) U) ?_ ?_ j
      · intro w
        simpa only [raise, Fin.cases_zero] using
          (contDiffOn_const (c := (0 : F →L[ℝ] H)) (s := U))
      · intro i w
        simp only [raise, Fin.cases_succ]
        exact (hA (w (0 : Fin (i.val+1)))).clm_comp (hc i (Fin.tail w))
    exact fun j w => (hk j w).add (hr j w)
  · intro f prev hf hPrev x hx
    let read (j : Fin (k+1)) (w : Fin j.val → Fin 4) := orderedD d (List.ofFn w) f
    let piece (j : Fin (k+1)) (w : Fin j.val → Fin 4) (y : V) := coeff j w y (read j w y)
    let total (y : V) := ∑ j, ∑ w, piece j w y
    have hGerm : prev =ᶠ[𝓝 x] total := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hPrev y hy
    have hRead (j) (w) : ContDiffOn ℝ ∞ (read j w) U :=
      orderedD_smooth d hU hf (List.ofFn w)
    have hPiece (j) (w) : ContDiffOn ℝ ∞ (piece j w) U :=
      (hc j w).clm_apply (hRead j w)
    have hDiff (a : Fin 4) :
        coordD d a prev x = ∑ j, ∑ w,
          (coeff j w x (coordD d a (read j w) x) +
            coordD d a (coeff j w) x (read j w x)) := by
      have hG := congrArg (fun D : V →L[ℝ] G => D (d a)) (hGerm.fderiv_eq (𝕜 := ℝ))
      change coordD d a prev x = coordD d a total x at hG
      rw [hG]
      change coordD d a (fun y => ∑ j, ∑ w, piece j w y) x = _
      rw [coordD_sum d a (fun j y => ∑ w, piece j w y) x
        (fun j => (ContDiffOn.sum (fun w _ => hPiece j w)).differentiableOn (by simp) |>
          fun H => (H x hx).differentiableAt (hU.mem_nhds hx))]
      apply Finset.sum_congr rfl
      intro j _
      rw [coordD_sum d a (piece j) x
        (fun w => ((hPiece j w).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))]
      apply Finset.sum_congr rfl
      intro w _
      change fderiv ℝ (fun y => coeff j w y (read j w y)) x (d a) = _
      rw [fderiv_clm_apply
        (((hc j w).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
        (((hRead j w).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))]
      rfl
    have hKeep :
        (∑ j : Fin (k+2), ∑ w, keep j w x (orderedD d (List.ofFn w) f x)) =
          ∑ j : Fin (k+1), ∑ w, stay j w x (read j w x) := by
      rw [Fin.sum_univ_castSucc]
      simp only [keep, Fin.lastCases_castSucc, Fin.lastCases_last, zero_apply,
        Finset.sum_const_zero, add_zero, read]; rfl
    have hRaise :
        (∑ j : Fin (k+2), ∑ w, raise j w x (orderedD d (List.ofFn w) f x)) =
          ∑ j : Fin (k+1), ∑ w, ∑ a : Fin 4, A a x (coeff j w x (coordD d a (read j w) x)) := by
      rw [Fin.sum_univ_succ]
      simp only [raise, Fin.cases_zero, Fin.cases_succ, zero_apply,
        Finset.sum_const_zero, zero_add, ContinuousLinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      let term (v : Fin (j.val+1) → Fin 4) : H :=
        A (v 0) x (coeff j (Fin.tail v) x (orderedD d (List.ofFn v) f x))
      change (∑ v : Fin (j.val+1) → Fin 4, term v) = _
      rw [sum_cons_words j.val term]
      simp only [term, Fin.cons_zero, Fin.tail_cons, List.ofFn_cons, orderedD, List.foldr_cons, read]
      exact Finset.sum_comm
    simp only [add_apply, Finset.sum_add_distrib]
    rw [hKeep, hRaise, hGerm.eq_of_nhds]
    simp only [hDiff, total, stay, piece, map_sum, map_add, add_apply,
      sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_add_distrib]
    rw [sum_move_direction (fun a j w => A a x (coeff j w x (coordD d a (read j w) x))),
      sum_move_direction (fun a j w => A a x (coordD d a (coeff j w) x (read j w x)))]
    abel

run_cmd recordBoundary "ORDERED_FULL_LEIBNIZ_AND_FIRST_DIRECTION_REINDEXING"

private theorem coefficient_compact_bound {V F G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set V} {k : ℕ}
    (coeff : (j : Fin (k+1)) → (Fin j.val → Fin 4) → V → (F →L[ℝ] G))
    (hc : ∀ j w, ContDiffOn ℝ ∞ (coeff j w) U)
    (Q : Set V) (hQ : IsCompact Q) (hSub : Q ⊆ U) :
    ∃ C > (0 : ℝ), ∀ (J₀ : (j : Fin (k+1)) → (Fin j.val → Fin 4) → F) (z : V), z ∈ Q →
      ‖∑ j, ∑ w, coeff j w z (J₀ j w)‖ ≤ C * ∑ j, ∑ w, ‖J₀ j w‖ := by
  let size (z : V) := ∑ j, ∑ w, ‖coeff j w z‖
  have hSize : ContinuousOn size Q :=
    continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun w _ => ((hc j w).continuousOn.mono hSub).norm
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn hSize
  let C := max M 0 + 1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro J₀ z hz
  have hC (j : Fin (k+1)) (w : Fin j.val → Fin 4) : ‖coeff j w z‖ ≤ C := by
    calc
      ‖coeff j w z‖ ≤ ∑ v, ‖coeff j v z‖ :=
        Finset.single_le_sum (f := fun v : Fin j.val → Fin 4 => ‖coeff j v z‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
      _ ≤ size z :=
        Finset.single_le_sum
          (f := fun i : Fin (k+1) => ∑ v : Fin i.val → Fin 4, ‖coeff i v z‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ‖size z‖ := le_abs_self _
      _ ≤ M := hM z hz
      _ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  calc
    ‖∑ j, ∑ w, coeff j w z (J₀ j w)‖ ≤ ∑ j, ‖∑ w, coeff j w z (J₀ j w)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, ∑ w, ‖coeff j w z (J₀ j w)‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ j, ∑ w, C * ‖J₀ j w‖ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ =>
        ((coeff j w z).le_opNorm (J₀ j w)).trans
          (mul_le_mul_of_nonneg_right (hC j w) (norm_nonneg _))
    _ = _ := by simp only [Finset.mul_sum]

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace

section CoverCoordinateOperator
set_option synthInstance.maxHeartbeats 80000

private abbrev ConnectionField := V4 → V4 →L[ℝ] Ad →L[ℝ] Ad
private abbrev ChristoffelField := V4 → V4 →L[ℝ] V4 →L[ℝ] V4

private def pushDerivative (p : ℕ) :
    (V4 →L[ℝ] CoverTensor p) →L[ℝ] Coordinates (p+1) :=
  (coverCoordinates (p+1)).toContinuousLinearMap.comp
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => V4) Ad).symm.toContinuousLinearEquiv.toContinuousLinearMap)

private def directionalInsertion (p : ℕ) (i : Fin 4) :
    CoverTensor p →L[ℝ] V4 →L[ℝ] CoverTensor p :=
  ContinuousLinearMap.smulRightL ℝ V4 (CoverTensor p) (EuclideanSpace.proj i)

run_cmd recordBoundary "SAME_CURRY_LEFT_AND_DIRECTIONAL_INSERTION"

private def coverPrincipal (p : ℕ) (i : Fin 4) : Coordinates p →L[ℝ] Coordinates (p+1) :=
  (pushDerivative p).comp ((directionalInsertion p i).comp
    (coverCoordinates p).symm.toContinuousLinearMap)

private def coverLower (p : ℕ) (B : ConnectionField) (Γ : ChristoffelField) (x : V4) :
    Coordinates p →L[ℝ] Coordinates (p+1) :=
  (pushDerivative p).comp ((originalCoverTensorLower p (B x) (Γ x)).comp
    (coverCoordinates p).symm.toContinuousLinearMap)

run_cmd recordBoundary "SAME_LITERAL_PRINCIPAL_AND_LOWER_OPERATORS"

private theorem coverLower_smooth (p : ℕ) (U : Set V4) (B : ConnectionField) (Γ : ChristoffelField)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (coverLower p B Γ) U := by
  apply contDiffOn_clm_apply.mpr
  intro a
  exact (pushDerivative p).contDiff.comp_contDiffOn
    ((original_cover_tensor_lower_smooth p U B Γ hB hΓ).clm_apply contDiffOn_const)

run_cmd recordBoundary "SAME_LOWER_OPERATOR_SMOOTH"

private theorem model_axis_expansion (v : V4) : (∑ i, v.ofLp i • Axis i) = v := by
  simpa only [Axis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    ModelBasis.sum_repr v

private theorem directional_insertion_sum (p : ℕ) (T : V4 →L[ℝ] CoverTensor p) :
    (∑ i, directionalInsertion p i (T (Axis i))) = T := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = ∑ i, v.ofLp i • T (Axis i) := by
      simp only [sum_apply, directionalInsertion,
        ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_congr rfl (fun _ _ => rfl)
    _ = T (∑ i, v.ofLp i • Axis i) := by simp
    _ = T v := by rw [model_axis_expansion]

run_cmd recordBoundary "RECONSTRUCTION_OF_THE_ACTUAL_DERIVATIVE"

set_option maxHeartbeats 120000 in
private theorem derivative_through_coordinates {V F G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (d : Fin 4 → V) (i : Fin 4)
    (f : V → F) (x : V) (hf : DifferentiableAt ℝ f x) :
    e.symm (coordD d i (e ∘ f) x) = coordD d i f x := by
  let c := e.toContinuousLinearMap
  have hd : fderiv ℝ (c ∘ f) x = c.comp (fderiv ℝ f x) := by
    rw [fderiv_comp x c.differentiableAt hf, c.fderiv]
  change e.symm (fderiv ℝ (c ∘ f) x (d i)) = fderiv ℝ f x (d i)
  rw [hd, ContinuousLinearMap.comp_apply]
  exact e.symm_apply_apply _

run_cmd recordBoundary "DERIVATIVE_COMMUTES_WITH_THE_EXACT_CONTINUOUS_EQUIVALENCE"

set_option maxHeartbeats 180000 in
private theorem coordinate_step (p : ℕ) (θ : V4 → CoverTensor p)
    (B : ConnectionField) (Γ : ChristoffelField) (x : V4)
    (hθ : DifferentiableAt ℝ θ x) :
    coverCoordinates (p+1) (originalCoverCovariantTensorStep p θ B Γ x) =
      (∑ i, coverPrincipal p i (coordD (V := V4) (F := Coordinates p) Axis i (coverCoordinates p ∘ θ) x)) +
        coverLower p B Γ x (coverCoordinates p (θ x)) := by
  let Dθ := fderiv ℝ θ x
  let correction := originalCoverTensorLower p (B x) (Γ x)
  have hPrincipal (i : Fin 4) :
      coverPrincipal p i (coordD (V := V4) (F := Coordinates p) Axis i (coverCoordinates p ∘ θ) x) =
        pushDerivative p (directionalInsertion p i (Dθ (Axis i))) := by
    change pushDerivative p (directionalInsertion p i
      ((coverCoordinates p).symm (coordD (V := V4) (F := Coordinates p) Axis i (coverCoordinates p ∘ θ) x))) = _
    rw [derivative_through_coordinates (coverCoordinates p) Axis i θ x hθ]
  have hLower :
      coverLower p B Γ x (coverCoordinates p (θ x)) =
        pushDerivative p (correction (θ x)) := by
    change pushDerivative p (correction ((coverCoordinates p).symm (coverCoordinates p (θ x)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  calc
    _ = pushDerivative p (Dθ + correction (θ x)) := rfl
    _ = pushDerivative p ((∑ i, directionalInsertion p i (Dθ (Axis i))) + correction (θ x)) := by
      rw [directional_insertion_sum]
    _ = pushDerivative p (∑ i, directionalInsertion p i (Dθ (Axis i))) +
        pushDerivative p (correction (θ x)) := (pushDerivative p).map_add _ _
    _ = (∑ i, pushDerivative p (directionalInsertion p i (Dθ (Axis i)))) +
        pushDerivative p (correction (θ x)) := by
      have hs : pushDerivative p (∑ i, directionalInsertion p i (Dθ (Axis i))) =
          ∑ i, pushDerivative p (directionalInsertion p i (Dθ (Axis i))) :=
        map_sum (pushDerivative p).toLinearMap.toAddMonoidHom _ Finset.univ
      exact congrArg (fun v => v + pushDerivative p (correction (θ x))) hs
    _ = _ := congrArg₂ (· + ·)
      (Finset.sum_congr rfl (fun i _ => (hPrincipal i).symm)) hLower.symm

run_cmd recordBoundary "SAME_COVER_FIRST_ORDER_STEP_IN_COORDINATES"

private theorem cover_ordered_coefficients (p m : ℕ) (U : Set V4) (hU : IsOpen U)
    (B : ConnectionField) (Γ : ChristoffelField)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ∃ coeff : (j : Fin (m+1)) → (Fin j.val → Fin 4) →
        V4 → (Coordinates p →L[ℝ] Coordinates (CovariantSobolev.tensorRank p m)),
      (∀ j i, ContDiffOn ℝ ∞ (coeff j i) U) ∧
      ∀ (θ : V4 → CoverTensor p), ContDiffOn ℝ ∞ θ U → ∀ x ∈ U,
        coverCoordinates (CovariantSobolev.tensorRank p m)
            (originalCoverCovariantTensorJetFamily p θ B Γ m x) =
          ∑ j, ∑ i, coeff j i x (orderedD Axis (List.ofFn i) (coverCoordinates p ∘ θ) x) := by
  induction m with
  | zero =>
    refine ⟨fun _ _ _ => ContinuousLinearMap.id ℝ (Coordinates p),
      fun _ _ => contDiffOn_const, ?_⟩
    intro θ _ x _
    rw [Fin.sum_univ_one]
    have hEmpty : (Finset.univ : Finset (Fin 0 → Fin 4)) = {Fin.elim0} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [hEmpty, Finset.sum_singleton]
    rfl
  | succ m ih =>
    obtain ⟨coeff,hCoeff,hFormula⟩ := ih
    let n := CovariantSobolev.tensorRank p m
    obtain ⟨next,hNext,hStep⟩ := next_ordered_coefficients Axis hU m coeff hCoeff
      (fun i _ => coverPrincipal n i) (coverLower n B Γ)
      (fun _ => contDiffOn_const) (coverLower_smooth n U B Γ hB hΓ)
    refine ⟨next,hNext,?_⟩
    intro θ hθ x hx
    let P := originalCoverCovariantTensorJetFamily p θ B Γ m
    have hP := original_cover_covariant_tensor_jet_family_smooth p U hU θ B Γ hθ hB hΓ m
    have hθcoord : ContDiffOn ℝ ∞ (coverCoordinates p ∘ θ) U :=
      (coverCoordinates p).toContinuousLinearMap.contDiff.comp_contDiffOn hθ
    change coverCoordinates (n+1) (originalCoverCovariantTensorStep n P B Γ x) = _
    rw [coordinate_step n P B Γ x
      ((hP.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))]
    exact hStep (coverCoordinates p ∘ θ) (coverCoordinates n ∘ P)
      hθcoord (hFormula θ hθ) x hx

run_cmd recordBoundary "SAME_COVER_COVARIANT_RECURSION_FROM_LITERAL_ORDERED_COORDINATE_OPERATORS"


private theorem inverse_coordinate_bound {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) : ∃ C > (0 : ℝ), ∀ t : F, ‖t‖ ≤ C * ‖e t‖ := by
  obtain ⟨C,hC,hBound⟩ := e.symm.toContinuousLinearMap.bound
  refine ⟨C,hC,?_⟩
  intro t
  have ht := hBound (e t)
  change ‖e.symm (e t)‖ ≤ C * ‖e t‖ at ht
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht

end CoverCoordinateOperator

open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent

set_option linter.style.haveILetI false in
private theorem native_norm_from_cover
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    let P := ASDGeometry.Complement S.completion;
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
    ∀ (s : Completion.Surface disk) (gc : SmoothMetric (n := 4) (Model 4)),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (u v : Model 4),
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v)) →
    ∀ (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
    ∃ M : ℝ, 0 < M ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p) (F : Model 4 → OriginalCoverTensorSpace p),
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart, z.val ∈ Q →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              ASDDomains.coefficientBasis (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ ≤
            M * ‖F z.val‖ := by
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  intro s gc hgc p Q hQ
  obtain ⟨A,hA,hAb⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact gc Q hQ
  have ht := same_original_normal_cover_tangent_equiv S.completion ν S.metricData hS.metric s
  rw [← hS.atlasReduction.1 s] at ht
  let d : ℝ := Fintype.card (Fin p → Fin 4)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hd1 : 1 ≤ d := by dsimp [d]; exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := Fin p → Fin 4)))
  refine ⟨d*A^p,mul_pos hd (pow_pos hA p),?_⟩
  intro T F hF z hz
  obtain ⟨e,he⟩ := ht z
  let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
  let bE := CFCMetricReadout.originalMetricONB S.metricData.metric q
  let u : Fin 4 → Model 4 := fun i => e.symm (toNative S.metricData.metric q (bE i))
  have huval (i : Fin 4) : ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (u i) =
      toNative S.metricData.metric q (bE i) := by
    rw [← he]
    exact e.apply_symm_apply _
  have hu (i : Fin 4) : ‖u i‖ ≤ A := by
    apply hAb z.val hz (u i)
    rw [hgc z (u i) (u i),huval i]
    change S.metricData.metric.tensor q (bE i).val (bE i).val ≤ 1
    rw [← PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
    simp only [bE.norm_eq_one,one_pow,le_refl]
  let Tp := physicalTensor S.metricData.metric q (T q)
  have hterm (a : Fin p → Fin 4) : ‖Tp (fun j => bE (a j))‖ ≤ ‖F z.val‖ * A^p := by
    have hread := congrArg (fun y => ‖y‖) (hF z (fun j => u (a j)))
    rw [(S.atlas.charts s).fiberIsometry z |>.norm_map] at hread
    simp_rw [huval] at hread
    have heq : ‖Tp (fun j => bE (a j))‖ = ‖F z.val (fun j => u (a j))‖ := by
      simpa only [Tp,physicalTensor_apply,toNative_apply] using hread.symm
    rw [heq]
    apply ((F z.val).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (F z.val).opNorm_nonneg
    calc
      (∏ j : Fin p, ‖u (a j)‖) ≤ ∏ _j : Fin p, A :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hu (a j))
      _ = A^p := by simp
  let R := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)‖
  have hR : R^2 ≤ d * (‖F z.val‖ * A^p)^2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis bE (T q)]
    calc
      (∑ a : Fin p → Fin 4, ‖Tp (fun j => bE (a j))‖^2) ≤
          ∑ _a : Fin p → Fin 4, (‖F z.val‖ * A^p)^2 := by
        apply Finset.sum_le_sum
        intro a _
        exact pow_le_pow_left₀ (norm_nonneg _) (hterm a) 2
      _ = d * (‖F z.val‖ * A^p)^2 := by simp [d]
  have hsq : R^2 ≤ ((d*A^p)*‖F z.val‖)^2 := by
    apply hR.trans
    calc
      d * (‖F z.val‖ * A^p)^2 ≤ d^2 * (‖F z.val‖ * A^p)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]) (sq_nonneg _)
      _ = ((d*A^p)*‖F z.val‖)^2 := by ring
  have hn : 0 ≤ (d*A^p)*‖F z.val‖ := mul_nonneg (mul_nonneg hd.le (pow_nonneg hA.le p)) (F z.val).opNorm_nonneg
  change R ≤ (d*A^p)*‖F z.val‖
  nlinarith [norm_nonneg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q))]

run_cmd recordBoundary "ACTUAL_COMPACT_METRIC_INVERSE_AND_NATIVE_CFC_NORM"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
    let r := Module.finrank ℝ ad;
    let bF := stdOrthonormalBasis ℝ ad;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let R := CovariantSobolev.tensorRank;
    let Cf := fun p => ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ad;
    let I := fun p => TensorHSReadout.Index 4 r p;
    let F := fun p => EuclideanSpace ℝ (I p);
    ∃ (B : V → V →L[ℝ] ad →L[ℝ] ad) (gc : SmoothMetric (n := 4) V)
      (coord : ∀ p, Cf p ≃L[ℝ] F p),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : Z, ∀ v w : V,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z v)
          (ASDAdjoint.coverTangent ν C.chart z w)) ∧
      (∀ p (v : Cf p) (i : I p),
        (coord p v).ofLp i = bF.repr (v (fun j => dir (i.1 j))) i.2) ∧
      let Γ := originalCoverChristoffelLinear gc;
      let d := fun (p : ℕ) (i : Fin 4) (f : V → F p) (x : V) => fderiv ℝ f x (dir i);
      let iter := fun (p : ℕ) (word : List (Fin 4)) (f : V → F p) => word.foldr (d p) f;
      ∀ p m : ℕ,
        ∃ coeff : (j : Fin (m + 1)) → (Fin j.val → Fin 4) → V → (F p →L[ℝ] F (R p m)),
          (∀ j i, ContDiffOn ℝ ∞ (coeff j i) U) ∧
          (∀ (θ : V → Cf p), ContDiffOn ℝ ∞ θ U → ∀ x ∈ U,
            coord (R p m) (originalCoverCovariantTensorJetFamily p θ B Γ m x) =
              ∑ j : Fin (m + 1), ∑ i : Fin j.val → Fin 4,
                coeff j i x (iter p (List.ofFn i) (coord p ∘ θ) x)) ∧
          ∀ (Q : Set V), IsCompact Q → Q ⊆ U → ∃ D > (0 : ℝ),
            (∀ (z : V), z ∈ Q →
              ∀ J₀ : (j : Fin (m + 1)) → (Fin j.val → Fin 4) → F p,
                ‖∑ j : Fin (m + 1), ∑ i : Fin j.val → Fin 4, coeff j i z (J₀ j i)‖ ≤
                  D * ∑ j : Fin (m + 1), ∑ i : Fin j.val → Fin 4, ‖J₀ j i‖) ∧
            ∀ (T : ASDAdjoint.CovariantTensor E p), CovariantSobolev.SmoothTensor ad T →
              ∀ (θ : V → Cf p), ContDiffOn ℝ ∞ θ U →
                (∀ (z : Z) (v : Fin p → V), θ z.val v = C.fiberIsometry z
                  (T (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
              ∀ z : Z, z.val ∈ Q →
                ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
                    (fun _ => 1) T m (pc z)‖ ≤
                  D * ∑ j : Fin (m + 1), ∑ i : Fin j.val → Fin 4,
                    ‖iter p (List.ofFn i) (coord p ∘ θ) z.val‖
:= by
  classical
  intro K disk ν omega S
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  intro hS s
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  obtain ⟨B,gc,hB,hMetric,hFamily⟩ :=
    same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let Γ := originalCoverChristoffelLinear gc
  refine ⟨B,gc,coverCoordinates,hB,hMetric,coverCoordinates_value,?_⟩
  intro p m
  obtain ⟨coeff,hCoeff,hFormula⟩ :=
    cover_ordered_coefficients p m U C.uniformizing_open B Γ hB.1
      (original_cover_christoffel_linear_smooth gc).contDiffOn
  refine ⟨coeff,hCoeff,hFormula,?_⟩
  intro Q hQ hQU
  obtain ⟨C₀,hC₀,hCoeffBound⟩ := coefficient_compact_bound coeff hCoeff Q hQ hQU
  obtain ⟨M,hM,hNative⟩ := native_norm_from_cover S hS s gc hMetric
    (CovariantSobolev.tensorRank p m) Q hQ
  obtain ⟨invBound,hInvPos,hInvBound⟩ :=
    inverse_coordinate_bound (coverCoordinates (CovariantSobolev.tensorRank p m))
  let D := max C₀ (M*invBound*C₀)
  refine ⟨D,hC₀.trans_le (le_max_left _ _),?_,?_⟩
  · intro x hx J₀
    exact (hCoeffBound J₀ x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro T hT θ hθ hRead z hz
  let q := ASDAdjoint.coverPoint ν C.chart z
  let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT m
  let F := originalCoverCovariantTensorJetFamily p θ B Γ m
  have hReads := (hFamily p T hT θ hθ hRead).2 m
  have hCFC := hNative Tj F hReads z hz
  have hJet : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T m q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (Tj q) := by
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    ext a
    simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT m q)
      (fun i => CovariantSobolev.metricFrame S.metricData.metric q (a.1 i))
    rw [← he]
  let θcoord := coverCoordinates p ∘ θ
  let jet (j : Fin (m+1)) (i : Fin j.val → Fin 4) :=
    orderedD Axis (List.ofFn i) θcoord z.val
  have hCoords : ‖coverCoordinates (CovariantSobolev.tensorRank p m) (F z.val)‖ ≤
      C₀ * ∑ j : Fin (m+1), ∑ i : Fin j.val → Fin 4, ‖jet j i‖ := by
    rw [hFormula θ hθ z.val (hQU hz)]
    exact hCoeffBound jet z.val hz
  have hInv := hInvBound (F z.val)
  rw [hJet]
  calc
    _ ≤ M * ‖F z.val‖ := hCFC
    _ ≤ M * (invBound * ‖coverCoordinates (CovariantSobolev.tensorRank p m) (F z.val)‖) :=
      mul_le_mul_of_nonneg_left hInv hM.le
    _ ≤ M * (invBound * (C₀ * ∑ j : Fin (m+1), ∑ i : Fin j.val → Fin 4, ‖jet j i‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hCoords hInvPos.le) hM.le
    _ = (M*invBound*C₀) * ∑ j : Fin (m+1), ∑ i : Fin j.val → Fin 4, ‖jet j i‖ := by
      simp only [mul_assoc]
    _ ≤ D * ∑ j : Fin (m+1), ∑ i : Fin j.val → Fin 4, ‖jet j i‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

run_cmd recordBoundary "SAME_NATIVE_CFC_JET_REVERSE_COMPACT_BOUND"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators
