import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDOneNativeReferenceOperatorHasTheActualGlobalParametrix

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1420:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_63e31a67180a_B1420_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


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
        Finset.sum_const_zero, add_zero, read] <;> rfl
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

private def rectangularMatrixOperator {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] :
    Matrix I J ℝ →L[ℝ] (EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

private theorem rectangularMatrixOperator_smooth {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (m : V → Matrix I J ℝ)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) U) :
    ContDiffOn ℝ ∞ (fun x => rectangularMatrixOperator (m x)) U := by
  have hMatrix : ContDiffOn ℝ ∞ m U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hm i)
  exact rectangularMatrixOperator.contDiff.comp_contDiffOn hMatrix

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

run_cmd recordBoundary "SMOOTH_RECTANGULAR_OPERATOR_AND_COMPACT_COEFFICIENT_BOUND"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_regular_covariant_jets_are_finite_smooth_ordered_coordinate_jet_combinations :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let R := fun k => CovariantSobolev.tensorRank 0 k;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let d := fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i;
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g A.val.val DA a bF k;
    let δ := fun (i : Fin 4) (f : V → W 0) (x : V) => fderiv ℝ f x (d i);
    let ordinary := fun (word : List (Fin 4)) (f : V → W 0) => word.foldr δ f;
    let cov := fun (f : V → W 0) (k : ℕ) =>
      Nat.rec (motive := fun k => V → W (R k)) f (fun k prev => op (R k) prev) k;
    ∀ k : ℕ,
      ∃ coeff : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → V → (W 0 →L[ℝ] W (R k)),
        (∀ j i, ContDiffOn ℝ ∞ (coeff j i) U) ∧
        (∀ f : V → W 0, ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
          cov f k z =
            ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, coeff j i z (ordinary (List.ofFn i) f z)) ∧
        (∀ (T : ASDAdjoint.CovariantTensor E 0) (hT : CovariantSobolev.SmoothTensor ad T),
          ∀ z ∈ U,
            cov (read0 T) k z =
              AdjointTensorChartReadout.localReadout E J
                (p := CovariantSobolev.tensorRank 0 k) g a bF
                  (AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT k) z) ∧
        ∀ (Q : Set V), IsCompact Q → Q ⊆ U → ∃ C > (0 : ℝ),
          ∀ (J₀ : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → W 0) (z : V), z ∈ Q →
            ‖∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, coeff j i z (J₀ j i)‖ ≤
              C * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖J₀ j i‖ := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  letI : MeasurableSpace P := borel P
  intro E J g ad _hGeom A DA a V I W R U d bF read0 op δ ordinary cov k
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  let principal (p : ℕ) (i : Fin 4) (z : V) : W p →L[ℝ] W (p+1) :=
    rectangularMatrixOperator
      (AdjointTensorLocalOperator.principalMatrix G g a ASDDomains.coefficientDimension p i z)
  let lower (p : ℕ) (z : V) : W p →L[ℝ] W (p+1) :=
    rectangularMatrixOperator (AdjointTensorLocalOperator.zeroOrderMatrix E J g A.val.val DA a bF p z)
  have hPrincipal (p : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (principal p i) U :=
    rectangularMatrixOperator_smooth _ (AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g a _ p i)
  have hLower (p : ℕ) : ContDiffOn ℝ ∞ (lower p) U :=
    rectangularMatrixOperator_smooth _ (AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g A.val.val DA a bF p)
  have hOp (p : ℕ) (f : V → W p) (z : V) :
      op p f z = (∑ i, principal p i z (coordD d i f z)) + lower p z (f z) := rfl
  have hNative (n : ℕ) (T : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ad T) (z : V) (hz : z ∈ U) :
      cov (read0 T) n z =
        AdjointTensorChartReadout.localReadout E J g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT n) z := by
    induction n generalizing z with
    | zero =>
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      rfl
    | succ n ih =>
      let TN := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT n
      have hTN := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A.val.val DA T hT n
      let Rn := AdjointTensorChartReadout.localReadout E J g a bF TN
      have hEq : cov (read0 T) n =ᶠ[𝓝 z] Rn := by
        filter_upwards [hU.mem_nhds hz] with x hx
        exact ih x hx
      have hStep : op (R n) (cov (read0 T) n) z = op (R n) Rn z := by
        simp only [hOp, coordD, hEq.eq_of_nhds, hEq.fderiv_eq]
      change op (R n) (cov (read0 T) n) z = _
      rw [hStep, AdjointHigherCovariantJets.smoothJetTensor_succ]
      exact AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
        E J g A.val.val DA a bF (R n) TN hTN z hz
  have hExpansion (n : ℕ) :
      ∃ C : (j : Fin (n+1)) → (Fin j.val → Fin 4) → V → (W 0 →L[ℝ] W (R n)),
        (∀ j w, ContDiffOn ℝ ∞ (C j w) U) ∧
        ∀ f : V → W 0, ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
          cov f n z = ∑ j, ∑ w, C j w z (ordinary (List.ofFn w) f z) := by
    induction n with
    | zero =>
      refine ⟨fun _ _ _ => ContinuousLinearMap.id ℝ (W 0), fun _ _ => contDiffOn_const, ?_⟩
      intro f _hf z _hz
      rw [Fin.sum_univ_one]
      have hEmpty : (Finset.univ : Finset (Fin 0 → Fin 4)) = {Fin.elim0} := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim _ _
      rw [hEmpty, Finset.sum_singleton]
      rfl
    | succ n ih =>
      obtain ⟨C,hSmooth,hRep⟩ := ih
      obtain ⟨C',hSmooth',hRep'⟩ :=
        next_ordered_coefficients d hU n C hSmooth (principal (R n)) (lower (R n))
          (hPrincipal (R n)) (hLower (R n))
      refine ⟨C', hSmooth', ?_⟩
      intro f hf z hz
      change op (R n) (cov f n) z = _
      rw [hOp]
      exact hRep' f (cov f n) hf (hRep f hf) z hz
  obtain ⟨C,hSmooth,hRep⟩ := hExpansion k
  exact ⟨C,hSmooth,hRep,fun T hT z hz => hNative k T hT z hz,
    coefficient_compact_bound C hSmooth⟩

run_cmd recordBoundary "LITERAL_NATIVE_RANK_AND_ORDERED_COMBINATION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators
