import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1478:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d17edf386969_B1478_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

private theorem product_update_read
    {I V : Type} [Fintype I] [DecidableEq I]
    (read : V → ℝ) (tail : I → V) (i : I) (value : V) :
    (∏ j, read (Function.update tail i value j)) =
      read value * ∏ j ∈ Finset.univ.erase i, read (tail j) := by
  calc
    (∏ j, read (Function.update tail i value j)) =
        read (Function.update tail i value i) *
          ∏ j ∈ Finset.univ.erase i, read (Function.update tail i value j) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    _ = _ := by
      rw [Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem profile_jet_value
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : V → V → V → V) (time : V → ℝ) (O : Set V)
    (hO : IsOpen O) (hTime : ContDiffOn ℝ ∞ time O)
    (hParallel : ∀ x ∈ O, ∀ u v : V,
      (fderiv ℝ (fderiv ℝ time) x) u v = fderiv ℝ time x (Γ x u v))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let J := Nat.rec (motive := fun k => V → (Fin k → V) → ℝ)
      (fun x _ => φ (time x)) (fun k Jprev x v =>
        let tail := fun i : Fin k => v i.succ
        fderiv ℝ (fun y : V => Jprev y tail) x (v 0) -
          ∑ i : Fin k, Jprev x (Function.update tail i (Γ x (v 0) (tail i))))
    ∀ (k : ℕ) (x : V), x ∈ O → ∀ v : Fin k → V,
      J k x v = iteratedDeriv k φ (time x) * ∏ i, fderiv ℝ time x (v i) := by
  classical
  intro J k
  induction k with
  | zero =>
    intro x _ v
    simp [J, iteratedDeriv_zero]
  | succ k ih =>
    intro x hx v
    let tail : Fin k → V := fun i => v i.succ
    let A : V → ℝ := fun y => iteratedDeriv k φ (time y)
    let B (i : Fin k) : V → ℝ := fun y => fderiv ℝ time y (tail i)
    have hNear : (fun y => J k y tail) =ᶠ[𝓝 x] (fun y => A y * ∏ i, B i y) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact ih y hy tail
    have hTimeD : DifferentiableAt ℝ time x :=
      ((hTime x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hDtSmooth : ContDiffOn ℝ ∞ (fderiv ℝ time) O :=
      hTime.fderiv_of_isOpen hO (by simp)
    have hDt : DifferentiableAt ℝ (fderiv ℝ time) x :=
      ((hDtSmooth x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hA : HasFDerivAt A (iteratedDeriv (k + 1) φ (time x) • fderiv ℝ time x) x := by
      rw [iteratedDeriv_succ]
      exact ((hφ.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (time x)).hasDerivAt
        |>.comp_hasFDerivAt x hTimeD.hasFDerivAt
    have hB (i : Fin k) : DifferentiableAt ℝ (B i) x :=
      hDt.clm_apply (differentiableAt_const (tail i))
    have hBApply (i : Fin k) : fderiv ℝ (B i) x (v 0) =
        fderiv ℝ time x (Γ x (v 0) (tail i)) := by
      change fderiv ℝ (fun y => fderiv ℝ time y (tail i)) x (v 0) = _
      rw [fderiv_clm_apply hDt (differentiableAt_const (tail i))]
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact hParallel x hx (v 0) (tail i)
    have hProd : DifferentiableAt ℝ (fun y => ∏ i, B i y) x :=
      (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (hB i).hasFDerivAt).differentiableAt
    have hProdApply : fderiv ℝ (fun y => ∏ i, B i y) x (v 0) =
        ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, B j x) *
          fderiv ℝ time x (Γ x (v 0) (tail i)) := by
      rw [fderiv_finsetProd (fun i _ => hB i)]
      simp only [sum_apply, smul_apply,
        smul_eq_mul, hBApply]
    have hCorrection :
        (∑ i : Fin k, J k x (Function.update tail i (Γ x (v 0) (tail i)))) =
          A x * ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, B j x) *
            fderiv ℝ time x (Γ x (v 0) (tail i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih x hx, product_update_read]
      change A x * (_ * _) = A x * (_ * _)
      rw [mul_comm (fderiv ℝ time x (Γ x (v 0) (tail i)))]
    change fderiv ℝ (fun y => J k y tail) x (v 0) -
        (∑ i : Fin k, J k x (Function.update tail i (Γ x (v 0) (tail i)))) = _
    rw [hNear.fderiv_eq, fderiv_fun_mul hA.differentiableAt hProd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hA.fderiv, hProdApply, hCorrection, Fin.prod_univ_succ]
    simp only [smul_apply, smul_eq_mul]
    change A x * _ + (∏ i, B i x) *
        (iteratedDeriv (k + 1) φ (time x) * fderiv ℝ time x (v 0)) -
        A x * _ = iteratedDeriv (k + 1) φ (time x) *
          (fderiv ℝ time x (v 0) * ∏ i, B i x)
    rw [add_sub_cancel_left]
    ring

run_cmd recordBoundary "PROFILE_VALUE_CHECKED"

private theorem profile_jet_bound
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (time : V → ℝ) (m : V → V → V → ℝ) (x : V)
    (hUnit : ∀ v : V, (fderiv ℝ time x v)^2 ≤ m x v v)
    (k : ℕ) (v : Fin k → V) (a : ℝ) :
    |a * ∏ i, fderiv ℝ time x (v i)| ≤
      |a| * ∏ i, Real.sqrt (m x (v i) (v i)) := by
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_) (abs_nonneg _)
  intro i _
  exact Real.abs_le_sqrt (hUnit (v i))

run_cmd recordBoundary "PROFILE_BOUND_CHECKED"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_same_original_parallel_time_has_its_literal_all_order_profile_jets_on_the_full_axis :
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
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk) (e : Bool),
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let em := ASDGeometry.openEndMap (d := disk) e;
    let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
    let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
    ∃ gc : SmoothMetric (n := 4) V,
      let g := S.metricData.metric;
      let m := fun (x u v : V) =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
        m z.val u v = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
      (∀ k : ℤ, MapsTo (ASDAdjoint.deckCoordinates ν k) O O ∧
        Set.EqOn (time ∘ ASDAdjoint.deckCoordinates ν k) time O) ∧
      (∀ x ∈ O, ∀ u v : V,
        (fderiv ℝ (fderiv ℝ time) x) u v =
          fderiv ℝ time x (originalCoverChristoffelLinear gc x u v) ∧
        (fderiv ℝ time x v)^2 ≤ m x v v) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
        let J := Nat.rec (motive := fun k => V → (Fin k → V) → ℝ)
          (fun x _ => φ (time x)) (fun k Jprev x v =>
            let tail := fun i : Fin k => v i.succ;
            fderiv ℝ (fun y : V => Jprev y tail) x (v 0) -
              ∑ i : Fin k, Jprev x
                (Function.update tail i (originalCoverChristoffelLinear gc x (v 0) (tail i))));
        ∀ (k : ℕ) (x : V), x ∈ O → ∀ v : Fin k → V,
          J k x v = iteratedDeriv k φ (time x) * ∏ i, fderiv ℝ time x (v i) ∧
          |J k x v| ≤ |iteratedDeriv k φ (time x)| * ∏ i, Real.sqrt (m x (v i) (v i)) := by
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
  intro hGeom s e C V U F em O time
  obtain ⟨gc, hMetric, hOpen, hTime, hDeck, hParallel, _⟩ :=
    OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection.the_same_original_outward_time_has_its_unit_parallel_full_axis_direction
      S hGeom s e
  refine ⟨gc, hMetric, hOpen, hTime, hDeck, hParallel, ?_⟩
  intro φ hφ J k x hx v
  have hEq : J k x v = iteratedDeriv k φ (time x) * ∏ i, fderiv ℝ time x (v i) :=
    profile_jet_value (fun x u v => originalCoverChristoffelLinear gc x u v) time O
      hOpen hTime (fun x hx u v => (hParallel x hx u v).1) φ hφ k x hx v
  refine ⟨hEq, ?_⟩
  rw [hEq]
  let m : V → V → V → ℝ := fun x u v =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  exact profile_jet_bound time m x (fun v => (hParallel x hx 0 v).2) k v _

run_cmd recordBoundary "ORIGINAL_WITNESS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives
