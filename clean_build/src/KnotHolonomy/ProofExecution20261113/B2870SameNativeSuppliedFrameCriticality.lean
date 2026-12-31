import KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons
import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

noncomputable section

open Set Function Filter MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic
open KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality

def ExpectedSuppliedNativeFrameB2870 (s : TargetSetup)
    (Q : s.BanachSpace →L[ℝ] s.BanachSpace →L[ℝ] ℝ) (T : CubicForm s.BanachSpace)
    (hcs : ChernSimonsRealizationGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order) : Prop :=
  let U := s.BanachSpace
  let K := s.x.representative
  let A := targetReference s.x
  let hn : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
  let F := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
  (∀ (g : ℕ → IntrinsicGenerator K)
    (X : ActualOriginalSignedSeriesFrame K s.degree s.exponent hn A s.order g),
    let G := fun (p : Perturbation) =>
      perturbedFunctional K s.degree s.exponent s.degree_ne_zero A s.order X.Q X.banach hcs p
    let D := fun (p : Perturbation) (u : U) => fderiv ℝ F u + (2 : ℝ) • X.fullDerivative p u
    (∀ (p : Perturbation) (u : U),
      HasFDerivAt (G p) (D p u) u ∧
      (∀ h : U, D p u h =
        -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h]) +
          2 * X.fullDerivative p u h) ∧
      (IsCritical K s.degree s.exponent s.degree_ne_zero A s.order X.Q X.banach hcs p u ↔
        ∀ v : TargetCore s,
          -(1 / (4 * Real.pi ^ 2)) * (Q (j v) u + Q u (j v) + 2 * T ![u,u,j v]) +
            2 * X.fullDerivative p u (j v) = 0)) ∧
    (∀ (p : Perturbation) (a v : TargetCore s),
      let x := j a
      let h := j v
      HasSum (fun i => coefficient X.Q p i * (X.atom i).signedPhysicalInsertion x h)
        (X.fullDerivative p x h) ∧
      D p x h =
        -(1 / (4 * Real.pi ^ 2)) * (Q h x + Q x h + 2 * T ![x,x,h]) +
          2 * (∑' i, coefficient X.Q p i * (X.atom i).signedPhysicalInsertion x h)) ∧
    IsCritical K s.degree s.exponent s.degree_ne_zero A s.order X.Q X.banach hcs (0 : Perturbation) 0)

private theorem realContinuousLinearMap_eq_zero_of_nonpos_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (h : ‖L‖ ≤ 0) : L = (0 : E →L[ℝ] ℝ) := by
  have hz : ‖L‖ = 0 := le_antisymm h (norm_nonneg L)
  exact norm_eq_zero.mp hz

theorem actualOriginalCriticalityOnSameSuppliedFrame (s : TargetSetup)
    (Q : s.BanachSpace →L[ℝ] s.BanachSpace →L[ℝ] ℝ) (T : CubicForm s.BanachSpace)
    (hcs : ChernSimonsRealizationGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order)
    (hDer : ∀ u : s.BanachSpace,
      let F := chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order hcs
      HasFDerivAt F (fderiv ℝ F u) u)
    (hD : ∀ u h : s.BanachSpace,
      let F := chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order hcs
      fderiv ℝ F u h = -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h]))
    (h0 :
      let F := chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order hcs
      HasFDerivAt F (0 : s.BanachSpace →L[ℝ] ℝ) 0) :
    ExpectedSuppliedNativeFrameB2870 s Q T hcs := by
  dsimp only [ExpectedSuppliedNativeFrameB2870]
  intro g X
  let U := s.BanachSpace
  let K := s.x.representative
  let A := targetReference s.x
  let hn : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
  let F := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
  have hD0 : fderiv ℝ F 0 = (0 : U →L[ℝ] ℝ) := h0.fderiv
  have hj : DenseRange j :=
    @KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.original_target_same_core_has_dense_native_j s
  let G := fun (p : Perturbation) =>
    perturbedFunctional K s.degree s.exponent s.degree_ne_zero A s.order X.Q X.banach hcs p
  let D := fun (p : Perturbation) (u : U) => fderiv ℝ F u + (2 : ℝ) • X.fullDerivative p u
  have hX := @KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative.ActualOriginalSignedSeriesFrame.hasItsNativeFirstVariation
    K s.degree s.exponent hn A s.order g X
  have hDG (p : Perturbation) (u : U) : HasFDerivAt (G p) (D p u) u := by
    have hp := (hX p).2.2.2.2.1 u
    have hformula : G p = (fun w : U => F w + 2 * X.nativeValue p w) := rfl
    rw [hformula]
    exact (hDer u).add (hp.const_mul (2 : ℝ))
  have hEval (p : Perturbation) (u h : U) : D p u h =
      -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h]) +
        2 * X.fullDerivative p u h := by
    calc
      D p u h = fderiv ℝ F u h + 2 * X.fullDerivative p u h := by
        change (fderiv ℝ F u + (2 : ℝ) • X.fullDerivative p u) h = _
        rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      _ = _ := congrArg (fun x : ℝ => x + 2 * X.fullDerivative p u h) (hD u h)
  refine ⟨?_,?_,?_⟩
  · intro p u
    refine ⟨hDG p u,hEval p u,?_⟩
    constructor
    · intro hc v
      have hh : D p u = 0 := (hDG p u).unique hc
      have hv : D p u (j v) = 0 :=
        congrArg (fun L : U →L[ℝ] ℝ => L (j v)) hh
      exact (hEval p u (j v)).symm.trans hv
    · intro hzero
      have hFun : (fun w : U => D p u w) = (fun _ : U => (0 : ℝ)) :=
        @KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.continuous_real_eq_of_same_dense_read
          (TargetCore s) U _ j hj (fun w => D p u w) (fun _ => 0)
            (D p u).continuous continuous_const
            (fun v => (hEval p u (j v)).trans (hzero v))
      have hmap : D p u = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        exact congrFun hFun v
      change HasFDerivAt (G p) (0 : U →L[ℝ] ℝ) u
      simpa only [hmap] using hDG p u
  · intro p a v
    have hS := (hX p).2.2.2.2.2.2 a v
    refine ⟨hS,?_⟩
    change D p (j a) (j v) = _
    rw [hEval,hS.tsum_eq]
  · have hz : ‖X.fullDerivative (0 : Perturbation) (0 : U)‖ ≤ ‖(0 : Perturbation)‖ :=
      ((hX (0 : Perturbation)).2.2.1 (0 : U)).2
    have hn0 : ‖X.fullDerivative (0 : Perturbation) (0 : U)‖ ≤ 0 :=
      hz.trans_eq (norm_zero : ‖(0 : Perturbation)‖ = 0)
    have hX0 : X.fullDerivative (0 : Perturbation) (0 : U) = 0 := by
      let L : U →L[ℝ] ℝ := X.fullDerivative (0 : Perturbation) (0 : U)
      have hL : ‖L‖ ≤ 0 := hn0
      exact realContinuousLinearMap_eq_zero_of_nonpos_norm L hL
    have hk : D (0 : Perturbation) (0 : U) = 0 := by
      change fderiv ℝ F 0 + (2 : ℝ) • X.fullDerivative (0 : Perturbation) (0 : U) = 0
      rw [hD0,hX0,smul_zero,add_zero]
    change HasFDerivAt (G (0 : Perturbation)) (0 : U →L[ℝ] ℝ) 0
    simpa only [hk] using (hDG (0 : Perturbation) (0 : U))

def IndependentSuppliedNativeFrameB2870 (s : TargetSetup)
    (Q : s.BanachSpace →L[ℝ] s.BanachSpace →L[ℝ] ℝ) (T : CubicForm s.BanachSpace)
    (hcs : ChernSimonsRealizationGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order) : Prop :=
  let K := s.x.representative
  let A := targetReference s.x
  let U := BanachConfiguration K s.degree s.exponent s.degree_ne_zero A s.order
  let hν : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
  let f := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
  (∀ (generators : ℕ → IntrinsicGenerator K)
    (frame : ActualOriginalSignedSeriesFrame K s.degree s.exponent hν A s.order generators),
    let fπ := fun (p : Perturbation) =>
      perturbedFunctional K s.degree s.exponent s.degree_ne_zero A s.order frame.Q frame.banach hcs p
    let dπ := fun (p : Perturbation) (u : U) => fderiv ℝ f u + (2 : ℝ) • frame.fullDerivative p u
    (∀ (p : Perturbation) (u : U),
      HasFDerivAt (fπ p) (dπ p u) u ∧
      (∀ h : U, dπ p u h =
        (-(1 / (4 * Real.pi ^ 2))) * (Q h u + Q u h + 2 * T ![u, u, h]) +
          2 * frame.fullDerivative p u h) ∧
      (IsCritical K s.degree s.exponent s.degree_ne_zero A s.order frame.Q frame.banach hcs p u ↔
        ∀ v : Core K s.degree s.exponent s.degree_ne_zero A s.order,
          (-(1 / (4 * Real.pi ^ 2))) * (Q (j v) u + Q u (j v) + 2 * T ![u, u, j v]) +
            2 * frame.fullDerivative p u (j v) = 0)) ∧
    (∀ (p : Perturbation) (a v : Core K s.degree s.exponent s.degree_ne_zero A s.order),
      let u := j a
      let h := j v
      HasSum (fun i => coefficient frame.Q p i * (frame.atom i).signedPhysicalInsertion u h)
        (frame.fullDerivative p u h) ∧
      dπ p u h =
        (-(1 / (4 * Real.pi ^ 2))) * (Q h u + Q u h + 2 * T ![u, u, h]) +
          2 * (∑' i, coefficient frame.Q p i * (frame.atom i).signedPhysicalInsertion u h)) ∧
    IsCritical K s.degree s.exponent s.degree_ne_zero A s.order frame.Q frame.banach hcs
      (0 : Perturbation) 0)

example : ExpectedSuppliedNativeFrameB2870 = IndependentSuppliedNativeFrameB2870 := rfl

def IndependentSuppliedFrameProofB2870 : Prop :=
  ∀ (s : TargetSetup)
    (Q : s.BanachSpace →L[ℝ] s.BanachSpace →L[ℝ] ℝ) (T : CubicForm s.BanachSpace)
    (hcs : ChernSimonsRealizationGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order)
    (hDer : ∀ u : s.BanachSpace,
      let F := chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order hcs
      HasFDerivAt F (fderiv ℝ F u) u)
    (hD : ∀ u h : s.BanachSpace,
      let F := chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order hcs
      fderiv ℝ F u h = -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h]))
    (h0 :
      let F := chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order hcs
      HasFDerivAt F (0 : s.BanachSpace →L[ℝ] ℝ) 0),
    IndependentSuppliedNativeFrameB2870 s Q T hcs

example : IndependentSuppliedFrameProofB2870 := actualOriginalCriticalityOnSameSuppliedFrame

end KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality.actualOriginalCriticalityOnSameSuppliedFrame
  let rows : Array (Name × Name × Nat × String) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.original_target_same_core_has_dense_native_j,`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic,1,"B2865_original_same_j_dense"),
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.continuous_real_eq_of_same_dense_read,`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic,10,"B2865_actual_real_zero_equalizer"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative.ActualOriginalSignedSeriesFrame.hasItsNativeFirstVariation,`KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative,8,"B2854_actual_same_native_frame_first_variation")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let uses ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 768 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2870_STAGE_B_MISSING_DECLARATION {n}"
    let some proof := decl.value? (allowOpaque := true) | continue
    let visit : BaseIO Unit := proof.forEach fun x => do
      if let .const c _ := x then
        if (env.getModuleIdxFor? c).isNone && !(← seen.get).contains c then
          seen.modify (·.push c)
          pending.modify (·.push c)
      if x.isApp then
        if let .const c _ := x.getAppFn then
          if rows.any (fun t => t.1 == c) then
            uses.modify (·.push (c,n,x.getAppNumArgs'))
    liftM visit
  unless (← pending.get).isEmpty do throwError "B2870_STAGE_B_REACHABILITY_LIMIT"
  for (c,home,k,label) in rows do
    let mh := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i]!)
    unless mh == some home do throwError "B2870_STAGE_B_PARENT_MODULE_MISMATCH {label} got {mh}"
    let us := (← uses.get).filter (fun t => t.1 == c)
    let ar := us.foldl (fun m x => max m x.2.2) 0
    unless ar == k do throwError "B2870_STAGE_B_ACTUAL_PARENT_MISSING {label} expected {k} actual {ar}"
    logInfo m!"B2870_NATIVE_STAGE_B_ACTUAL_PARENT {label} argCount={ar} through={(us.filter (fun z => z.2.2 == ar)).toList}"
  let ax ← Lean.collectAxioms root
  unless ax.size == 3 && ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "B2870_STAGE_B_WRONG_AXIOMS {root} {ax}"
  logInfo m!"B2870_NATIVE_STAGE_B_ACTUAL_STD3 {root} {ax}"
