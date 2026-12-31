import KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons
import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedSeriesHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations
import KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualGradientHessianAndCriticality

def ExpectedWholeB2870 : Prop :=
  ∀ (s : TargetSetup),
    let U := s.BanachSpace
    let K := s.x.representative
    let A := targetReference s.x
    let hn : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
    let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
    ∃ (C : ℝ) (Q : U →L[ℝ] U →L[ℝ] ℝ) (T : CubicForm U)
      (hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order),
      let F := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
      0 ≤ C ∧ NativePhysicalL4At s C ∧ OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric U T ∧
      (∀ u : U, F u = -(1 / (4 * Real.pi ^ 2)) * (Q u u + (2 / 3 : ℝ) * T ![u,u,u])) ∧
      (∀ u : U, HasFDerivAt F (fderiv ℝ F u) u ∧
        HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) u) u) ∧
      (∀ u h : U, fderiv ℝ F u h =
        -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h])) ∧
      (∀ u h k : U, fderiv ℝ (fderiv ℝ F) u h k =
        -(1 / (4 * Real.pi ^ 2)) * (Q h k + Q k h + 4 * T ![u,h,k])) ∧
      HasFDerivAt F (0 : U →L[ℝ] ℝ) 0 ∧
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

private theorem appendEightNativeConjuncts
    {G0 G1 G2 G3 G4 G5 G6 G7 F : Prop}
    (old : G0 ∧ G1 ∧ G2 ∧ G3 ∧ G4 ∧ G5 ∧ G6 ∧ G7) (tail : F) :
    G0 ∧ G1 ∧ G2 ∧ G3 ∧ G4 ∧ G5 ∧ G6 ∧ G7 ∧ F :=
  ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,old.2.2.2.2.1,old.2.2.2.2.2.1,
    old.2.2.2.2.2.2.1,old.2.2.2.2.2.2.2,tail⟩

theorem the_same_original_target_has_its_native_cs_frechet_hessian_and_actual_criticality :
    ExpectedWholeB2870 := by
  intro s
  exact Exists.elim (@KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations.originalTargetUnperturbedCSVariations s)
    (fun C hC => Exists.elim hC
      (fun Q hQ => Exists.elim hQ
        (fun T hT => Exists.elim hT (fun hcs htail =>
          let analytic := htail.2.2.2.2
          let hframe := @KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality.actualOriginalCriticalityOnSameSuppliedFrame
            s Q T hcs (fun u => (analytic.1 u).1) analytic.2.1 analytic.2.2.2
          let hcomplete := appendEightNativeConjuncts htail hframe
          ⟨C,Q,T,hcs,hcomplete⟩))))


def IndependentOriginalWholeB2870 : Prop :=
  ∀ s : TargetSetup,
    let K := s.x.representative
    let A := targetReference s.x
    let U := BanachConfiguration K s.degree s.exponent s.degree_ne_zero A s.order
    let hν : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
    let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
    ∃ C : ℝ, ∃ Q : U →L[ℝ] U →L[ℝ] ℝ, ∃ T : CubicForm U,
      ∃ hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order,
        let f := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
        0 ≤ C ∧ NativePhysicalL4At s C ∧ OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric U T ∧
        (∀ u : U, f u = (-(1 / (4 * Real.pi ^ 2))) * (Q u u + (2 / 3 : ℝ) * T ![u, u, u])) ∧
        (∀ u : U, HasFDerivAt f (fderiv ℝ f u) u ∧
          HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) u) u) ∧
        (∀ u h : U, fderiv ℝ f u h =
          (-(1 / (4 * Real.pi ^ 2))) * (Q h u + Q u h + 2 * T ![u, u, h])) ∧
        (∀ u h k : U, fderiv ℝ (fderiv ℝ f) u h k =
          (-(1 / (4 * Real.pi ^ 2))) * (Q h k + Q k h + 4 * T ![u, h, k])) ∧
        HasFDerivAt f (0 : U →L[ℝ] ℝ) 0 ∧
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

example : ExpectedWholeB2870 = IndependentOriginalWholeB2870 := rfl
example : IndependentOriginalWholeB2870 := the_same_original_target_has_its_native_cs_frechet_hessian_and_actual_criticality

end KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualGradientHessianAndCriticality

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualGradientHessianAndCriticality.the_same_original_target_has_its_native_cs_frechet_hessian_and_actual_criticality
  let rows : Array (Name × Name × Nat × String) := #[
    (`KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations.originalTargetUnperturbedCSVariations,`KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations,1,"B2870_internal_A_same_native_variations"),
    (`KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality.actualOriginalCriticalityOnSameSuppliedFrame,`KnotHolonomy.ProofExecution20261113.B2870SameNativeSuppliedFrameCriticality,7,"B2870_internal_B_same_witness_native_supplied_frame")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let uses ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 768 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2870_WHOLE_MISSING_DECLARATION {n}"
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
  unless (← pending.get).isEmpty do throwError "B2870_WHOLE_REACHABILITY_LIMIT"
  for (c,home,k,label) in rows do
    let mh := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i]!)
    unless mh == some home do throwError "B2870_WHOLE_PARENT_MODULE_MISMATCH {label} got {mh}"
    let us := (← uses.get).filter (fun t => t.1 == c)
    let ar := us.foldl (fun m x => max m x.2.2) 0
    unless ar == k do throwError "B2870_WHOLE_ACTUAL_PARENT_MISSING {label} expected {k} actual {ar}"
    logInfo m!"B2870_NATIVE_WHOLE_ACTUAL_PARENT {label} argCount={ar} through={(us.filter (fun z => z.2.2 == ar)).toList}"
  let ax ← Lean.collectAxioms root
  unless ax.size == 3 && ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "B2870_WHOLE_WRONG_AXIOMS {root} {ax}"
  logInfo m!"B2870_NATIVE_WHOLE_ACTUAL_STD3 {root} {ax}"
