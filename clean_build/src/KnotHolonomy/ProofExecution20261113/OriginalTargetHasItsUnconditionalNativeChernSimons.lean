import KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4
import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic
import KnotHolonomy.ProofExecution20261113.B2859ActualOriginalTargetSignedFubini
import KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic
import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic
import KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip.FirstOrderCoverage
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons

def ExpectedWholeB2867 : Prop :=
  ∀ (s : TargetSetup),
    let U := s.BanachSpace
    let K := s.x.representative
    let A := targetReference s.x
    let μ := patchedConeMeasure K (s.degree : ℝ)
    let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
    ∃ (C : ℝ) (Q : U →L[ℝ] U →L[ℝ] ℝ)
      (T : OriginalTargetChernSimonsHasItsActualBanachCubic.CubicForm U)
      (hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order),
      0 ≤ C ∧ NativePhysicalL4At s C ∧ OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric U T ∧
      (∀ a : TargetCore s, T ![j a,j a,j a] = (∫ p, coneCubicTrace s a p ∂μ)) ∧
      (∀ x : U,
        chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs x =
          -(1 / (4 * Real.pi^2)) * (Q x x + (2 / 3 : ℝ) * T ![x,x,x])) ∧
      (∀ x : U,
        ‖chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs x +
          (1 / (4 * Real.pi^2)) * Q x x‖ ≤ (2 * C ^ 2 / Real.pi^2) * ‖x‖^3) ∧
      (∀ x : U,
        ‖chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs x‖ ≤
          (3 / Real.pi^2) * ‖x‖^2 + (2 * C ^ 2 / Real.pi^2) * ‖x‖^3) ∧
      ContDiff ℝ ∞ (chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs) ∧
      (∀ x : U,
        HasFDerivAt (chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs)
          (fderiv ℝ (chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs) x) x)

open KnotHolonomy.ProofExecution20261113.B2859ActualOriginalTargetSignedFubini
open KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000

/-- The actual physical L4 on the same TargetSetup is supplied by its original B2861. -/
theorem the_same_original_target_has_its_unconditional_native_chern_simons_realization : ExpectedWholeB2867 := by
  intro s
  obtain ⟨C,hC,hPhysical⟩ := @KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4.the_original_target_core_has_its_actual_physical_L4 s
  have hL4 : NativePhysicalL4At s C := hPhysical
  obtain ⟨O,T,hBound,hSym,hMixed,hDiag,hUO,hUT⟩ :=
    the_same_target_native_cubic_trace_extends_to_its_actual_banach_space s C hC hL4
  obtain ⟨Q,hQN,hQ,hMixedQ,hDiagQ⟩ :=
    the_same_target_native_quadratic_trace_extends_to_its_actual_banach_space s
  let U := s.BanachSpace
  let K := s.x.representative
  let A := targetReference s.x
  let μ := patchedConeMeasure K (s.degree : ℝ)
  let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
  let cs := coreChernSimons K s.degree s.exponent s.degree_ne_zero A s.order
  let k : ℝ := 1 / (4 * Real.pi^2)
  let F : U → ℝ := fun x => -k * (Q x x + (2/3 : ℝ)*T ![x,x,x])
  have hd : Continuous (fun x : U => (![x,x,x] : Fin 3 → U)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_id
  have hQcont : Continuous (fun x : U => Q x x) := by fun_prop
  have hF : Continuous F :=
    continuous_const.mul (hQcont.add (continuous_const.mul (T.cont.comp hd)))
  have hf (a : TargetCore s) : F (j a) = cs a := by
    have h : cs a = -k *
        ((∫ p, coneQuadraticTrace s a p ∂μ) + (2/3 : ℝ) * (∫ p, coneCubicTrace s a p ∂μ)) :=
      original_signed_target_core_CS_has_its_exact_two_fubini_terms s a
    change -k * (Q (j a) (j a) + (2/3 : ℝ) * T ![j a,j a,j a]) = cs a
    rw [(hDiagQ a).2,(hDiag a).2]
    exact h.symm
  have hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order := by
    refine ⟨fun a => the_original_target_core_has_its_integrable_signed_Chern_Simons_strip s a,
      ⟨F,⟨hF,hf⟩,?_⟩⟩
    intro G hG
    exact continuous_real_eq_of_same_dense_read j (original_target_same_core_has_dense_native_j s)
      hG.1 hF (fun a => (hG.2 a).trans (hf a).symm)
  let W := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
  have hW : W = F := by
    have hchoose : Continuous W ∧ ∀ a : TargetCore s, W (j a) = cs a :=
      Classical.choose_spec hcs.2.exists
    exact continuous_real_eq_of_same_dense_read j (original_target_same_core_has_dense_native_j s)
      hchoose.1 hF (fun a => (hchoose.2 a).trans (hf a).symm)
  have hSmooth := the_original_realized_chern_simons_is_its_smooth_banach_cubic
    K s.degree s.exponent s.degree_ne_zero A s.order hcs
  have hk : 0 ≤ k := by positivity
  have hTc (x : U) : ‖T ![x,x,x]‖ ≤ 12*C ^ 2*‖x‖^3 := by
    calc
      _ ≤ 12*C ^ 2*‖x‖*‖x‖*‖x‖ := (hBound x x x).2.1
      _ = 12*C ^ 2*‖x‖^3 := by ring
  have hTscaled (x : U) : k * (2/3 : ℝ) * ‖T ![x,x,x]‖ ≤
      (2*C ^ 2/Real.pi^2)*‖x‖^3 := by
    calc
      _ ≤ k * (2 / 3 : ℝ) * (12*C ^ 2*‖x‖^3) :=
        mul_le_mul_of_nonneg_left (hTc x) (mul_nonneg hk (by norm_num))
      _ = _ := by dsimp only [k]; field_simp [Real.pi_ne_zero] <;> ring
  have hQscaled (x : U) : k * ‖Q x x‖ ≤ (3/Real.pi^2)*‖x‖^2 := by
    calc
      _ ≤ k * (12*‖x‖*‖x‖) := mul_le_mul_of_nonneg_left (hQ x x) hk
      _ = _ := by dsimp only [k]; field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨C,Q,T,hcs,hC,hL4,hSym,fun a => (hDiag a).2,fun x => congrFun hW x,?_,?_,
    hSmooth.2.2.1,hSmooth.2.2.2⟩
  · intro x
    change ‖W x + k * Q x x‖ ≤ _
    rw [hW]
    have he : F x + k * Q x x = -(k*(2/3 : ℝ)) * T ![x,x,x] := by dsimp [F]; ring
    rw [he,norm_mul,norm_neg,Real.norm_of_nonneg (mul_nonneg hk (by norm_num))]
    exact hTscaled x
  · intro x
    change ‖W x‖ ≤ _
    rw [hW]
    have e : F x = -k * Q x x + (-(k*(2/3 : ℝ))) * T ![x,x,x] := by dsimp [F]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_neg,norm_neg,Real.norm_of_nonneg hk,
      Real.norm_of_nonneg (mul_nonneg hk (by norm_num))]
    exact add_le_add (hQscaled x) (hTscaled x)

def IndependentOriginalWholeB2867 : Prop :=
  ∀ s : TargetSetup,
    let U := s.BanachSpace
    let K := s.x.representative
    let A := targetReference s.x
    let μ := patchedConeMeasure K (s.degree : ℝ)
    let j := coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order
    ∃ (C : ℝ) (Q : U →L[ℝ] U →L[ℝ] ℝ)
      (T : OriginalTargetChernSimonsHasItsActualBanachCubic.CubicForm U)
      (hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order),
      0 ≤ C ∧ NativePhysicalL4At s C ∧ OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric U T ∧
      (∀ a : TargetCore s, T ![j a, j a, j a] = (∫ p, coneCubicTrace s a p ∂μ)) ∧
      (∀ x : U, chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs x =
        -(1 / (4 * Real.pi ^ 2)) * (Q x x + (2 / 3 : ℝ) * T ![x, x, x])) ∧
      (∀ x : U, ‖chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs x +
        (1 / (4 * Real.pi ^ 2)) * Q x x‖ ≤ (2 * C ^ 2 / Real.pi ^ 2) * ‖x‖ ^ 3) ∧
      (∀ x : U, ‖chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs x‖ ≤
        (3 / Real.pi ^ 2) * ‖x‖ ^ 2 + (2 * C ^ 2 / Real.pi ^ 2) * ‖x‖ ^ 3) ∧
      ContDiff ℝ ∞ (chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs) ∧
      (∀ x : U, HasFDerivAt (chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs)
        (fderiv ℝ (chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs) x) x)

example : ExpectedWholeB2867 = IndependentOriginalWholeB2867 := rfl
example : IndependentOriginalWholeB2867 := the_same_original_target_has_its_unconditional_native_chern_simons_realization

end KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons.the_same_original_target_has_its_unconditional_native_chern_simons_realization
  let rows : Array (Name × Name × Nat × String) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4.the_original_target_core_has_its_actual_physical_L4,`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4,1,"B2861_actual_same_original_physical_L4"),
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.the_same_target_native_cubic_trace_extends_to_its_actual_banach_space,`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic,4,"B2865_original_same_U_symmetric_cubic"),
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic.original_target_same_core_has_dense_native_j,`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic,1,"B2865_actual_same_j_dense"),
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic.the_same_target_native_quadratic_trace_extends_to_its_actual_banach_space,`KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachQuadratic,1,"B2860_actual_Q_same_target"),
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip.the_original_target_core_has_its_integrable_signed_Chern_Simons_strip,`KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip,2,"B2859_original_signed_integrable_strip"),
    (`KnotHolonomy.ProofExecution20261113.B2859ActualOriginalTargetSignedFubini.original_signed_target_core_CS_has_its_exact_two_fubini_terms,`KnotHolonomy.ProofExecution20261113.B2859ActualOriginalTargetSignedFubini,2,"B2859_protected_actual_signed_core_Fubini_not_pub"),
    (`KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic.the_original_realized_chern_simons_is_its_smooth_banach_cubic,`KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic,7,"B2857_actual_original_smooth_receiver_with_constructed_hcs")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let uses ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 768 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2867_WHOLE_MISSING_DECLARATION {n}"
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
  unless (← pending.get).isEmpty do throwError "B2867_WHOLE_REACHABILITY_LIMIT"
  for (c,home,k,label) in rows do
    let mh := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i]!)
    unless mh == some home do throwError "B2867_WHOLE_PARENT_MODULE_MISMATCH {label} got {mh}"
    let us := (← uses.get).filter (fun t => t.1 == c)
    let ar := us.foldl (fun m x => max m x.2.2) 0
    unless ar == k do throwError "B2867_WHOLE_ACTUAL_PARENT_MISSING {label} expected {k} actual {ar}"
    logInfo m!"B2867_NATIVE_WHOLE_ACTUAL_PARENT {label} argCount={ar} through={(us.filter (fun z => z.2.2 == ar)).toList}"
  let ax ← Lean.collectAxioms root
  unless ax.size == 3 && ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "B2867_WHOLE_WRONG_AXIOMS {root} {ax}"
  logInfo m!"B2867_NATIVE_WHOLE_ACTUAL_STD3 {root} {ax}"
