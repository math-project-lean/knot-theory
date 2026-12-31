import KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.Dots.Development
open SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip

namespace KnotHolonomy.ProofExecution20261113.B2859ActualOriginalTargetSignedFubini

/-- Independent signed physical quadratic product, before substituting its original time moment. -/
private theorem actual_target_quadratic_fubini_factor (s : TargetSetup) (a : TargetCore s) :
    (∫ z : ℝ × Complement s.x.representative,
      ramp z.1 * (targetConeRatio s z.2 * coneQuadraticTrace s a z.2)
        ∂((volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)).prod (complementMeasure s.x.representative)) =
      (∫ t in Icc (-1 : ℝ) 1, ramp t) *
        ∫ p, targetConeRatio s p * coneQuadraticTrace s a p ∂complementMeasure s.x.representative :=
  integral_prod_mul ramp (fun p => targetConeRatio s p * coneQuadraticTrace s a p)

/-- Independent signed physical cubic product on that same native measure. -/
private theorem actual_target_cubic_fubini_factor (s : TargetSetup) (a : TargetCore s) :
    (∫ z : ℝ × Complement s.x.representative,
      (ramp z.1)^2 * (targetConeRatio s z.2 * coneCubicTrace s a z.2)
        ∂((volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)).prod (complementMeasure s.x.representative)) =
      (∫ t in Icc (-1 : ℝ) 1, (ramp t)^2) *
        ∫ p, targetConeRatio s p * coneCubicTrace s a p ∂complementMeasure s.x.representative :=
  integral_prod_mul (fun t : ℝ => (ramp t)^2) (fun p => targetConeRatio s p * coneCubicTrace s a p)

/-- Independent physical evaluation of the genuine original signed core CS.
The original product and its cone coefficients are taken from the first object,
and the two time factors are integrated rather than evaluated by definition. -/
theorem original_signed_target_core_CS_has_its_exact_two_fubini_terms
    (s : TargetSetup)
    (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order) :
    coreChernSimons s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a =
      -(1 / (4 * Real.pi ^ 2)) *
        ((∫ q, coneQuadraticTrace s a q ∂patchedConeMeasure s.x.representative (s.degree : ℝ)) +
          (2 / 3 : ℝ) * ∫ q, coneCubicTrace s a q ∂patchedConeMeasure s.x.representative (s.degree : ℝ)) := by
  let K := s.x.representative
  let time : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)
  let round := complementMeasure K
  let R (p : Complement K) := patchedConeVolumeRatio K (s.degree : ℝ) (1 : Circle) p
  let F (z : ℝ × Complement K) := -HonestLift.cylinderKappaDensity (1 : Circle)
    (affineNativeFamily K s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order a) z
  let Q (p : Complement K) := R p * coneQuadraticTrace s a p
  let C (p : Complement K) := R p * coneCubicTrace s a p
  have hf : Integrable F (time.prod round) := by
    have h := the_original_target_core_has_its_integrable_signed_Chern_Simons_strip s a
    change Integrable F ((HonestLift.cylinderMeasure K).restrict (HonestLift.cylinderStrip K)) at h
    rw [target_original_strip_measure_is_its_restricted_time_product s] at h
    exact h
  obtain ⟨⟨hQ,iQ⟩,⟨_,iC⟩⟩ := target_round_cone_trace_integrals_exact s a
  have iQ' :
      (∫ p, coneQuadraticTrace s a p ∂patchedConeMeasure K (s.degree : ℝ)) = ∫ p, Q p ∂round := iQ
  have iC' :
      (∫ p, coneCubicTrace s a p ∂patchedConeMeasure K (s.degree : ℝ)) = ∫ p, C p ∂round := iC
  have hramp : Continuous ramp := (continuous_id.add continuous_const).div_const 2
  have htime : Integrable ramp time := hramp.continuousOn.integrableOn_Icc
  have hfirst : Integrable (fun z : ℝ × Complement K => ramp z.1 * Q z.2) (time.prod round) :=
    htime.mul_prod hQ
  have hF : F = fun z : ℝ × Complement K =>
      -(1 / (8 * Real.pi ^ 2)) * (ramp z.1 * Q z.2 + (ramp z.1)^2 * C z.2) := by
    funext z
    exact target_signed_native_strip_density_has_two_actual_cone_rows s a z.1 z.2
  have htotal : Integrable (fun z : ℝ × Complement K =>
      ramp z.1 * Q z.2 + (ramp z.1)^2 * C z.2) (time.prod round) := by
    refine (hf.const_mul (-(8 * Real.pi ^ 2))).congr ?_
    filter_upwards [] with z
    rw [hF]
    field_simp [Real.pi_ne_zero] <;> ring
  have hsecond : Integrable (fun z : ℝ × Complement K => (ramp z.1)^2 * C z.2) (time.prod round) := by
    refine (htotal.sub hfirst).congr ?_
    filter_upwards [] with z
    change (ramp z.1 * Q z.2 + (ramp z.1)^2 * C z.2) - ramp z.1 * Q z.2 =
      (ramp z.1)^2 * C z.2
    ring
  have ht₁ : (∫ t, ramp t ∂time) = 1 :=
    target_original_strip_time_moments.1
  have ht₂ : (∫ t, (ramp t)^2 ∂time) = 2/3 :=
    target_original_strip_time_moments.2
  change 2 * (∫ z, F z ∂(HonestLift.cylinderMeasure K).restrict (HonestLift.cylinderStrip K)) = _
  have fubQ :
      (∫ z : ℝ × Complement K, ramp z.1 * Q z.2 ∂time.prod round) =
        (∫ t, ramp t ∂time) * ∫ p, Q p ∂round :=
    actual_target_quadratic_fubini_factor s a
  have fubC :
      (∫ z : ℝ × Complement K, (ramp z.1)^2 * C z.2 ∂time.prod round) =
        (∫ t, (ramp t)^2 ∂time) * ∫ p, C p ∂round :=
    actual_target_cubic_fubini_factor s a
  rw [target_original_strip_measure_is_its_restricted_time_product s, hF,
    integral_const_mul, integral_add hfirst hsecond, fubQ, fubC, ht₁, ht₂, ← iQ', ← iC']
  ring

example :
∀ (s : TargetSetup)
  (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order),
  coreChernSimons s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order a =
    -(1 / (4 * Real.pi ^ 2)) *
      ((∫ q, coneQuadraticTrace s a q ∂patchedConeMeasure s.x.representative (s.degree : ℝ)) +
        (2 / 3 : ℝ) * ∫ q, coneCubicTrace s a q ∂patchedConeMeasure s.x.representative (s.degree : ℝ)) :=
  original_signed_target_core_CS_has_its_exact_two_fubini_terms

#print axioms original_signed_target_core_CS_has_its_exact_two_fubini_terms


open Lean Elab Command

private def actualB2859Value (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.thmInfo h) => some h.value
  | some (.defnInfo h) => some h.value
  | _ => none

private def actualB2859Application? (v : Expr) (n : Name) (arity : Nat) : Option Expr :=
  v.find? (fun e => e.getAppFn.isConstOf n && e.getAppNumArgs == arity)

private def actualB2859ReferencedPrivate? (v : Expr) (suffix : String) : Option Name :=
  (v.find? fun e => match e with
    | .const n _ => n.toString.endsWith suffix
    | _ => false).bind fun e => match e with
    | .const n _ => some n
    | _ => none

private def leadingB2859Arity : Nat → Expr → Nat
  | 0, _ => 0
  | f + 1, .forallE _ _ b _ => leadingB2859Arity f b + 1
  | f + 1, .letE _ _ _ b _ => leadingB2859Arity f b
  | f + 1, .mdata _ b => leadingB2859Arity f b
  | _ + 1, _ => 0

private def nativeB2859BinderIndex : Nat → Nat → Name → Expr → Option Nat
  | 0, _, _, _ => none
  | f + 1, i, name, .forallE n _ b _ =>
    if n == name then some i else nativeB2859BinderIndex f (i + 1) name b
  | f + 1, i, name, .letE _ _ _ b _ => nativeB2859BinderIndex f i name b
  | f + 1, i, name, .mdata _ b => nativeB2859BinderIndex f i name b
  | _ + 1, _, _, _ => none

run_cmd do
  let env ← getEnv
  let root := ``original_signed_target_core_CS_has_its_exact_two_fubini_terms
  let some d := env.find? root | throwError "Missing original B2859 cold result {root}"
  let some v := actualB2859Value env root | throwError "Missing actual cold proof value"
  let required := [(``the_original_target_core_has_its_integrable_signed_Chern_Simons_strip,2),
    (``target_original_strip_measure_is_its_restricted_time_product,1),
    (``target_round_cone_trace_integrals_exact,2),
    (``target_signed_native_strip_density_has_two_actual_cone_rows,4),
    (``target_original_strip_time_moments,0)]
  for (n,k) in required do
    unless (actualB2859Application? v n k).isSome do
      throwError "B2859 actual cold missing: {root} -> {n} with {k} arguments"
    if (actualB2859Application? d.type n k).isSome then
      throwError "B2859 required actual call only displays in contract: {n}"
    logInfo m!"B2859_NATIVE_ACTUAL_COLD_USE root={root} head={n} argc={k}"
  let fub := ``MeasureTheory.integral_prod_mul
  let some fj := env.find? fub | throwError "Original Fubini principle not imported"
  let ar := leadingB2859Arity 64 fj.type
  let some timeArg := nativeB2859BinderIndex 64 0 (Name.mkSimple "f") fj.type
    | throwError "Exact imported Fubini time argument binder f missing"
  let some coneArg := nativeB2859BinderIndex 64 0 (Name.mkSimple "g") fj.type
    | throwError "Exact imported Fubini cone argument binder g missing"
  let quad := ``actual_target_quadratic_fubini_factor
  let cube := ``actual_target_cubic_fubini_factor
  let findPhysicalFactor (h trace : Name) : CommandElabM Expr := do
    unless (actualB2859Application? v h 2).isSome do
      throwError "Original cold proof does not consume the actual specialized physical Fubini factor {h}"
    let some vv := actualB2859Value env h | throwError "Missing actual selected physical Fubini factor proof {h}"
    let some app := actualB2859Application? vv fub ar | throwError "No actual overloaded Fubini proof value {h}"
    unless ((app.getAppArgs[coneArg]!).find? (fun e => e.getAppFn.isConstOf trace && e.getAppNumArgs == 3)).isSome do
      throwError "Actual cone factor is not the original trace {trace}"
    logInfo m!"B2859_NATIVE_ACTUAL_TYPED_FUBINI_EDGE root={root} head={h} argc=2"
    pure app
  let firstUse ← findPhysicalFactor quad ``coneQuadraticTrace
  let secondUse ← findPhysicalFactor cube ``coneCubicTrace
  unless secondUse.getAppArgs[timeArg]! != firstUse.getAppArgs[timeArg]! &&
      secondUse.getAppArgs[coneArg]! != firstUse.getAppArgs[coneArg]! do
    throwError "The two retained Fubini proof values do not have distinct original time and cone arguments"
  logInfo m!"B2859_NATIVE_ACTUAL_FUBINI_DIFFERENT_ROWS root={root} head={fub} argc={ar} different_time_and_cone_arguments=true"
  let val (n : Name) : CommandElabM Expr := do
    let some e := actualB2859Value env n | throwError "Missing actual retained B2859 proof {n}"
    return e
  let check (src dst : Name) (arity : Nat) : CommandElabM Unit := do
    let e ← val src
    unless (actualB2859Application? e dst arity).isSome do
      throwError "Original B2859 native parent actual application missing {src} -> {dst} at arity {arity}"
    logInfo m!"B2859_NATIVE_ACTUAL_PRODUCER_USE root={src} head={dst} argc={arity}"
  let checkNative (src dst : Name) : CommandElabM Unit := do
    let some j := env.find? dst | throwError "Missing original source/environment constant {dst}"
    let n := leadingB2859Arity 64 j.type
    check src dst n
  let follow (src : Name) (suffix : String) : CommandElabM Name := do
    let e ← val src
    let some dst := actualB2859ReferencedPrivate? e suffix
      | throwError "Missing actual retained B2859 proof-value edge {src} -> {suffix}"
    let some j := env.find? dst | throwError "Unresolved original private supplier {dst}"
    check src dst (leadingB2859Arity 64 j.type)
    pure dst
  check ``target_affine_native_time_slot_exact
    ``KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic.original_actual_time_slot_exact 11
  check ``FirstOrderCoverage.actual_target_first_cone_component_bound
    ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates.actual_component_le_full_jet 8
  checkNative ``target_reference_is_flat
    ``KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetReferenceForm_flat
  checkNative ``target_affine_native_curvature_reads_actual_two_rows
    ``KnotHolonomy.Dots.Development.GaugeGeometry.complementCurvature_affine_expansion
  let hD := ``FirstOrderCoverage.actual_target_D1_is_antisymmetrized_first_cone_jet
  checkNative hD ``KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul.torsion_free
  checkNative hD ``KnotHolonomy.Dots.Development.GaugeGeometry.nativeCovariantExteriorDerivative_apply
  checkNative ``FirstOrderCoverage.actual_target_core_rows_have_one_global_bound
    ``KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.regularCoverSmooth_global_bound
  checkNative ``target_round_cone_trace_integrals_exact
    ``KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_integral_of_integrable
  checkNative ``actual_target_CS_cone_rows_integrable
    ``KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite
  let hden := ``target_signed_native_strip_density_has_two_actual_cone_rows
  let hQ ← follow hden ".target_quadratic_trace_coordinate_transfer"
  let hvol ← follow hQ ".target_true_coordinate_volume_factor"
  checkNative hQ ``KnotHolonomy.Dots.Development.ChernSimonsFunctional.nativeThreeForm_eq_cone_coefficient
  checkNative hvol ``KnotHolonomy.Dots.Development.SphereIntegration.nativeCoordinateFrame_outward_det

end KnotHolonomy.ProofExecution20261113.B2859ActualOriginalTargetSignedFubini
