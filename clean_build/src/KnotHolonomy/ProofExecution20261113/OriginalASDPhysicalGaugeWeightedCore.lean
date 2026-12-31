import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module

open Filter Set MeasureTheory Manifold Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Nat Manifold MeasureTheory

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice


run_cmd Lean.logInfo "AGY30:PHYSICAL_SMALL_GAUGE_AFFINE_EXP_BEGIN_NOT_PASS"

section AffineExponential

variable {A X Y : Type*}
variable [NormedAddCommGroup A] [NormedSpace ℝ A]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The bounded affine generator is evaluated on the augmented carrier of a
one-form and its scalar translation coordinate. Its last component is zero. -/
private def affineGenerator (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A) :
    X →L[ℝ] ((A × ℝ) →L[ℝ] (A × ℝ)) :=
  let first := ContinuousLinearMap.fst ℝ A ℝ
  let last := ContinuousLinearMap.snd ℝ A ℝ
  let linear := ((ContinuousLinearMap.compL ℝ (A × ℝ) A A).flip first).comp bracket
  let translation := (ContinuousLinearMap.smulRightL ℝ (A × ℝ) A last).comp covariant
  (ContinuousLinearMap.compL ℝ (A × ℝ) A (A × ℝ)
    (ContinuousLinearMap.inl ℝ A ℝ)).comp (linear - translation)

private theorem affineGenerator_apply
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A) (ξ : X) (a : A × ℝ) :
    affineGenerator bracket covariant ξ a = (bracket ξ a.1 - a.2 • covariant ξ, 0) := by
  simp [affineGenerator, ContinuousLinearMap.compL_apply]

private def affineExponential
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A) (z : A × X) : A :=
  (NormedSpace.exp (affineGenerator bracket covariant z.2) (z.1, 1)).1

private theorem affineExponential_zero
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A) (a : A) :
    affineExponential bracket covariant (a, 0) = a := by
  simp [affineExponential, NormedSpace.exp_zero]

variable [CompleteSpace A]

private theorem affineExponential_smooth
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A) :
    ContDiff ℝ ∞ (affineExponential bracket covariant) := by
  have hexp : ContDiff ℝ ∞
      (NormedSpace.exp : ((A × ℝ) →L[ℝ] (A × ℝ)) → ((A × ℝ) →L[ℝ] (A × ℝ))) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  have hmodel : ContDiff ℝ ∞
      (fun z : A × X => NormedSpace.exp (affineGenerator bracket covariant z.2)) :=
    hexp.comp ((affineGenerator bracket covariant).contDiff.comp contDiff_snd)
  have hinput : ContDiff ℝ ∞ (fun z : A × X => (z.1, (1 : ℝ))) :=
    contDiff_fst.prodMk contDiff_const
  exact (hmodel.clm_apply hinput).fst

private theorem affineExponential_strict_derivative
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A) :
    HasStrictFDerivAt (affineExponential bracket covariant)
      (ContinuousLinearMap.fst ℝ A X - covariant.comp (ContinuousLinearMap.snd ℝ A X))
      (0, 0) := by
  let B := (A × ℝ) →L[ℝ] (A × ℝ)
  let gen := (affineGenerator bracket covariant).comp (ContinuousLinearMap.snd ℝ A X)
  let input := (ContinuousLinearMap.inl ℝ A ℝ).comp (ContinuousLinearMap.fst ℝ A X)
  have hbase : gen (0, 0) = 0 := by
    change gen (0 : A × X) = 0
    exact map_zero gen
  have hExp : HasStrictFDerivAt (NormedSpace.exp : B → B) (1 : B →L[ℝ] B)
      (gen (0, 0)) := by
    rw [hbase]
    exact hasStrictFDerivAt_exp_zero
  have hGen : HasStrictFDerivAt (fun z : A × X => NormedSpace.exp (gen z))
      ((1 : B →L[ℝ] B).comp gen) (0, 0) :=
    hExp.comp (0, 0) gen.hasStrictFDerivAt
  have hInput : HasStrictFDerivAt (fun z : A × X => (z.1, (1 : ℝ))) input (0, 0) := by
    convert input.hasStrictFDerivAt.const_add (0, (1 : ℝ)) using 1
    funext z
    simp [input]
  have h := (ContinuousLinearMap.fst ℝ A ℝ).hasStrictFDerivAt.comp (0, 0)
    (hGen.clm_apply hInput)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  change
    (ContinuousLinearMap.fst ℝ A ℝ)
        (NormedSpace.exp (gen (0, 0)) (input z) + gen z (0, 1)) =
      z.1 - covariant z.2
  rw [hbase, NormedSpace.exp_zero]
  simp [gen, input, affineGenerator_apply, sub_eq_add_neg]

private theorem normalizedResidual_strict_derivative
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A)
    (gauge : A →L[ℝ] Y) (Eh : X ≃L[ℝ] Y)
    (hEh : gauge.comp covariant = Eh.toContinuousLinearMap) :
    HasStrictFDerivAt (fun z => gauge (affineExponential bracket covariant z))
      (gauge.comp (ContinuousLinearMap.fst ℝ A X) -
        Eh.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A X)) (0, 0) := by
  refine (gauge.hasStrictFDerivAt.comp (0, 0)
    (affineExponential_strict_derivative bracket covariant)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  have handoff := congrArg (fun L : X →L[ℝ] Y => L z.2) hEh
  change gauge (covariant z.2) = Eh z.2 at handoff
  change gauge (z.1 - covariant z.2) = gauge z.1 - Eh z.2
  rw [map_sub, handoff]

omit [CompleteSpace A] in
private theorem normalizedResidual_absorption
    (act : A × X → A) (gauge : A →L[ℝ] Y) (Eh : X ≃L[ℝ] Y)
    (hder : HasStrictFDerivAt (fun z => gauge (act z))
      (gauge.comp (ContinuousLinearMap.fst ℝ A X) -
        Eh.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A X)) (0, 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ (a : A) (ξ : X), ‖a‖ < ε → ‖ξ‖ < ε →
      ‖gauge (act (a, ξ)) - gauge (act (a, 0)) + Eh ξ‖ ≤ η * ‖ξ‖ := by
  have h := (Asymptotics.isLittleO_iff.mp hder.isLittleO) hη
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨ε, hε, fun a ξ ha hξ => ?_⟩
  have hnear : ((a, ξ), (a, (0 : X))) ∈ Metric.ball ((0, 0), (0, 0)) ε := by
    change dist ((a, ξ), (a, (0 : X))) (0 : (A × X) × (A × X)) < ε
    rw [dist_zero_right]
    simpa [Prod.norm_def, hε] using And.intro ha hξ
  have hbound := hball ((a, ξ), (a, (0 : X))) hnear
  simpa [Prod.sub_def, Prod.norm_def, sub_self, sub_zero, zero_sub, norm_zero,
    max_eq_right (norm_nonneg ξ)] using hbound


/-- Intertwining two bounded generators also intertwines their completed
exponentials on the same initial vector. This is applied to the actual
point evaluation of the native one-form and its affine coordinate. -/
private theorem exponentialIntertwinesContinuousEvaluation
    {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    (F : B →L[ℝ] C) (D : B →L[ℝ] B) (E : C →L[ℝ] C)
    (hDE : F.comp D = E.comp F) (x : B) :
    F (NormedSpace.exp D x) = NormedSpace.exp E (F x) := by
  have hp (n : ℕ) : F ((D ^ n) x) = (E ^ n) (F x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change F (D ((D ^ n) x)) = E ((E ^ n) (F x))
      calc
        F (D ((D ^ n) x)) = E (F ((D ^ n) x)) :=
          congrArg (fun L : B →L[ℝ] C => L ((D ^ n) x)) hDE
        _ = _ := congrArg E ih
  have hsD := (ContinuousLinearMap.apply ℝ B x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
  have hsE := (ContinuousLinearMap.apply ℝ C (F x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) E)
  have hsDF := F.hasSum hsD
  have hterm :
      (fun n : ℕ => F ((ContinuousLinearMap.apply ℝ B x) ((n !⁻¹ : ℝ) • (D ^ n)))) =
      (fun n : ℕ => (ContinuousLinearMap.apply ℝ C (F x)) ((n !⁻¹ : ℝ) • (E ^ n))) := by
    funext n
    simp only [ContinuousLinearMap.apply_apply, map_smul, hp]
  rw [hterm] at hsDF
  exact hsDF.unique hsE

/-- The correction uses the same high inverse appearing in the derivative.
Its graph is the zero set of the exact residual used for absorption. -/
private theorem affineExponential_localCoulombRetraction [CompleteSpace X] [CompleteSpace Y]
    (bracket : X →L[ℝ] A →L[ℝ] A) (covariant : X →L[ℝ] A)
    (gauge : A →L[ℝ] Y) (Eh : X ≃L[ℝ] Y)
    (hEh : gauge.comp covariant = Eh.toContinuousLinearMap)
    (O : Set (A × X)) (hO : IsOpen O) (h0 : (0, 0) ∈ O) :
    let act := affineExponential bracket covariant;
    ∃ (U : Set A) (V : Set X) (σ : A → X),
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧ σ 0 = 0 ∧
      MapsTo σ U V ∧ ContDiffOn ℝ ∞ σ U ∧
      HasFDerivAt σ (Eh.symm.toContinuousLinearMap.comp gauge) 0 ∧
      (∀ a ∈ U, ∀ ξ ∈ V, (a, ξ) ∈ O ∧ (gauge (act (a, ξ)) = 0 ↔ ξ = σ a)) ∧
      (∀ a ∈ U, gauge (act (a, σ a)) = 0 ∧ (act (a, σ a) = a ↔ gauge a = 0)) := by
  let act := affineExponential bracket covariant
  have hEq := (normalizedResidual_strict_derivative bracket covariant gauge Eh hEh).hasFDerivAt
  obtain ⟨U, V, σ, hU, hV, h0U, h0V, hσ0, hσV, hσ, hgraph, hder, _, _, hfixed⟩ :=
    OriginalASDCompactAnchorScalarCoulomb.original_exponential_gauge_has_an_exact_local_coulomb_retraction
      A X Y act gauge Eh O hO h0 (affineExponential_smooth bracket covariant).contDiffOn
      (fun a _ => affineExponential_zero bracket covariant a) hEq
  exact ⟨U, V, σ, hU, hV, h0U, h0V, hσ0, hσV, hσ, hder, hgraph, hfixed⟩
end AffineExponential

run_cmd Lean.logInfo "AGY30:PHYSICAL_SMALL_GAUGE_AFFINE_EXP_END_NOT_PASS"



run_cmd Lean.logInfo "AGY30:PHYSICAL_SMALL_GAUGE_LITERAL_AFFINE_FORMULA_BEGIN_NOT_PASS"

section LiteralAffineFormula

variable {C B : Type*}
variable [NormedRing C] [NormedAlgebra ℝ C] [CompleteSpace C]
variable [NormedRing B] [NormedAlgebra ℝ B]

/-- The derivative of the actual exponential connection change follows from
the same first jet by its ordered, noncommutative Leibniz rule. Here the
inclusion maps the high coefficient into its literal lower algebra value. -/
private theorem exponentialWeakJet_affineODE
    (incl : C →ₐ[ℝ] B) (hIncl : Continuous incl)
    (jet : C →L[ℝ] B)
    (hLeibniz : ∀ x y : C, jet (x * y) = jet x * incl y + incl x * jet y)
    (ξ : C) (a : B) :
    let path := fun t : ℝ => NormedSpace.exp (t • ξ);
    let action := fun t : ℝ => (incl (path t) * a - jet (path t)) * incl (path (-t));
    action 0 = a ∧ ∀ t : ℝ,
      HasDerivAt action (incl ξ * action t - action t * incl ξ - jet ξ) t := by
  let path := fun t : ℝ => NormedSpace.exp (t • ξ)
  let u := fun t : ℝ => incl (path t)
  let w := fun t : ℝ => incl (path (-t))
  let j := fun t : ℝ => jet (path t)
  let action := fun t : ℝ => (u t * a - j t) * w t
  let inclL : C →L[ℝ] B := ⟨incl.toLinearMap, hIncl⟩
  change action 0 = a ∧ ∀ t : ℝ,
    HasDerivAt action (incl ξ * action t - action t * incl ξ - jet ξ) t
  have hJ1 : jet (1 : C) = 0 := by
    have hj := hLeibniz (1 : C) 1
    simp only [one_mul, map_one, mul_one] at hj
    have hz : jet (1 : C) + 0 = jet 1 + jet 1 := by simpa only [add_zero] using hj
    exact (add_left_cancel hz).symm
  constructor
  · simp [action, u, w, j, path, NormedSpace.exp_zero, hJ1]
  · intro t
    have hpath : HasDerivAt path (ξ * path t) t := hasDerivAt_exp_smul_const' ξ t
    have hu : HasDerivAt u (incl ξ * u t) t := by
      have h := inclL.hasFDerivAt.comp_hasDerivAt t hpath
      change HasDerivAt (fun s => incl (path s)) (incl (ξ * path t)) t at h
      rw [map_mul] at h
      exact h
    have hw : HasDerivAt w (w t * (-incl ξ)) t := by
      have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-ξ)))
          (NormedSpace.exp (t • (-ξ)) * (-ξ)) t := hasDerivAt_exp_smul_const (-ξ) t
      have h := inclL.hasFDerivAt.comp_hasDerivAt t hd
      change HasDerivAt (fun s : ℝ => incl (NormedSpace.exp (s • (-ξ))))
        (incl (NormedSpace.exp (t • (-ξ)) * (-ξ))) t at h
      simpa [w, path, neg_smul, smul_neg, map_mul] using h
    have hj : HasDerivAt j (jet ξ * u t + incl ξ * j t) t := by
      have h := jet.hasFDerivAt.comp_hasDerivAt t hpath
      change HasDerivAt (fun s => jet (path s)) (jet (ξ * path t)) t at h
      rw [hLeibniz] at h
      exact h
    have hInverse : u t * w t = 1 := by
      let _ : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℝ C
      dsimp [u, w, path]
      rw [neg_smul, ← map_mul,
        ← NormedSpace.exp_add_of_commute (Commute.refl (t • ξ)).neg_right,
        add_neg_cancel, NormedSpace.exp_zero, map_one]
    refine (((hu.mul_const a).sub hj).mul hw).congr_deriv ?_
    change (incl ξ * u t * a - (jet ξ * u t + incl ξ * j t)) * w t +
       (u t * a - j t) * (w t * (-incl ξ)) =
       incl ξ * ((u t * a - j t) * w t) -
        ((u t * a - j t) * w t) * incl ξ - jet ξ
    have hJ : jet ξ * u t * w t = jet ξ := by rw [mul_assoc, hInverse, mul_one]
    calc
      _ = (incl ξ * ((u t * a - j t) * w t) -
          ((u t * a - j t) * w t) * incl ξ - jet ξ) +
            (jet ξ - jet ξ * u t * w t) := by noncomm_ring
      _ = _ := by rw [hJ, sub_self, add_zero]


/-- Uniqueness of the bounded homogeneous flow, applied after adjoining the
constant scalar coordinate to the genuine affine gauge ODE. -/
private theorem boundedLinearODE_eq_exponential
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    (D : M →L[ℝ] M) (F : ℝ → M) (hF : ∀ t, HasDerivAt F (D (F t)) t) :
    ∀ t : ℝ, F t = NormedSpace.exp (t • D) (F 0) := by
  let backward := fun t : ℝ => NormedSpace.exp (t • (-D))
  let normalized := fun t : ℝ => backward t (F t)
  have hzero (t : ℝ) : HasDerivAt normalized 0 t := by
    have hB : HasDerivAt backward (backward t * (-D)) t :=
      hasDerivAt_exp_smul_const (-D) t
    have hD := (hB.hasFDerivAt.clm_apply (hF t).hasFDerivAt).hasDerivAt
    exact hD.congr_deriv (by simp)
  intro t
  have hConstant : normalized t = normalized 0 :=
    is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
      (fun s => (hzero s).deriv) t 0
  have hUndo : NormedSpace.exp (t • D) * backward t = 1 := by
    let _ : NormedAlgebra ℚ (M →L[ℝ] M) := NormedAlgebra.restrictScalars ℚ ℝ _
    dsimp only [backward]
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • D)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have h := congrArg (fun w => NormedSpace.exp (t • D) w) hConstant
  change
    (NormedSpace.exp (t • D) * backward t) (F t) =
      NormedSpace.exp (t • D) (backward 0 (F 0)) at h
  rw [hUndo] at h
  simpa [backward, NormedSpace.exp_zero] using h

/-- Exact affine action in one actual coefficient direction, using the
same coefficient of the exponential and its own native weak derivative. -/
private theorem exponentialWeakJet_eq_affineExponential [CompleteSpace B]
    (incl : C →ₐ[ℝ] B) (hIncl : Continuous incl)
    (jet : C →L[ℝ] B)
    (hLeibniz : ∀ x y : C, jet (x * y) = jet x * incl y + incl x * jet y)
    (ξ : C) (a : B) :
    let inclL : C →L[ℝ] B := ⟨incl.toLinearMap, hIncl⟩;
    let product := ContinuousLinearMap.mul ℝ B;
    let commutator := (product - product.flip).comp inclL;
    affineExponential commutator jet (a, ξ) =
      (incl (NormedSpace.exp ξ) * a - jet (NormedSpace.exp ξ)) * incl (NormedSpace.exp (-ξ)) := by
  let inclL : C →L[ℝ] B := ⟨incl.toLinearMap, hIncl⟩
  let product := ContinuousLinearMap.mul ℝ B
  let commutator := (product - product.flip).comp inclL
  let path := fun t : ℝ => NormedSpace.exp (t • ξ)
  let action := fun t : ℝ => (incl (path t) * a - jet (path t)) * incl (path (-t))
  let gen := affineGenerator commutator jet ξ
  have hODE : action 0 = a ∧ ∀ t : ℝ,
      HasDerivAt action (incl ξ * action t - action t * incl ξ - jet ξ) t :=
    exponentialWeakJet_affineODE incl hIncl jet hLeibniz ξ a
  have hAug (t : ℝ) : HasDerivAt (fun s => (action s, (1 : ℝ))) (gen (action t, 1)) t := by
    have h := (hODE.2 t).prodMk (hasDerivAt_const t (1 : ℝ))
    refine h.congr_deriv ?_
    rw [show gen = affineGenerator commutator jet ξ from rfl, affineGenerator_apply]
    change (incl ξ * action t - action t * incl ξ - jet ξ, 0) =
      (incl ξ * action t - action t * incl ξ - (1 : ℝ) • jet ξ, (0 : ℝ))
    rw [one_smul]
  have hpair := boundedLinearODE_eq_exponential gen (fun s => (action s, (1 : ℝ))) hAug (1 : ℝ)
  rw [one_smul, hODE.1] at hpair
  have hh := congrArg (fun pair : B × ℝ => pair.1) hpair
  simpa [affineExponential, gen, commutator, product, inclL, action, path, neg_one_smul] using hh.symm

omit [NormedAlgebra ℝ B] in
/-- Transfer from the actual A-connection first jet to the reference jet
in the weak gauge relation. The side and sign of every multiplication is
the original intertwining equation.
-/
private theorem affineGaugeValue_satisfies_exact_reference_intertwining
    (aRef a b g gInv dRef dA : B)
    (hJet : dA = dRef + aRef * g - g * aRef)
    (hInv : gInv * g = 1)
    (hAction : b = (g * a - dA) * gInv) :
    dRef + (aRef + b) * g = g * (aRef + a) := by
  rw [hAction, add_mul, mul_assoc, hInv, mul_one, hJet]
  noncomm_ring
end LiteralAffineFormula

open private actualGaugeMap actualIntertwining actualPositiveJets actualWeakJets actualWeakJetRealization
  originalNativeEndCovariantDerivative_adjointValue originalCutoffCartan_has_compact_positiveJets
  originalPhysicalCompactCoreSequence originalOperatorExponential_conj
  originalComplexExponential_restrictScalars originalNativeHomExponential_smooth
  originalEnd_sectionSmooth_of_itsActualRealHom originalSmoothEnd_product
  originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

section PhysicalWeakExponential

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν angle)

open private noDirections scalarWord list_split_sum directionMap pack_directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private OrderedSplit OrderedSplit.left OrderedSplit.right pack pack_zero splits leftDirections rightDirections parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- The ordinary smooth End section constructed from the original smooth
gauge is exactly the zero-tensor smoothness required by its original core. -/
private theorem originalSmoothGaugeEnd_isItsSmoothCoreTensor :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.endGeometry.fiberBundle;
    letI := S.endGeometry.vectorBundle;
    letI := S.endGeometry.smoothBundle;
    ∀ u : ASDConfiguration.SmoothGauge S.bundle,
      ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry
        (fun q => (show ASDWeightedGauge.EndFiber S.bundle q from (u.map q).toContinuousLinearMap)) →
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel
        (ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle u)) := by
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  intro u hu
  apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations
    S.bundle S.endGeometry _).mpr
  intro U hU Z hZ
  exact hu.contMDiffOn

/-- Once the literal physical positive norms are finite, the same smooth
exponential enters the actual original core with those exact coefficients. -/
private theorem originalFullAxisGauge_withFinitePositiveNorms_entersOriginalCore :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  ∀ u : ASDConfiguration.SmoothGauge E,
    ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas u →
    ASDWeightedGauge.SmoothEndSection E H (fun q => (show ASDWeightedGauge.EndFiber E q from (u.map q).toContinuousLinearMap)) →
    let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u);
    let J := fun j : Fin S.order =>
      CovariantSobolev.weightedJet F S.metricData.metric S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T (j.val+1);
    (∀ j : Fin S.order, eLpNorm (fun q => ‖J j q‖) 2 S.measure < (⊤ : ℝ≥0∞)) →
    ∃ c : ASDWeightedGauge.SmoothCore E H S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeEnd S.order, c.val = u := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hTan hEnd u hOrb hSection hBound
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  have hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T :=
    originalSmoothGaugeEnd_isItsSmoothCoreTensor S u hSection
  have hPositive (j : Fin S.order) : MemLp
      (CovariantSobolev.weightedJet ASDWeightedGauge.EndModel S.metricData.metric S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T (j.val+1)) 2 S.measure := by
    have hM := KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots S hTan hEnd T hT (j.val+1)
    exact (eLpNorm_norm _ hM.aestronglyMeasurable).symm.trans_lt (hBound j)
  let core : ASDWeightedGauge.SmoothCore E H S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeEnd S.order := ⟨u,hOrb,hT,hPositive⟩
  exact ⟨core,rfl⟩

/-- B114 reads the actual original gauge closure coordinates. Its single
recovered family supplies every weak derivative and exactly these positive jets. -/
private theorem originalGauge_closureHasItsWeakJets
    (hGeom : S.GeometryConditions) (u : S.Gauge) :
    ∃ T : actualWeakJets S, actualWeakJetRealization S (actualGaugeMap S u) u.val.2 T := by
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let g := S.metricData.metric
  let μ := S.measure
  let m := S.order
  obtain ⟨_, F, _, _, _, hF, hZero, hSucc, _⟩ :=
    GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ
      S.reference.val.val S.nativeEnd m hGeom.volume u
  let read := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis F
  let T : actualWeakJets S := Fin.cases (ASDWeightedGauge.gaugeTensor E (actualGaugeMap S u)) read
  refine ⟨T, rfl, ?_, ?_⟩
  · intro j
    obtain ⟨n,hn⟩ := j
    cases n with
    | zero => exact hZero hn
    | succ n => exact hSucc ⟨n, Nat.lt_of_succ_lt hn⟩ hn
  · intro j
    exact (hF j).2.1

/-- On the exact physical Borel space, a compact chart ball inside any
neighborhood has strictly positive finite volume, from its positive metric density. -/
private theorem originalMetricVolume_hasFinitePositiveNeighborhoods :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
    IsLocallyFiniteMeasure (S.measure : Measure P) ∧ Measure.IsOpenPosMeasure (S.measure : Measure P) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let g := S.metricData.metric
  let μ : Measure P := S.measure
  intro hGeom
  have localBall (a : P) (U : Set P) (hU : IsOpen U) (ha : a ∈ U) :
      ∃ Q : Set P, Q ∈ 𝓝 a ∧ Q ⊆ U ∧ 0 < μ Q ∧ μ Q < ⊤ := by
    let c := extChartAt (𝓡 4) a
    let V := c.target ∩ c.symm ⁻¹' U
    have hV : IsOpen V := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) hU
    have haS : a ∈ c.source := mem_extChartAt_source a
    have haV : c a ∈ V := ⟨mem_extChartAt_target a, by simpa only [mem_preimage, c.left_inv haS] using ha⟩
    obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV (c a) haV
    let B := Metric.closedBall (c a) (ε / 2)
    have hB : IsCompact B := isCompact_closedBall _ _
    have hBV : B ⊆ V := (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεV
    have hBT : B ⊆ c.target := hBV.trans inter_subset_left
    let Q := c.source ∩ c ⁻¹' B
    have hQ : Q ∈ 𝓝 a := Filter.inter_mem ((isOpen_extChartAt_source a).mem_nhds haS)
      ((continuousAt_extChartAt (I := 𝓡 4) a).eventually
        (Metric.closedBall_mem_nhds _ (by positivity)))
    have hQU : Q ⊆ U := fun q hq => by
      have hh := (hBV hq.2).2
      change c.symm (c q) ∈ U at hh
      rwa [c.left_inv hq.1] at hh
    have hMap := PhysicalChartL2Comparison.metricVolume_map_restrict_compact
      g a μ hGeom.volume B hB hBT
    have hVal : μ Q = PhysicalChartL2Comparison.chartWeighted G g a B Set.univ := by
      rw [← hMap, Measure.map_apply_of_aemeasurable _ MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ]
      exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
        (Measure.restrict_mono_set μ inter_subset_left)
    obtain ⟨lo,hi,hlo,_hhi,_,hLo,hHi⟩ := PhysicalChartL2Comparison.compact_measure_bounds g a B hB hBT
    have hLeb : PhysicalChartL2Comparison.chartLebesgue B Set.univ = (volume : Measure (Model 4)) B := by
      change ((volume : Measure (Model 4)).restrict B) Set.univ = _
      exact Measure.restrict_apply_univ B
    refine ⟨Q,hQ,hQU,?_,?_⟩
    · have hBpos : 0 < (volume : Measure (Model 4)) B :=
        (Metric.isOpen_ball.measure_pos volume ⟨c a, Metric.mem_ball_self (by positivity)⟩).trans_le
          (measure_mono Metric.ball_subset_closedBall)
      have hq := hLo Set.univ
      rw [Measure.smul_apply, smul_eq_mul, hLeb, ← hVal] at hq
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlo).ne' hBpos.ne').trans_le hq
    · have hq := hHi Set.univ
      rw [Measure.smul_apply, smul_eq_mul, hLeb, ← hVal] at hq
      exact hq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.measure_lt_top)
  constructor
  · refine ⟨fun a => ?_⟩
    obtain ⟨Q,hQ,_,_,hfin⟩ := localBall a Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨Q,hQ,hfin⟩
  · refine ⟨fun U hU hne => ?_⟩
    obtain ⟨a,ha⟩ := hne
    obtain ⟨Q,_,hQU,hpos,_⟩ := localBall a U hU ha
    exact (hpos.trans_le (measure_mono hQU)).ne'

/-- The exact physical norm of the continuous representative obeys an
almost-everywhere bound at every point, by positivity on original open sets. -/
private theorem originalMetricVolume_continuousBound_everywhere :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions → ∀ (f : P → ℝ) (C : ℝ), Continuous f →
    (∀ᵐ q ∂S.measure, f q ≤ C) → ∀ q : P, f q ≤ C := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hGeom f C hf hae q
  letI : Measure.IsOpenPosMeasure (S.measure : Measure P) :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  by_contra! h
  have hOpen : IsOpen {x : P | C < f x} := isOpen_lt continuous_const hf
  have hPos : 0 < S.measure {x : P | C < f x} := hOpen.measure_pos _ ⟨q,h⟩
  have hZero : S.measure {x : P | C < f x} = 0 := by
    simpa only [not_le] using (MeasureTheory.ae_iff.mp hae)
  exact hPos.ne' hZero

/-- The same original Cartan cutoff has bounded zero coefficient and every
positive coefficient in all three exponents used for the physical gauge product. -/
theorem originalCartan_supportedPositiveSlots_haveOriginalLp :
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

  let T := ASDAdjoint.CovariantTensor E 0;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ cR : T,
    CovariantSobolev.SmoothTensor ad cR → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
    (∀ q : P, ‖cR q 0‖ ≤ 1) →
    (∀ q : P, q.val ∉ originalCompletionCompactBody disk 3 → ∀ (j : ℕ)
      (v : Fin (CovariantSobolev.tensorRank 0 (j+1)) → Tan q),
      CovariantSobolev.jetAt ad g Dref.val cR (j+1) q v = 0) →
    let coeff := fun j => CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) cR j;
    (∀ j, MemLp (coeff j) ∞ S.measure) ∧
    ∀ j, MemLp (coeff (j+1)) 2 S.measure ∧ MemLp (coeff (j+1)) 4 S.measure := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  letI : BorelSpace P := ⟨rfl⟩
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Adj := ASDAdjoint.Fiber E
  let μ : Measure P := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom hAdj hTan cR hSmooth hOrb hZeroNorm hOuter
  let coeff := fun j => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) cR j
  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
  have hBClosed : IsClosed B :=
    (original_completion_compact_body_isCompact disk 3).isClosed.preimage continuous_subtype_val
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hFinite : μ B < ⊤ :=
    OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
      S hGeom 3
  have hMeas (j : ℕ) : AEStronglyMeasurable (coeff j) μ := by
    let Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have h : @Measurable P Value (borel P) (borel Value) (coeff j) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 cR hSmooth (fun _ => 1) measurable_const j
    exact h.aestronglyMeasurable
  have hBound (j : ℕ) : ∃ C > (0 : ℝ), ∀ q ∈ B, ‖coeff j q‖ ≤ C := by
    obtain ⟨C,hC,h⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 0 cR hSmooth hOrb 3 j
    exact ⟨C,hC,fun q hq => (h q hq).1⟩
  have hZero (q : P) : ‖coeff 0 q‖ = ‖cR q 0‖ := by
    let Read := CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    have hRead : coeff 0 q = Read (cR q) := by
      apply WithLp.ofLp_injective 2
      funext i
      change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
        (CovariantSobolev.jetAt ad g Dref.val cR 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
        CovariantSobolev.metricFiberCoefficient ad b q (cR q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
      rw [one_mul]
      apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
      change cR q _ = cR q _
      exact congrArg (cR q) (Subsingleton.elim _ _)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hRead]
    let e := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e (cR q)).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖cR q v‖ ^ 2) (Subsingleton.elim _ _)
  have hOff (j : ℕ) (q : P) (hq : q ∉ B) : coeff (j+1) q = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    have hz : CovariantSobolev.jetAt ad g Dref.val cR (j+1) q
        (fun l => CovariantSobolev.metricFrame g q (i.1 l)) = 0 :=
      hOuter q hq j (fun l => CovariantSobolev.metricFrame g q (i.1 l))
    simp [coeff,CovariantSobolev.weightedJet,hz]
  have hAll (j : ℕ) : ∃ C > (0 : ℝ), ∀ q : P, ‖coeff j q‖ ≤ C := by
    obtain ⟨A,hA,hAB⟩ := hBound j
    refine ⟨max A 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
    intro q
    by_cases hq : q ∈ B
    · exact (hAB q hq).trans (le_max_left _ _)
    · cases j with
      | zero => rw [hZero]; exact (hZeroNorm q).trans (le_max_right _ _)
      | succ j => rw [hOff j q hq, norm_zero]; exact zero_le_one.trans (le_max_right _ _)
  constructor
  · intro j
    obtain ⟨C,_,hC⟩ := hAll j
    exact memLp_top_of_bound (hMeas j) C (ae_of_all _ hC)
  · intro j
    obtain ⟨C,_,hC⟩ := hAll (j+1)
    letI : IsFiniteMeasure (μ.restrict B) := ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
    have hInd : B.indicator (coeff (j+1)) = coeff (j+1) := by
      funext q
      by_cases hq : q ∈ B
      · exact indicator_of_mem hq _
      · exact (indicator_of_notMem hq _).trans (hOff j q hq).symm
    have hP (p : ℝ≥0∞) : MemLp (coeff (j+1)) p μ := by
      have hRes : MemLp (coeff (j+1)) p (μ.restrict B) :=
        MemLp.of_bound (hMeas (j+1)).restrict C (ae_of_all _ hC)
      exact hInd ▸ (memLp_indicator_iff_restrict hB).mpr hRes
    exact ⟨hP 2,hP 4⟩

open private trace_conjugation from KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

/-- The exact physical End CFC norm is bounded by the operator slots in
any common original unitary fibre frame. -/
private theorem originalEndArray_boundedByCommonUnitaryOperatorSlots :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  let F := ASDWeightedGauge.EndModel;
  let g := S.metricData.metric;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let op := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap;
  ∀ (p : ℕ) (q : P) (U : V q ≃ₗᵢ[ℂ] SU2Model)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
      (ASDWeightedGauge.EndFiber E q)),
    ‖CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E) F g q b T‖ ≤
    ‖op‖ * ∑ d : Fin p → Fin 4,
      ‖U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (V q)
        (T (fun i => CovariantSobolev.metricFrame g q (d i))))‖ := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  let F := ASDWeightedGauge.EndModel
  let g := S.metricData.metric
  let b := ASDWeightedGauge.endCoefficientBasis
  let op := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap
  intro p q U T
  let slot (d : Fin p → Fin 4) := T (fun i => CovariantSobolev.metricFrame g q (d i))
  let conjugate (z : ASDWeightedGauge.EndFiber E q) := U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (V q) z)
  change ‖CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E) F g q b T‖ ≤
    ‖op‖ * ∑ d : Fin p → Fin 4, ‖conjugate (slot d)‖
  have hSq : ‖CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E) F g q b T‖^2 =
      ∑ d : Fin p → Fin 4, ‖slot d‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro d _
    let I := CFCMetricReadout.originalFiberIsometry (V := ASDWeightedGauge.EndFiber E) F q b
    have h := congrArg (fun x : ℝ => x^2) (I.norm_map (slot d))
    rw [EuclideanSpace.real_norm_sq_eq] at h
    exact h
  have hNorm (z : ASDWeightedGauge.EndFiber E q) : ‖z‖ = ‖op (conjugate z)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace]
    change ((1 / 2 : ℂ) * LinearMap.trace ℂ (V q)
      (((ASDAdjoint.FrobeniusEnd.toEnd _ z).adjoint.comp (ASDAdjoint.FrobeniusEnd.toEnd _ z)).toLinearMap)).re =
      ((1 / 2 : ℂ) * LinearMap.trace ℂ SU2Model
        (((conjugate z).adjoint.comp (conjugate z)).toLinearMap)).re
    rw [trace_conjugation E U]
  have hNonneg : 0 ≤ ∑ d : Fin p → Fin 4, ‖slot d‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hS := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun d : Fin p → Fin 4 => ‖slot d‖) (fun _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ d : Fin p → Fin 4, ‖slot d‖ :=
      (sq_le_sq₀ (norm_nonneg _) hNonneg).mp (hSq.trans_le hS)
    _ ≤ ∑ d : Fin p → Fin 4, ‖op‖ * ‖conjugate (slot d)‖ :=
      Finset.sum_le_sum fun d _ => (hNorm (slot d)).trans_le (op.le_opNorm _)
    _ = _ := (Finset.mul_sum _ _ _).symm


set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The original weight multiplies the normalized scalar jets on the same physical metric-frame slots. -/
private theorem originalWeight_on_same_orderedScalarJet :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →

  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let T := ASDAdjoint.CovariantTensor E 0;
  let Jet := fun (v : T) j (q : P) => CovariantSobolev.jetAt ad g D.val v j q;
  let basis := ASDDomains.coefficientBasis;
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q basis;
  let Frame := fun (q : P) (n : ℕ) (d : Fin n → Fin 4) => directionMap (CovariantSobolev.metricFrame g q) d;
  ∃ hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight,
    (∀ j : ℕ, ∃ C > (0 : ℝ),
      ∀ i : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4,
        let plus := fun q : P => (S.weight q)⁻¹ *
          originalRealScalarJet g S.weight hw j q (fun l => CovariantSobolev.metricFrame g q (i l));
        Measurable plus ∧ ∀ q : P, ‖plus q‖ ≤ C) ∧
    (∀ (v : T), CovariantSobolev.SmoothTensor ad v →
      ∀ (j : ℕ) (q : P) (dirs : Fin j → Tan q),
        Jet (fun x => S.weight x • v x) j q (scalarWord dirs) =
          ((splits j).map fun s =>
            originalRealScalarJet g S.weight hw (OrderedSplit.left s) q
              (scalarWord (leftDirections s dirs)) •
            Jet v (OrderedSplit.right s) q (scalarWord (rightDirections s dirs))).sum) ∧
    ∀ (v : T), CovariantSobolev.SmoothTensor ad v →
      ∀ (j : ℕ) (q : P) (d : Fin j → Fin 4),
        CF q (Jet (fun x => S.weight x • v x) j q (Frame q _ (scalarWord d))) =
          S.weight q • ((splits j).map fun o =>
            ((S.weight q)⁻¹ * originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
              (Frame q _ (scalarWord (leftDirections o d)))) •
            CF q (Jet v (OrderedSplit.right o) q (Frame q _ (scalarWord (rightDirections o d))))).sum := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  letI : MeasurableSpace P := borel P
  intro hGeom hWeight hTan red hRegular region hOpen hEnd
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  let Tan := TangentSpace (𝓡 4) (M := P)
  obtain ⟨hw, _, hCoeff⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hTan red hRegular region hOpen hEnd
  have hProduct (v : ASDAdjoint.CovariantTensor E 0) (hv : CovariantSobolev.SmoothTensor ad v)
      (j : ℕ) (q : P) (dirs : Fin j → Tan q) :
      CovariantSobolev.jetAt ad g D.val (fun x => S.weight x • v x) j q (scalarWord dirs) =
        ((splits j).map fun s =>
          originalRealScalarJet g S.weight hw (OrderedSplit.left s) q
            (scalarWord (leftDirections s dirs)) •
          CovariantSobolev.jetAt ad g D.val v (OrderedSplit.right s) q
            (scalarWord (rightDirections s dirs))).sum := by
    let Jet (v : ASDAdjoint.CovariantTensor E 0) (j : ℕ) (q : P) :=
      CovariantSobolev.jetAt ad g D.val v j q
    let Ta := originalRealScalarTensor S.weight
    let hTa := original_real_scalar_tensor_smooth S.weight hw
    let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let realEval (q : P) (m : ℕ) := CovariantSobolev.jetAt ℝ g Dr Ta m q
    have realJetEq (m : ℕ) (d : Fin (CovariantSobolev.tensorRank 0 m) → Tan q) :
        realEval q m d = originalRealScalarJet g S.weight hw m q d :=
      (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr Ta hTa
        original_real_trivial_covariant_derivative_smooth_on m q) d).symm
    have hJetZero (T : ASDAdjoint.CovariantTensor E 0) (q : P) (v : Fin 0 → Tan q) :
        Jet T 0 q v = T q v := by
      change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
      exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
    obtain ⟨C, _, _, hC⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 0 Ta v hTa hv
    have append_empty (q : P) (v : Fin 0 → Tan q) :
        Fin.append (noDirections : Fin 0 → Tan q) v = v := by
      funext i
      fin_cases i <;> rfl
    have hCval : C = fun q => S.weight q • v q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro bs
      have hh := hC q 0 noDirections noDirections bs
      change Jet C 0 q (pack 0 0 noDirections (Fin.append noDirections bs)) =
        (realEval q 0 (pack 0 0 noDirections noDirections)) • Jet v 0 q (pack 0 0 noDirections bs) + 0 at hh
      simp only [add_zero, append_empty, pack_zero, hJetZero] at hh
      change C q bs = (Ta q noDirections) • v q bs at hh
      exact hh
    have hh := hC q j dirs noDirections noDirections
    change Jet C j q (pack 0 j dirs (Fin.append noDirections noDirections)) =
      ((parts (List.ofFn dirs)).map (fun ab =>
        (realEval q ab.1.length (pack 0 ab.1.length ab.1.get noDirections)) •
          Jet v ab.2.length q (pack 0 ab.2.length ab.2.get noDirections))).sum at hh
    rw [hCval] at hh
    simp only [append_empty] at hh
    refine hh.trans ((list_split_sum dirs (fun n m da du =>
      realEval q n (scalarWord da) • Jet v m q (scalarWord du))).trans ?_)
    simp only [realJetEq, Jet]
  refine ⟨hw, ?_, hProduct, ?_⟩
  · intro j
    obtain ⟨C,hC,h⟩ := hCoeff j
    exact ⟨C,hC,fun i => ⟨(h i).1, fun q => ((h i).2.2.1 q).1⟩⟩
  · intro v hv j q d
    let f := CovariantSobolev.metricFrame g q
    let CF := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
      ad q ASDDomains.coefficientBasis
    have hFrame {n : ℕ} (e : Fin n → Fin 4) :
        directionMap f (scalarWord e) = scalarWord (directionMap f e) := by
      rw [scalarWord, pack_directionMap]
      exact congrArg (pack 0 n (directionMap f e)) (Subsingleton.elim _ _)
    change CF (CovariantSobolev.jetAt ad g D.val (fun x => S.weight x • v x) j q
      (directionMap f (scalarWord d))) = _
    rw [hFrame, hProduct v hv, map_list_sum]
    simp only [List.map_map, List.smul_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, map_smul, ← mul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ (hWeight.1.2.1 q).1.ne', one_mul]
    have hl := hFrame (leftDirections s d)
    have hr := hFrame (rightDirections s d)
    rw [hl,hr]
    rfl


open private OrderedSplit.order from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- The same bounded original normalized CFC reads give the physical
jet of multiplication by the original weight, in each required exponent. -/
private theorem originalPhysicalScalarSlot_fromNormalizedLp :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →

  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let Aref := S.reference.val.val;
  let ad := ASDAdjoint.AdjointModel;
  let F := ASDAdjoint.Fiber E;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  let μ := S.measure;
  let Target := EuclideanSpace ℝ (Fin r);
  ∀ (k j : ℕ) (hj : j ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref D 0 k;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref D 0 k;
    (∀ (l : ℕ) (hl : l ≤ j), ∃ L : V →L[ℝ] Lp
        (CovariantSobolev.JetValue (n := 4) (r := r) 0 l) p μ,
      ∀ x : V, (fun q => L x q) =ᵐ[μ] fun q => x.val.ofLp ⟨l,by omega⟩ q) →
    ∀ d : Fin j → Fin 4, ∃ L : V →L[ℝ] Lp Target p μ,
      ∀ (v : Core) (x : V), x.val = ASDDomains.jetMap E J S.atlas g μ Aref D 0 k v →
        (fun q => L x q) =ᵐ[μ] fun q =>
          CFCMetricReadout.originalFiberIsometry (V := F) ad q b
            (CovariantSobolev.jetAt ad g D.val (fun s => S.weight s • v.val.val s) j q
              (directionMap (CovariantSobolev.metricFrame g q) (scalarWord d))) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  letI : MeasurableSpace P := borel P
  intro hGeom hWeight hTan red hRegular region hOpen hEnd
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let Aref := S.reference.val.val
  let ad := ASDAdjoint.AdjointModel
  let F := ASDAdjoint.Fiber E
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let μ := S.measure
  let Target := EuclideanSpace ℝ (Fin r)
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := F) ad q b
  intro k j hj p _
  let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref D 0 k
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref D 0 k
  intro hReads d
  obtain ⟨hw,hCoeff,_,hProduct⟩ := originalWeight_on_same_orderedScalarJet S
    hGeom hWeight hTan red hRegular region hOpen hEnd
  have hOne (o : OrderedSplit j) : ∃ M : V →L[ℝ] Lp Target p μ,
      ∀ (v : Core) (x : V), x.val = ASDDomains.jetMap E J S.atlas g μ Aref D 0 k v →
        (fun q => M x q) =ᵐ[μ] fun q =>
          originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
            (directionMap (CovariantSobolev.metricFrame g q) (scalarWord (leftDirections o d))) •
          CF q (CovariantSobolev.jetAt ad g D.val v.val.val (OrderedSplit.right o) q
            (directionMap (CovariantSobolev.metricFrame g q) (scalarWord (rightDirections o d)))) := by
    let aa := OrderedSplit.left o
    let bb := OrderedSplit.right o
    have hCard : aa + bb = j := by
      simpa [aa,bb] using Fintype.card_congr (OrderedSplit.order o)
    obtain ⟨read,hRead⟩ := hReads bb (by omega)
    let pos := scalarWord (rightDirections o d)
    let slot := originalCFCCoefficientSlot r (CovariantSobolev.tensorRank 0 bb) pos
    let bFun (q : P) := (S.weight q)⁻¹ * originalRealScalarJet g S.weight hw aa q
      (fun l => CovariantSobolev.metricFrame g q (scalarWord (leftDirections o d) l))
    let mFun (q : P) := S.weight q * bFun q
    have hMF (q : P) : mFun q = originalRealScalarJet g S.weight hw aa q
      (directionMap (CovariantSobolev.metricFrame g q) (scalarWord (leftDirections o d))) := by
      change S.weight q * ((S.weight q)⁻¹ * _) = _
      rw [← mul_assoc,mul_inv_cancel₀ (hWeight.1.2.1 q).1.ne',one_mul]
      rfl
    obtain ⟨C,hC,hB⟩ := hCoeff aa
    obtain ⟨hm,hBnd⟩ := hB (scalarWord (leftDirections o d))
    letI : BorelSpace P := ⟨rfl⟩
    have hmMeas : Measurable mFun := hw.continuous.measurable.mul hm
    have hBnd' (q : P) : ‖mFun q‖ ≤ C := by
      rw [show mFun q = S.weight q * bFun q from rfl,norm_mul,Real.norm_of_nonneg (hWeight.1.2.1 q).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWeight.1.2.1 q).2 |>.trans (hBnd q)
    have hMem : MemLp mFun ∞ μ := memLp_top_of_bound hmMeas.aestronglyMeasurable C (ae_of_all μ hBnd')
    let m : Lp ℝ ∞ μ := hMem.toLp mFun
    let B := ContinuousLinearMap.lsmul ℝ ℝ (E := Target)
    let c := (slot.compLpL p μ).comp read
    refine ⟨((B.holderL μ ∞ p p) m).comp c,?_⟩
    intro v x hX
    let idx : Fin (k+1) := ⟨bb,by omega⟩
    have hV := (v.val.property.2 idx).coeFn_toLp
    have hRead' : (fun q => read x q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) v.val.val bb := by
      have h := hRead x
      rw [hX] at h
      exact h.trans hV
    have hSlot (q : P) : slot (CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) v.val.val bb q) =
        CF q (CovariantSobolev.jetAt ad g D.val v.val.val bb q
          (directionMap (CovariantSobolev.metricFrame g q) pos)) := by
      apply PiLp.ext
      intro i
      simp only [slot,originalCFCCoefficientSlot,CovariantSobolev.weightedJet,one_mul]
      rfl
    have hC' := slot.coeFn_compLpL (read x)
    have hM : (fun q => m q) =ᵐ[μ] mFun := hMem.coeFn_toLp
    filter_upwards [B.coeFn_holder (r := p) m (c x),hC',hM,hRead'] with q h1 h2 h3 h4
    change (B.holder p m (c x)) q = _
    rw [h1,show m q = mFun q from h3,hMF]
    change (originalRealScalarJet g S.weight hw aa q _ : ℝ) • (c x) q = _
    rw [show (c x) q = slot (read x q) from h2,h4,hSlot]
  choose M hM using hOne
  refine ⟨((splits j).map M).sum,?_⟩
  intro v x hX
  let term := fun (o : OrderedSplit j) q =>
    originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
      (directionMap (CovariantSobolev.metricFrame g q) (scalarWord (leftDirections o d))) •
      CF q (CovariantSobolev.jetAt ad g D.val v.val.val (OrderedSplit.right o) q
        (directionMap (CovariantSobolev.metricFrame g q) (scalarWord (rightDirections o d))))
  have listRead (ss : List (OrderedSplit j)) :
      (fun q => ((ss.map M).sum x) q) =ᵐ[μ] fun q => (ss.map (fun o => term o q)).sum := by
    induction ss with
    | nil =>
      simp only [List.map_nil,List.sum_nil,zero_apply]
      change (fun q => (0 : Lp Target p μ) q) =ᵐ[μ] (0 : P → Target)
      exact Lp.coeFn_zero Target p μ
    | cons o ss ih =>
      simp only [List.map_cons,List.sum_cons,add_apply]
      filter_upwards [Lp.coeFn_add (M o x) ((ss.map M).sum x),hM o v x hX,ih] with q h1 h2 h3
      exact h1.trans (congrArg₂ (· + ·) h2 h3)
  filter_upwards [listRead (splits j)] with q hq
  refine hq.trans ?_
  have hp := hProduct v.val.val v.val.property.1 j q d
  rw [hp]
  rw [List.smul_sum]
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro o _
  dsimp only [term,Function.comp_apply]
  rw [← mul_smul, ← mul_assoc,mul_inv_cancel₀ (hWeight.1.2.1 q).1.ne',one_mul]

/-- Both higher-exponent reads retain the very same original normalized
positive-jet L² slot. The source carrier is its actual closed submodule. -/
private theorem originalNormalizedScalar_hasItsHigherProductReads :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  S.GeometryConditions → ∀ (q₀ : P) (k j : ℕ) (hj : j+1 ≤ k),
    let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 k;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j;
    let i : Fin (k+1) := ⟨j,by omega⟩;
    letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩;
    (∃ read : V →L[ℝ] Lp Z 4 μ, ∀ x : V,
      (fun q : P => read x q) =ᵐ[μ] (fun q => x.val.ofLp i q)) ∧
    (j+4 ≤ k → ∃ read : V →L[ℝ] Lp Z ∞ μ, ∀ x : V,
      (fun q : P => read x q) =ᵐ[μ] (fun q => x.val.ofLp i q)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro hGeom q₀ k j hj
  let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 k
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
  let idx : Fin (k+1) := ⟨j,by omega⟩
  have hV : (V : Set (ASDDomains.JetSpace μ 0 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k := by
    change ((AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 k) :
      Set (ASDDomains.JetSpace μ 0 k)) = _
    rfl
  constructor
  · obtain ⟨C,hC,hCB⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom 0 j
    let R : V →L[ℝ] Lp Z 2 μ := (PiLp.proj (𝕜 := ℝ) 2 _ idx).comp V.subtypeL
    have hR (x : V) : eLpNorm (R x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ := by
      let a : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
        ⟨x.val, by
          change x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k
          rw [← hV]
          exact x.property⟩
      exact hCB k hj a
    obtain ⟨W,hW,_⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ R C hC hR
    exact ⟨W,hW⟩
  · intro hj4
    obtain ⟨C,_,hC⟩ :=
      OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
        S hGeom q₀ 0 j
    obtain ⟨W,_,hW⟩ := hC k hj4 V hV
    exact ⟨W,hW⟩

/-- A slot of the original measured CFC array is the very same adjoint
operator in the preferred unitary frame. This is a fixed bounded operator
on the coefficient model and preserves strong L²/L⁴/L∞ convergence. -/
private theorem originalNormalizedScalar_operatorSlot :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let F := ASDAdjoint.AdjointModel;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  ∀ (j : ℕ) (d : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4),
    ∃ read : CovariantSobolev.JetValue (n := 4) (r := r) 0 j →L[ℝ] (SU2Model →L[ℂ] SU2Model),
      ∀ (v : ASDAdjoint.CovariantTensor E 0) (q : P),
        let a := CovariantSobolev.jetAt F g D.val v j q (fun l => CovariantSobolev.metricFrame g q (d l));
        let U := J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q);
        read (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) v j q) =
          ASDAdjoint.conjugateInFrame E q U a := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let F := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  intro j d
  let slot := originalCFCCoefficientSlot r (CovariantSobolev.tensorRank 0 j) d
  let recover := (originalModelCFCCoefficientEquiv r b).symm
  let inc := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  refine ⟨inc.comp (recover.toContinuousLinearMap.comp slot),?_⟩
  intro v q
  let a := CovariantSobolev.jetAt F g D.val v j q (fun l => CovariantSobolev.metricFrame g q (d l))
  let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) F q b
  let native := CovariantSobolev.fiberCoordinates F (V := ASDAdjoint.Fiber E) q
  have ha : slot (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) v j q) = C a := by
    apply PiLp.ext
    intro i
    simp only [slot, originalCFCCoefficientSlot, CovariantSobolev.weightedJet, one_mul]
    rfl
  have hc := original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q a
  change inc (recover (slot _)) = _
  rw [ha, hc]
  change inc (recover ((originalModelCFCCoefficientEquiv r b) (native a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact J.frame_conjugation q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q) a

/-- Construct the literal original closed graph from a sequence in the actual
full-axis SU(2) core. Both compact-open maps are carried by its first coordinate
and every original positive jet by its second coordinate. -/
private theorem originalCoreAdmitsExponentialOfConvergentCore
    (u : ASDWeightedGauge.ContinuousGauge S.bundle)
    (positive : actualPositiveJets S)
    (uCore : ℕ → ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order)
    (hforwardInverse : Tendsto
      (fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (uCore n).val) atTop (𝓝 u))
    (hPositive : Tendsto
      (fun n => ASDWeightedGauge.positiveJetMap S.bundle S.endGeometry S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order (uCore n))
      atTop (𝓝 positive)) :
    ∃ g : S.Gauge, g.val = (u, positive) := by
  refine ⟨⟨(u, positive), ?_⟩, rfl⟩
  have hlim : Tendsto
      (fun n => ASDWeightedGauge.coreGraphMap S.bundle S.endGeometry S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order (uCore n))
      atTop (𝓝 (u, positive)) := hforwardInverse.prodMk_nhds hPositive
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => mem_range_self (uCore n))


/-- A compatible normed coefficient algebra yields the original gauge graph
using both actual compact-open directions and all higher positive jets of
the same exponential. The bounded projection is the original jet read,
and the convergence is in its prescribed PiLp carrier. -/
private theorem originalCoreAdmitsExponentialByCoefficientConvergence
    {B : Type v} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (ξ : B) (ξCore : ℕ → B) (hξ : Tendsto ξCore atTop (𝓝 ξ))
    (readMap : B → C(ASDWeightedGauge.OriginalTotal S.bundle,
        ASDWeightedGauge.OriginalTotal S.bundle))
    (hRead : Continuous readMap)
    (readJet : B →L[ℝ] actualPositiveJets S)
    (u : ASDWeightedGauge.ContinuousGauge S.bundle)
    (uCore : ℕ → ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order)
    (hFwd : ASDWeightedGauge.ContinuousGauge.forward S.bundle u = readMap (NormedSpace.exp ξ))
    (hInv : ASDWeightedGauge.ContinuousGauge.backward S.bundle u = readMap (NormedSpace.exp (-ξ)))
    (hFwdCore : ∀ n, ASDWeightedGauge.ContinuousGauge.forward S.bundle
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (uCore n).val) =
        readMap (NormedSpace.exp (ξCore n)))
    (hInvCore : ∀ n, ASDWeightedGauge.ContinuousGauge.backward S.bundle
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (uCore n).val) =
        readMap (NormedSpace.exp (-ξCore n)))
    (hPosCore : ∀ n, ASDWeightedGauge.positiveJetMap S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order (uCore n) =
        readJet (NormedSpace.exp (ξCore n))) :
    ∃ g : S.Gauge, g.val = (u, readJet (NormedSpace.exp ξ)) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hExp : Tendsto (fun n => NormedSpace.exp (ξCore n)) atTop (𝓝 (NormedSpace.exp ξ)) :=
    hξ.exp
  have hExpInv : Tendsto (fun n => NormedSpace.exp (-ξCore n)) atTop
      (𝓝 (NormedSpace.exp (-ξ))) := hξ.neg.exp
  have hPositive : Tendsto
      (fun n => ASDWeightedGauge.positiveJetMap S.bundle S.endGeometry S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order (uCore n))
      atTop (𝓝 (readJet (NormedSpace.exp ξ))) := by
    simp_rw [hPosCore]
    exact (readJet.continuous.tendsto _).comp hExp
  apply originalCoreAdmitsExponentialOfConvergentCore S u _ uCore _ hPositive
  let F := fun v : ASDWeightedGauge.ContinuousGauge S.bundle =>
    (ASDWeightedGauge.ContinuousGauge.forward S.bundle v,
      ASDWeightedGauge.ContinuousGauge.backward S.bundle v)
  have hInd : Topology.IsInducing F := ⟨rfl⟩
  apply hInd.tendsto_nhds_iff.mpr
  change Tendsto
    (fun n => (ASDWeightedGauge.ContinuousGauge.forward S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (uCore n).val),
      ASDWeightedGauge.ContinuousGauge.backward S.bundle
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (uCore n).val)))
    atTop (𝓝 (ASDWeightedGauge.ContinuousGauge.forward S.bundle u,
      ASDWeightedGauge.ContinuousGauge.backward S.bundle u))
  simp only [hFwdCore, hInvCore, hFwd, hInv]
  exact ((hRead.tendsto _).comp hExp).prodMk_nhds ((hRead.tendsto _).comp hExpInv)
/-- The gauge entry and the exact physical first-order identity use the same
positive-family and compact-open representative, so the original relation
follows with the specified original connection and norm. -/
private theorem originalIntertwinesOfPhysicalFirstJet :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (g : S.Gauge) (a b : S.Configuration)
      (aa bb : ASDAdjoint.CovariantTensor S.bundle 1) (T : actualWeakJets S),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) a aa →
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) b bb →
      actualWeakJetRealization S (actualGaugeMap S g) g.val.2 T →
      ∀ (hm : 0 < S.order),
        (∀ᵐ q ∂S.measure, ∀ (v : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) s +
            ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) ((actualGaugeMap S g).map q s) =
          (actualGaugeMap S g).map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) s)) →
          actualIntertwining S g a b := by
  dsimp only
  intro g a b aa bb T haa hbb hWeak hm hFirst
  refine ⟨aa, bb, T, haa, hbb, hWeak, hm, ?_⟩
  intro _
  exact hFirst
end PhysicalWeakExponential

run_cmd Lean.logInfo "AGY30:PHYSICAL_SMALL_GAUGE_POSITIVE_JET_ADMISSION_END_NOT_PASS"


section OrderedPositiveJets

open scoped BigOperators

section OrderedCoefficientProduct

open scoped ENNReal NNReal

variable {P R : Type*} [MeasurableSpace P] {μ : Measure P}
variable [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]

/-- This estimate preserves multiplication order in the original operator model. -/
private theorem orderedCoefficientProduct_mul
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : P → R} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => f x * g x) r μ ∧
      eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  constructor
  · exact (ContinuousLinearMap.mul ℂ R).memLp_of_bilin r hf hg
  · have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := p) (q := q) (r := r)
      (fun a b : R => a * b) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [enorm_eq_nnnorm, one_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
          (nnnorm_mul_le (f x) (g x)))
    simpa only [one_mul] using hh

private theorem orderedCoefficientProduct_sup
    (factors : List (P → R)) (h : ∀ f ∈ factors, MemLp f ∞ μ) :
    let prod := fun x => (factors.map fun f => f x).prod;
    MemLp prod ∞ μ ∧ eLpNorm prod ∞ μ ≤ (factors.map fun f => eLpNorm f ∞ μ).prod := by
  induction factors with
  | nil =>
    refine ⟨memLp_top_const (1 : R), ?_⟩
    change eLpNorm (fun _ : P => (1 : R)) ∞ μ ≤ 1
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact Eventually.of_forall fun _ => by simp [enorm_eq_nnnorm]
  | cons f factors ih =>
    obtain ⟨hfs, hb⟩ := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    obtain ⟨hm, hmNorm⟩ := orderedCoefficientProduct_mul (r := ∞)
      (h f (by simp : f ∈ f :: factors)) hfs
    refine ⟨hm, hmNorm.trans ?_⟩
    exact mul_le_mul_of_nonneg_left hb zero_le

private theorem orderedPositiveCoefficientProduct_oneHigh
    {left positive right : P → R}
    (hleft : MemLp left ∞ μ) (hpositive : MemLp positive 2 μ) (hright : MemLp right ∞ μ) :
    let product := fun q => left q * positive q * right q;
    MemLp product 2 μ ∧ eLpNorm product 2 μ ≤
      eLpNorm left ∞ μ * eLpNorm positive 2 μ * eLpNorm right ∞ μ := by
  obtain ⟨h1,b1⟩ := orderedCoefficientProduct_mul (r := 2) hleft hpositive
  obtain ⟨h2,b2⟩ := orderedCoefficientProduct_mul (r := 2) h1 hright
  exact ⟨h2,b2.trans (mul_le_mul_of_nonneg_right b1 zero_le)⟩

/-- In a two-high-slot term the intervening bounded factors remain in their
original order, so no commutativity of the SU(2) coefficients is required. -/
private theorem orderedPositiveCoefficientProduct_twoHigh
    {left first middle second right : P → R}
    (hleft : MemLp left ∞ μ) (hfirst : MemLp first 4 μ) (hmiddle : MemLp middle ∞ μ)
    (hsecond : MemLp second 4 μ) (hright : MemLp right ∞ μ) :
    let product := fun q => left q * first q * middle q * second q * right q;
    MemLp product 2 μ ∧ eLpNorm product 2 μ ≤
      eLpNorm left ∞ μ * eLpNorm first 4 μ * eLpNorm middle ∞ μ *
        eLpNorm second 4 μ * eLpNorm right ∞ μ := by
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩
  obtain ⟨h1, b1⟩ := orderedCoefficientProduct_mul (r := 4) hleft hfirst
  obtain ⟨h2, b2⟩ := orderedCoefficientProduct_mul (r := 4) h1 hmiddle
  obtain ⟨h3, b3⟩ := orderedCoefficientProduct_mul (r := 2) h2 hsecond
  obtain ⟨h4, b4⟩ := orderedCoefficientProduct_mul (r := 2) h3 hright
  have b12 := b2.trans (mul_le_mul_of_nonneg_right b1 zero_le)
  have b123 := b3.trans (mul_le_mul_of_nonneg_right b12 zero_le)
  exact ⟨h4, b4.trans (mul_le_mul_of_nonneg_right b123 zero_le)⟩

end OrderedCoefficientProduct

/-- A positive derivative of a power has a positive slot and at most two
slots outside the range of the same order-four supremum estimate. These
are the exact (L^2 L^\infty) and (L^4 L^4) alternatives for the original
four-dimensional jets. -/
private theorem orderedPositiveJetFactorBounds
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 4 ≤ m) (j : ι → ℕ)
    (hpositive : 0 < ∑ i, j i) (horder : ∑ i, j i ≤ m) :
    (∃ i, 0 < j i) ∧ (Finset.univ.filter fun i => m - 2 ≤ j i).card ≤ 2 := by
  classical
  constructor
  · by_contra! h
    have he : ∑ i, j i = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
    omega
  · let high := Finset.univ.filter fun i => m - 2 ≤ j i
    have hLo : high.card * (m - 2) ≤ ∑ i ∈ high, j i := by
      calc
        high.card * (m - 2) = ∑ _i ∈ high, (m - 2) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have hHi : (∑ i ∈ high, j i) ≤ ∑ i, j i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Nat.zero_le (j i))
    by_contra! h
    have h3 : 3 ≤ high.card := by change 2 < high.card at h; omega
    have hContr := (Nat.mul_le_mul_right (m - 2) h3).trans (hLo.trans (hHi.trans horder))
    omega

/-- The finite number of ordered factors, including the extra factor for a
first difference, is absorbed by the same factorial exponential series. -/
private theorem orderedJetFactorMajorantSummable (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    Summable (fun n : ℕ => (n : ℝ) ^ m * M ^ n / (n ! : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ m * M))
  intro n
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have hNat : n < 2 ^ n := Nat.lt_pow_self (by decide)
    exact_mod_cast hNat.le
  have hp : (n : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ n := by
    calc
      (n : ℝ) ^ m ≤ ((2 : ℝ) ^ n) ^ m := pow_le_pow_left₀ (by positivity) hn _
      _ = ((2 : ℝ) ^ m) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (pow_nonneg hM n))
    (by positivity)

end OrderedPositiveJets

section MeasuredOrderedExponential

open scoped BigOperators ENNReal

variable {P Z : Type*} [MeasurableSpace P] {μ : Measure P}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- A strong limit of partial sums has the prescribed representative whenever
that same series has the pointwise sum almost everywhere. -/
private theorem originalLpSeries_hasItsLiteralAlmostEverywhereSum
    (terms : ℕ → Lp Z 2 μ) (sum : Lp Z 2 μ)
    (hLp : HasSum terms sum) (physicalTerms : ℕ → P → Z) (physicalSum : P → Z)
    (hTerms : ∀ n, (fun q => terms n q) =ᵐ[μ] physicalTerms n)
    (hPhysical : ∀ᵐ q ∂μ, HasSum (fun n => physicalTerms n q) (physicalSum q)) :
    (fun q => sum q) =ᵐ[μ] physicalSum := by
  obtain ⟨s,hs,hsAE⟩ := (tendstoInMeasure_of_tendsto_Lp hLp.tendsto_sum_nat).exists_seq_tendsto_ae
  have hv : ∀ᵐ q ∂μ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, terms i : Lp Z 2 μ) q = ∑ i ∈ Finset.range n, terms i q :=
    ae_all_iff.mpr fun n => Lp.coeFn_fun_finsetSum (Finset.range n) terms
  filter_upwards [hsAE,hv,ae_all_iff.mpr hTerms,hPhysical] with q hL hV hT hP
  have hSame : (fun n => (∑ i ∈ Finset.range (s n), terms i : Lp Z 2 μ) q) =
      fun n => ∑ i ∈ Finset.range (s n), physicalTerms i q := by
    funext n
    rw [hV]; exact Finset.sum_congr rfl (fun i _ => hT i)
  have hL' : Tendsto (fun n => ∑ i ∈ Finset.range (s n), physicalTerms i q)
      atTop (𝓝 (sum q)) := by rw [← hSame]; exact hL
  exact tendsto_nhds_unique hL' (hP.tendsto_sum_nat.comp hs.tendsto_atTop)

/-- Absolute convergence in the prescribed L² slot identifies the pointwise
ordered series and the strong limit of the same factorial approximations. -/
private theorem originalPositiveSlot_factorialSeries_limit
    (j : ℕ) (M A : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (term : ℕ → (k : ℕ) → Fin (k^j) → Lp Z 2 μ)
    (out : (k : ℕ) → Fin (k^j) → Lp Z 2 μ)
    (hb : ∀ n k i, ‖term n k i‖ ≤ A * M^k)
    (hlim : ∀ k i, Tendsto (fun n => term n k i) atTop (𝓝 (out k i)))
    (series : ℕ → P → Z) (seriesLimit : P → Z)
    (hSeries : ∀ n, ∀ᵐ q ∂μ, HasSum
      (fun k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), term n k i q) (series n q))
    (hSeriesLimit : ∀ᵐ q ∂μ, HasSum
      (fun k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), out k i q) (seriesLimit q)) :
    let v := fun n k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), term n k i;
    let w := fun k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), out k i;
    (∀ n, Summable (fun k => ‖v n k‖)) ∧ Summable (fun k => ‖w k‖) ∧
    Tendsto (fun n => ∑' k, v n k) atTop (𝓝 (∑' k, w k)) ∧
    (∀ n, (fun q => (∑' k, v n k) q) =ᵐ[μ] series n) ∧
    (fun q => (∑' k, w k) q) =ᵐ[μ] seriesLimit := by
  let bound := fun k : ℕ => A * ((k : ℝ)^j * M^k / (k ! : ℝ))
  have hs : Summable bound := (orderedJetFactorMajorantSummable j M hM).mul_left A
  have hEstimate (k : ℕ) (z : Fin (k^j) → Lp Z 2 μ) (hz : ∀ i, ‖z i‖ ≤ A * M^k) :
      ‖(k ! : ℝ)⁻¹ • ∑ i, z i‖ ≤ bound k := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)⁻¹)]
    calc
      _ ≤ (k ! : ℝ)⁻¹ * (∑ i, ‖z i‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (k ! : ℝ)⁻¹ * (∑ _i : Fin (k^j), (A * M^k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hz i) (by positivity)
      _ = bound k := by simp [bound, div_eq_mul_inv]; ring
  have hc (k : ℕ) (i : Fin (k^j)) : ‖out k i‖ ≤ A * M^k :=
    le_of_tendsto (tendsto_norm.comp (hlim k i)) (Eventually.of_forall fun n => hb n k i)
  have hPointwise (z : (k : ℕ) → Fin (k^j) → Lp Z 2 μ)
      (hz : ∀ k i, ‖z k i‖ ≤ A * M^k) (measuredValue : P → Z)
      (hValue : ∀ᵐ q ∂μ, HasSum (fun k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), z k i q)
        (measuredValue q)) :
      (fun q => (∑' k, (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), z k i) q) =ᵐ[μ] measuredValue := by
    let f := fun k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), z k i
    have hAbs : Summable (fun k => ‖f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hEstimate k _ (hz k)) hs
    apply originalLpSeries_hasItsLiteralAlmostEverywhereSum f (∑' k, f k)
      hAbs.of_norm.hasSum _ measuredValue _ hValue
    intro k
    exact (Lp.coeFn_smul ((k ! : ℝ)⁻¹) (∑ i : Fin (k^j), z k i)).trans
      ((Lp.coeFn_fun_finsetSum Finset.univ (z k)).fun_comp ((k ! : ℝ)⁻¹ • ·))
  refine ⟨fun n => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => hEstimate k _ (hb n k)) hs,
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hEstimate k _ (hc k)) hs,
    ?_, fun n => hPointwise (term n) (hb n) (series n) (hSeries n),
      hPointwise out hc seriesLimit hSeriesLimit⟩
  apply tendsto_tsum_of_dominated_convergence hs
  · intro k
    exact (tendsto_finsetSum Finset.univ (fun i _ => hlim k i)).const_smul ((k ! : ℝ)⁻¹)
  · exact Eventually.of_forall fun n k => hEstimate k _ (hb n k)

end MeasuredOrderedExponential

section MeasuredAffineExponential

open scoped ENNReal

variable {P A Z : Type*} [MeasurableSpace P] {μ : Measure P}
variable [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Read the exact affine exponential through its bounded L² read. The
pointwise intertwining is required separately for each vector on a countable
power orbit. It does not require a continuous Sobolev evaluation at any point. -/
private theorem originalAffineExponential_hasItsLiteralAlmostEverywhereValue
    (read : A →L[ℝ] Lp Z 2 μ)
    (D : (A × ℝ) →L[ℝ] A × ℝ) (E : P → (Z × ℝ) →L[ℝ] Z × ℝ)
    (hDE : ∀ y : A × ℝ,
      (fun q => (read (D y).1 q, (D y).2)) =ᵐ[μ]
        (fun q => E q (read y.1 q,y.2)))
    (x : A × ℝ) :
    (fun q => read (NormedSpace.exp D x).1 q) =ᵐ[μ]
      fun q => (NormedSpace.exp (E q) (read x.1 q,x.2)).1 := by
  let fstA := ContinuousLinearMap.fst ℝ A ℝ
  let fstZ := ContinuousLinearMap.fst ℝ Z ℝ
  let L := read.comp (fstA.comp (ContinuousLinearMap.apply ℝ (A × ℝ) x))
  let term (n : ℕ) := (n ! : ℝ)⁻¹ • L (D^n)
  have hPow (n : ℕ) :
      (fun q => (read ((D^n) x).1 q, ((D^n) x).2)) =ᵐ[μ]
        fun q => ((E q)^n) (read x.1 q,x.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [hDE ((D^n) x),ih] with q hq hq'
      rw [pow_succ', pow_succ']
      change (read (D ((D^n) x)).1 q, (D ((D^n) x)).2) =
        E q (((E q)^n) (read x.1 q,x.2))
      exact hq.trans (congrArg (E q) hq')
  have hOp : Summable (fun n : ℕ => ‖(n ! : ℝ)⁻¹ • (D^n)‖) := by
    apply NormedSpace.norm_expSeries_summable_of_mem_ball' (𝕂 := ℝ) D
    rw [NormedSpace.expSeries_radius_eq_top]
    exact Metric.mem_eball.mpr (edist_lt_top _ _)
  have hTerm : Summable (fun n => ‖term n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hOp.mul_left ‖L‖)
    simpa only [term, map_smul] using L.le_opNorm ((n ! : ℝ)⁻¹ • (D^n))
  have hRead : HasSum term (read (NormedSpace.exp D x).1) := by
    change HasSum term (L (NormedSpace.exp D))
    simpa only [term, map_smul] using L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
  have hEval : ∀ᵐ q ∂μ, ∀ n : ℕ,
      term n q = (n ! : ℝ)⁻¹ • (((E q)^n) (read x.1 q,x.2)).1 := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [hPow n, Lp.coeFn_smul ((n ! : ℝ)⁻¹) (L (D^n))] with q hq hs
    exact hs.trans (congrArg (fun a : Z × ℝ => (n ! : ℝ)⁻¹ • a.1) hq)
  apply originalLpSeries_hasItsLiteralAlmostEverywhereSum term _ hRead
    (fun n q => (n ! : ℝ)⁻¹ • (((E q)^n) (read x.1 q,x.2)).1) _
  · intro n
    exact hEval.mono fun _ h => h n
  · filter_upwards with q
    let R := fstZ.comp (ContinuousLinearMap.apply ℝ (Z × ℝ) (read x.1 q,x.2))
    have hFibre := R.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (E q))
    change HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • R ((E q)^n)) (R (NormedSpace.exp (E q)))
    simpa only [map_smul] using hFibre

end MeasuredAffineExponential


section PhysicalCoefficientRead

open scoped ENNReal

variable {P A Z : Type*} [MeasurableSpace P] {μ : Measure P}
variable [NormedAddCommGroup A] [NormedSpace ℝ A]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A continuous normalized coefficient read acquires its exact linear law
from the physical realization and the positive scalar multiplier. -/
private theorem originalPhysicalRead_fromNormalizedCoefficient
    (weight : P → ℝ) (hweight : MemLp weight ∞ μ) (hPos : ∀ q, weight q ≠ 0)
    (enc : A → Lp Z 2 μ) (hEnc : Continuous enc)
    (v : A → P → Z)
    (hV : ∀ a b : A, ∀ c : ℝ, ∀ q : P, v (a+c•b) q = v a q+c•v b q)
    (hSame : ∀ a, (fun q => v a q) =ᵐ[μ] (fun q => weight q • enc a q)) :
    ∃ R : A →L[ℝ] Lp Z 2 μ, ∀ a : A, (fun q => R a q) =ᵐ[μ] v a := by
  have hLinear (a b : A) (c : ℝ) : enc (a+c•b) = enc a + c • enc b := by
    apply Lp.ext
    filter_upwards [hSame (a+c•b),hSame a,hSame b,
      Lp.coeFn_add (enc a) (c • enc b),Lp.coeFn_smul c (enc b)] with q h1 h2 h3 hs ht
    apply smul_right_injective Z (hPos q)
    calc
      _ = v (a+c•b) q := h1.symm
      _ = v a q+c•v b q := hV a b c q
      _ = weight q • (enc a + c • enc b) q := by
        simp only [h2,h3,hs,Pi.add_apply,ht,Pi.smul_apply,smul_add,smul_comm (weight q) c]
  have hZero : enc 0 = 0 := by
    have h := hLinear 0 0 1
    simp only [one_smul, add_zero] at h
    exact add_left_cancel (show enc 0 + enc 0 = enc 0 + 0 from h.symm.trans (add_zero _).symm)
  let e : A →L[ℝ] Lp Z 2 μ :=
    ⟨{ toFun := enc
       map_add' := fun a b => by simpa only [one_smul] using hLinear a b 1
       map_smul' := fun c b => by simpa only [zero_add,hZero,RingHom.id_apply] using hLinear 0 b c }, hEnc⟩
  let Φ := hweight.toLp weight
  let mult := ContinuousLinearMap.lsmul ℝ ℝ (E := Z)
  let mulL := mult.holderL μ ∞ 2 2
  refine ⟨(mulL Φ).comp e, fun a => ?_⟩
  change (fun q => (mulL Φ (enc a)) q) =ᵐ[μ] v a
  filter_upwards [mult.coeFn_holder (r := 2) Φ (enc a), hweight.coeFn_toLp, hSame a] with q hm hq hv
  exact hm.trans (by rw [show Φ q = weight q from hq]; exact hv.symm)

end PhysicalCoefficientRead


section ActualOneFormRead

universe u v

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The actual normalized coordinate homeomorphism and physical read supply a
bounded L² read of the original one-form in each literal metric frame slot. -/
private theorem originalPhysicalOneForm_operatorRead :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let Aref := S.reference.val.val;
  let F := ASDAdjoint.AdjointModel;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  letI : MeasurableSpace P := borel P;
  S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (A : Type v) [NormedAddCommGroup A] [NormedSpace ℝ A],
    let W := ASDDomains.Sobolev E J S.atlas g S.measure Aref D 1 S.order;
    ∀ (enc : A ≃ₜ W) (read : A → ASDAdjoint.CovariantTensor E 1),
    (∀ x, ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref D 1 S.order S.weight (enc x) (read x)) →
    (∀ x y, ∀ c : ℝ, read (x+c•y) = read x+c•read y) →
    ∀ d : Fin 1 → Fin 4, ∃ R : A →L[ℝ] Lp (SU2Model →L[ℂ] SU2Model) 2 S.measure,
      ∀ x, (fun q => R x q) =ᵐ[S.measure] fun q =>
        ASDAdjoint.conjugateInFrame E q
          (J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q))
          (read x q (fun i => CovariantSobolev.metricFrame g q (d i))) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  letI : BorelSpace P := ⟨rfl⟩
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let Aref := S.reference.val.val
  let F := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let μ := S.measure
  intro hWeight A _ _
  let W := ASDDomains.Sobolev E J S.atlas g μ Aref D 1 S.order
  intro enc read hP hLin d
  let Z := CovariantSobolev.JetValue (n := 4) (r := r) 1 0
  let raw (x : A) : Lp Z 2 μ := (enc x).val.ofLp (0 : Fin (S.order+1))
  let fmt (x : A) : P → Z := CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (read x)
  have hRaw : Continuous raw := ((PiLp.proj (p := 2) (𝕜 := ℝ) _
    (0 : Fin (S.order+1))).continuous.comp continuous_subtype_val).comp enc.continuous
  have hWeightBound : MemLp S.weight ∞ μ := by
    apply memLp_top_of_bound hWeight.1.1.continuous.measurable.aestronglyMeasurable 1
    exact ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hWeight.1.2.1 q).1.le]
      exact (hWeight.1.2.1 q).2
  have hFmt (x y : A) (c : ℝ) (q : P) : fmt (x+c•y) q = fmt x q+c•fmt y q := by
    have hF (t : ASDAdjoint.CovariantTensor E 1) :
        CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) t q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) F g q b (t q) := by
      apply WithLp.ofLp_injective 2
      funext v
      simp [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value]
    dsimp only [fmt]
    simp only [hF,hLin,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  obtain ⟨R,hR⟩ := originalPhysicalRead_fromNormalizedCoefficient S.weight hWeightBound
    (fun q => (hWeight.1.2.1 q).1.ne') raw hRaw fmt hFmt hP
  let slot := originalCFCCoefficientSlot r 1 d
  let inc := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let recover := (originalModelCFCCoefficientEquiv r b).symm
  let C := inc.comp (recover.toContinuousLinearMap.comp slot)
  refine ⟨(C.compLpL 2 μ).comp R,?_⟩
  intro x
  filter_upwards [C.coeFn_compLpL (R x),hR x] with q h1 h2
  change ((C.compLpL 2 μ) (R x)) q = _
  rw [h1, h2]
  let a := read x q (fun i => CovariantSobolev.metricFrame g q (d i))
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) F q b
  have hSlot : slot (fmt x q) = I a := by
    apply PiLp.ext
    intro i
    simp only [slot,originalCFCCoefficientSlot,fmt,CovariantWeakSobolev.weightedTensor,one_mul]
    rfl
  have hI := original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q a
  change inc (recover (slot (fmt x q))) = _
  rw [hSlot,hI]
  change inc (recover ((originalModelCFCCoefficientEquiv r b)
    (CovariantSobolev.fiberCoordinates F (V := ASDAdjoint.Fiber E) q a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact J.frame_conjugation q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q) a

end ActualOneFormRead

run_cmd Lean.logInfo "AGY30:PHYSICAL_SMALL_GAUGE_ORDERED_JET_COUNT_END_NOT_PASS"
section MatrixEndStabilizer

open scoped Matrix

private abbrev EndMatrix := Matrix (Fin 2) (Fin 2) ℂ

private theorem specialUnitaryStar_eq_adjugate
    (U : EndMatrix) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star U = U.adjugate := by
  obtain ⟨hunit, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have hleft : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hunit
  have hright : U * U.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  calc
    star U = star U * (U * U.adjugate) := by rw [hright, mul_one]
    _ = U.adjugate := by rw [← mul_assoc, hleft, one_mul]

private theorem specialUnitarySymmetricPart_eq_scalar
    (U : EndMatrix) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U + star U = (U 0 0 + U 1 1) • (1 : EndMatrix) := by
  rw [specialUnitaryStar_eq_adjugate U hU, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

private theorem specialUnitaryZeroSkewPart_eq_center
    (U : EndMatrix) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hskew : U - star U = 0) :
    U = 1 ∨ U = -1 := by
  have hstar : star U = U := (sub_eq_zero.mp hskew).symm
  have hsum := specialUnitarySymmetricPart_eq_scalar U hU
  rw [hstar] at hsum
  have hscalar : U = ((U 0 0 + U 1 1) / 2) • (1 : EndMatrix) := by
    ext i j
    have hij := congrArg (fun M : EndMatrix => M i j) hsum
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination (1 / 2 : ℂ) * hij
  let s : ℂ := (U 0 0 + U 1 1) / 2
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
  change U = s • (1 : EndMatrix) at hscalar
  rw [hscalar, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hfactor : (s - 1) * (s + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hfactor with hpos | hneg
  · have hs : s = 1 := sub_eq_zero.mp hpos
    rw [hscalar, hs, one_smul]
    exact Or.inl rfl
  · have hs : s = -1 := eq_neg_of_add_eq_zero_left hneg
    exact Or.inr (by rw [hscalar, hs, neg_one_smul])

private theorem specialUnitarySkewCommutant_eq_fullCommutant
    (U J : EndMatrix) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hskew : Commute (U - star U) J) :
    Commute U J := by
  let c : ℂ := U 0 0 + U 1 1
  have hsum : U + star U = c • (1 : EndMatrix) :=
    specialUnitarySymmetricPart_eq_scalar U hU
  have hs : Commute (c • (1 : EndMatrix)) J := by
    change (c • (1 : EndMatrix)) * J = J * (c • (1 : EndMatrix))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hSumCommute : Commute (U + star U) J := hsum ▸ hs
  have hdouble := hskew.add_left hSumCommute
  have he : U - star U + (U + star U) = U + U := by abel
  rw [he] at hdouble
  change (U + U) * J = J * (U + U) at hdouble
  simp only [add_mul, mul_add] at hdouble
  change U * J = J * U
  ext i j
  have hij := congrArg (fun M : EndMatrix => M i j) hdouble
  simp only [Matrix.add_apply] at hij
  linear_combination (1 / 2 : ℂ) * hij



/-- If the original holonomy fixes no nonzero adjoint coefficient, its
special-unitary commutant is the literal two-element center. -/
private theorem originalIrreducibleEndCommutant_isCenter
    {ι : Type*} (H : ι → EndMatrix) (U : EndMatrix)
    (hu : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hComm : ∀ i, Commute U (H i))
    (hFixed : ∀ X : EndMatrix, star X = -X → Matrix.trace X = 0 →
      (∀ i, Commute X (H i)) → X = 0) : U = 1 ∨ U = -1 := by
  have hU := Unitary.mem_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hu).1
  have hStarComm (i : ι) : Commute (star U) (H i) := by
    change star U * H i = H i * star U
    calc
      _ = (star U * H i) * (U * star U) := by rw [hU.2,mul_one]
      _ = (star U * (H i * U)) * star U := by noncomm_ring
      _ = _ := by rw [← (hComm i).eq, ← mul_assoc, hU.1, one_mul]
  have hSkew : star (U-star U) = -(U-star U) := by
    rw [star_sub, star_star, neg_sub]
  have hTrace : Matrix.trace (U-star U) = 0 := by
    have he := congrArg Matrix.trace (specialUnitarySymmetricPart_eq_scalar U hu)
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one] at he
    have hT : U 0 0 + U 1 1 = Matrix.trace U := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [hT, Fintype.card_fin] at he
    simp only [smul_eq_mul, Nat.cast_ofNat] at he
    rw [Matrix.trace_sub]
    linear_combination -he
  have hz := hFixed (U-star U) hSkew hTrace (fun i => (hComm i).sub_left (hStarComm i))
  exact specialUnitaryZeroSkewPart_eq_center U hu hz

/-- A noncentral Cartan holonomy forces the literal diagonal stabilizer
in its same unitary end frame. -/
private theorem originalReducibleEndCommutant_isDiagonal
    (D : Fin 2 → ℂ) (hD : D 0 ≠ D 1) (U : EndMatrix)
    (hComm : Commute U (Matrix.diagonal D)) : U = Matrix.diagonal (fun i => U i i) := by
  have hoff (i j : Fin 2) (hij : i ≠ j) (hd : D i ≠ D j) : U i j = 0 := by
    have h := congrArg (fun M : EndMatrix => M i j) hComm.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hh : U i j * (D j - D i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hd.symm)
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simpa using hoff 0 1 (by decide) hD
  · simpa using hoff 1 0 (by decide) hD.symm
  · simp

/-- The same real quaternion line and the same adjoint rank-three summand
are closed under the literal rank-two matrix product. The anticommutator
is the scalar trace coefficient, including its sign. -/
private theorem tracelessRankTwoAnticommutator
    (A B : EndMatrix) (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) :
    A * B + B * A = Matrix.trace (A * B) • (1 : EndMatrix) := by
  have ha : A 1 1 = -A 0 0 := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hA
  have hb : B 1 1 = -B 0 0 := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;> ring

private theorem tracelessRankTwoProduct
    (A B : EndMatrix) (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) :
    A * B = (Matrix.trace (A * B) / 2) • (1 : EndMatrix) +
      (1 / 2 : ℂ) • (A * B - B * A) := by
  have h := tracelessRankTwoAnticommutator A B hA hB
  ext i j
  have hij := congrArg (fun M : EndMatrix => M i j) h
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination (1 / 2 : ℂ) * hij

/-- The scalar slot in the quaternion product is real, and the remaining
commutator is in the same traceless skew-Hermitian adjoint fibre. -/
private theorem actualRankTwoQuaternionProduct
    (A B : EndMatrix) (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0)
    (hAs : star A = -A) (hBs : star B = -B) :
    A * B = ((Matrix.trace (A * B)).re / 2 : ℝ) • (1 : EndMatrix) +
      (1 / 2 : ℝ) • (A * B - B * A) ∧
    Matrix.trace (A * B - B * A) = 0 ∧
    star (A * B - B * A) = -(A * B - B * A) := by
  have hAB : star (A * B) = B * A := by simp [star_mul, hAs, hBs]
  have hBA : star (B * A) = A * B := by simp [star_mul, hAs, hBs]
  have hTraceStar : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc
      star (Matrix.trace (A * B)) = Matrix.trace (star (A * B)) :=
        (Matrix.trace_conjTranspose (A * B)).symm
      _ = Matrix.trace (A * B) := by rw [hAB, Matrix.trace_mul_comm]
  have hTraceReal : ((Matrix.trace (A * B)).re : ℂ) = Matrix.trace (A * B) := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hTraceStar
      rw [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  have hProd := tracelessRankTwoProduct A B hA hB
  refine ⟨?_, ?_, ?_⟩
  · convert hProd using 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hTraceReal]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]
  · rw [star_sub, hAB, hBA, neg_sub]
section MatrixExponential

open scoped Matrix.Norms.Operator

private def actualMatrixEntry (i j : Fin 2) : EndMatrix →L[ℝ] ℂ :=
  ⟨{ toFun := fun U => U i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
    continuous_apply_apply i j⟩


/-- The exact rank-two Hermitian and determinant conditions survive an actual
coefficient limit. This leaves the original center in the C-end branch. -/
private theorem originalEndCoefficientLimit_mem_specialUnitary
    {T : Type*} (l : Filter T) [NeBot l] (g : T → EndMatrix) (U : EndMatrix)
    (hlimit : Tendsto g l (𝓝 U))
    (hSU2 : ∀ᶠ t in l, g t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hStar : Continuous (fun F : EndMatrix => star F) := by
    change Continuous (fun F : EndMatrix => (fun i j => star (F j i)) : EndMatrix → EndMatrix)
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp (continuous_apply_apply j i)
  have hGramCont : Continuous (fun F : EndMatrix => star F * F) :=
    hStar.mul continuous_id
  have hDetCont : Continuous (fun F : EndMatrix => Matrix.det F) := by
    simp only [Matrix.det_fin_two]
    exact ((continuous_apply_apply 0 0).mul (continuous_apply_apply 1 1)).sub
      ((continuous_apply_apply 0 1).mul (continuous_apply_apply 1 0))
  have hGram := (hGramCont.tendsto U).comp hlimit
  have hDet := (hDetCont.tendsto U).comp hlimit
  have hGramEvent : (fun t => star (g t) * g t) =ᶠ[l] fun _ => 1 :=
    hSU2.mono fun t ht => Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp ht).1
  have hDetEvent : (fun t => Matrix.det (g t)) =ᶠ[l] fun _ => 1 :=
    hSU2.mono fun t ht => (Matrix.mem_specialUnitaryGroup_iff.mp ht).2
  exact Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr
    (tendsto_nhds_unique hGram (tendsto_const_nhds.congr' hGramEvent.symm)),
    tendsto_nhds_unique hDet (tendsto_const_nhds.congr' hDetEvent.symm)⟩

/-- Per actual end coefficient ray, retain the original SU(2) limiting
coefficient and any strictly smaller exponential remainder after applying
the already verified temporal intertwining theorem. The R_U equal-rate
Hardy case and the C zero-rate spatial estimate are separate inputs. -/
private theorem actualRankTwoTemporalIntertwiner_limit
    (sign C M γ : ℝ) (hs : sign = 1 ∨ sign = -1) (hC : 0 ≤ C) (hM : 0 ≤ M) (hγ : 0 < γ)
    (u a b : ℝ → EndMatrix) (hu : ContinuousOn u (Ici (0 : ℝ)))
    (ha : ContinuousOn a (Ici (0 : ℝ))) (hb : ContinuousOn b (Ici (0 : ℝ)))
    (hD : ∀ t : ℝ, 0 < t → HasDerivAt u (sign • (u t * a t - b t * u t)) t)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ M ∧ ‖a t‖ + ‖b t‖ ≤ C * Real.exp (-γ * t))
    (hUnitary : ∀ t : ℝ, 0 ≤ t → u t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ U : EndMatrix,
      U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ Tendsto u atTop (𝓝 U) ∧
      (∀ t : ℝ, 0 ≤ t → ‖u t - U‖ ≤ (M * C / γ) * Real.exp (-γ * t)) ∧
      ∀ δ : ℝ, 0 < δ → δ < γ →
        MemLp (fun t : ℝ => Real.exp (δ * t) • (u t - U)) 2
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
  obtain ⟨U, hU, hRate, hRemainder⟩ :=
    OriginalASDWeightedScalarGaugeQuotient.original_temporal_intertwiner_has_exact_end_limit_and_a_smaller_weighted_remainder
      EndMatrix sign C M γ hs hC hM hγ u a b hu ha hb hD hdecay
  have hClosed := originalEndCoefficientLimit_mem_specialUnitary atTop u U hU
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hUnitary t ht)
  exact ⟨U, hClosed, hU, hRate, hRemainder⟩
/-- The actual two-dimensional determinant is constant along the same
traceless exponential. No invertibility or auxiliary representation is
assumed in the determinant calculation. -/
private theorem rankTwoExp_mem_specialUnitary
    (A : EndMatrix) (hskew : star A = -A) (htrace : Matrix.trace A = 0) :
    NormedSpace.exp A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by

  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  let U := fun t : ℝ => NormedSpace.exp (t • A)
  have hU (t : ℝ) : HasDerivAt U (A * U t) t := hasDerivAt_exp_smul_const' A t
  have he (t : ℝ) (i j : Fin 2) :
      HasDerivAt (fun s : ℝ => U s i j) ((A * U t) i j) t :=
    (actualMatrixEntry i j).hasFDerivAt.comp_hasDerivAt t (hU t)
  have hGram (t : ℝ) (i j : Fin 2) :
      HasDerivAt (fun s : ℝ => (star (U s) * U s) i j) 0 t := by
    have h := (((he t 0 i).star).mul (he t 0 j)).add (((he t 1 i).star).mul (he t 1 j))
    have hzero : star (A * U t) * U t + star (U t) * (A * U t) = 0 := by
      rw [star_mul, hskew]
      noncomm_ring
    have hz := congrArg (fun M : EndMatrix => M i j) hzero
    have hchange : (fun s : ℝ => (star (U s) * U s) i j) =
        fun s : ℝ => star (U s 0 i) * U s 0 j + star (U s 1 i) * U s 1 j := by
      funext s
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    rw [hchange]
    refine h.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply, Matrix.zero_apply] at hz
    simpa [Matrix.mul_apply, Fin.sum_univ_two, add_assoc, add_left_comm, add_comm] using hz
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    have hgi := is_const_of_deriv_eq_zero (fun t => (hGram t i j).differentiableAt)
      (fun t => (hGram t i j).deriv) (1 : ℝ) 0
    simpa [U, NormedSpace.exp_zero] using hgi
  · have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Matrix.det (U s)) 0 t := by
      have h := ((he t 0 0).mul (he t 1 1)).sub ((he t 0 1).mul (he t 1 0))
      simp only [Matrix.det_fin_two]
      refine h.congr_deriv ?_
      have hDiag : A 1 1 = -A 0 0 := by
        have ht : A 0 0 + A 1 1 = 0 := by
          simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using htrace
        exact eq_neg_of_add_eq_zero_right ht
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hDiag]
      ring
    have hdet := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) (1 : ℝ) 0
    simpa [U, NormedSpace.exp_zero] using hdet
/-- On the small logarithm branch, the literal SU(2) determinant forces
tracelessness of that very same skew operator. -/
private theorem actualRankTwoSmallLog_trace_zero
    (ξ : EndMatrix) (hs : star ξ = -ξ)
    (htrSmall : ‖Matrix.trace ξ‖ < 2*Real.pi)
    (hu : NormedSpace.exp ξ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Matrix.trace ξ = 0 := by
  let z : ℂ := Matrix.trace ξ / 2
  let A : EndMatrix := ξ - z • 1
  have hz : star z = -z := by
    have hc : star (Matrix.trace ξ) = -Matrix.trace ξ := by
      rw [← Matrix.trace_conjTranspose]
      change Matrix.trace (star ξ) = _
      rw [hs, Matrix.trace_neg]
    change (starRingEnd ℂ) (Matrix.trace ξ / 2) = -(Matrix.trace ξ / 2)
    rw [map_div₀, map_ofNat, show (starRingEnd ℂ) (Matrix.trace ξ) = _ from hc]
    ring
  have hAtrace : Matrix.trace A = 0 := by
    dsimp only [A,z]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    norm_num <;> ring
  have hAstar : star A = -A := by
    dsimp only [A]
    rw [star_sub, hs, star_smul, hz, star_one, neg_smul]
    abel
  have hAExp := (Matrix.mem_specialUnitaryGroup_iff.mp
    (rankTwoExp_mem_specialUnitary A hAstar hAtrace)).2
  have hzExp : NormedSpace.exp (z • (1 : EndMatrix)) = Complex.exp z • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp (algebraMap ℂ EndMatrix)
      (continuous_algebraMap ℂ EndMatrix) z).symm
  have hξ : ξ = A + z • (1 : EndMatrix) := by dsimp only [A]; abel
  have hdetξ : (Complex.exp z)^2 = 1 := by
    have hg := (Matrix.mem_specialUnitaryGroup_iff.mp hu).2
    have hc : Commute A (z • (1 : EndMatrix)) := (Commute.one_right A).smul_right z
    rw [hξ, NormedSpace.exp_add_of_commute hc, hzExp, Matrix.det_mul,
      hAExp, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, one_mul] at hg
    exact hg
  have h : Complex.exp (Matrix.trace ξ) = 1 := by
    rw [← hdetξ, ← Complex.exp_nat_mul]
    congr 1
    dsimp only [z]
    norm_num
    ring
  obtain ⟨i,hi⟩ := Complex.exp_eq_one_iff.mp h
  have hsmall : |(i : ℝ)| < 1 := by
    have hZ : ‖Matrix.trace ξ‖ = |(i : ℝ)| * (2*Real.pi) := by
      rw [hi]
      simp [norm_mul, Complex.norm_intCast, abs_of_pos Real.pi_pos]
    rw [hZ] at htrSmall
    exact (mul_lt_mul_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp
      (by simpa only [one_mul] using htrSmall)
  by_cases hi0 : i = 0
  · simpa [hi0] using hi
  · have hh : 1 ≤ |(i : ℝ)| := by
      have hp : 0 < |i| := abs_pos.mpr hi0
      have hp' : 1 ≤ |i| := by omega
      exact_mod_cast hp'
    exact (not_lt_of_ge hh hsmall).elim

/-- The same fibre exponential preserves its Hermitian form and every
rank-two alternating determinant form, including the actual bundle form. -/
private theorem actualAdjointExponential_preservesRankTwo
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (b : OrthonormalBasis (Fin 2) ℂ V) (ξ : ASDAdjoint.AdjointFiber V)
    (volForm : V [⋀^Fin 2]→ₗ[ℂ] ℂ) :
    let D := ASDAdjoint.AdjointFiber.toEnd V ξ;
    let U := NormedSpace.exp D;
    (∀ v w : V, inner ℂ (U v) (U w) = inner ℂ v w) ∧
      ∀ z : Fin 2 → V, volForm (fun i => U (z i)) = volForm z := by
  let D := ASDAdjoint.AdjointFiber.toEnd V ξ
  let U := NormedSpace.exp D
  letI : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs : D ∈ skewAdjoint (V →L[ℂ] V) := ξ.property.1
  have ht : LinearMap.trace ℂ V D.toLinearMap = 0 := ξ.property.2
  have hu : U ∈ unitary (V →L[ℂ] V) := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs
  constructor
  · intro v w
    rw [← ContinuousLinearMap.adjoint_inner_right U v (U w)]
    have hval := congrArg (fun T : V →L[ℂ] V => T w) (Unitary.mem_iff.mp hu).1
    exact congrArg (inner ℂ v) hval
  · let L : (V →L[ℂ] V) →ₗ[ℂ] EndMatrix :=
      (LinearMap.toMatrix b.toBasis b.toBasis).comp (ContinuousLinearMap.coeLM ℂ)
    let F : (V →L[ℂ] V) →+* EndMatrix :=
      (LinearMap.toMatrixAlgEquiv b.toBasis).toAlgHom.toRingHom.comp
        ContinuousLinearMap.toLinearMapRingHom
    have hF : Continuous F := by
      change Continuous L
      exact L.continuous_of_finiteDimensional
    have hStar : star (F D) = - F D := by
      change (LinearMap.toMatrix b.toBasis b.toBasis D.toLinearMap)ᴴ = _
      rw [← LinearMap.toMatrix_adjoint b b, ContinuousLinearMap.adjoint_toLinearMap]
      have hskew : D.adjoint = -D := skewAdjoint.mem_iff.mp hs
      rw [hskew]
      exact L.map_neg _
    have hTr : Matrix.trace (F D) = 0 :=
      (LinearMap.trace_eq_matrix_trace ℂ b.toBasis D.toLinearMap).symm.trans ht
    have hExp := NormedSpace.map_exp F hF D
    have hDet := (Matrix.mem_specialUnitaryGroup_iff.mp
      (rankTwoExp_mem_specialUnitary (F D) hStar hTr)).2
    rw [← hExp] at hDet
    change Matrix.det (LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap) = 1 at hDet
    rw [LinearMap.det_toMatrix] at hDet
    intro z
    let w : V [⋀^Fin 2]→ₗ[ℂ] ℂ := volForm
    change w (U.toLinearMap ∘ z) = w z
    rw [w.eq_smul_basis_det b.toBasis]
    simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, hDet, one_mul]

end MatrixExponential
end MatrixEndStabilizer
section OriginalSmoothGaugeExponential

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The smooth approximant exponentiates in the original rank-two bundle.
Both total maps and the same Frobenius End section are smooth. -/
theorem originalSmoothAdjointExponentiates :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  ∀ ξ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E S.adjoint ξ →
    ∃ u : ASDConfiguration.SmoothGauge E,
      (∀ q : P, (u.map q).toContinuousLinearMap =
        NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (ξ q))) ∧
      ASDWeightedGauge.SmoothEndSection E S.endGeometry
        (fun q => (u.map q).toContinuousLinearMap) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (V q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (V q)))
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) :=
    fun q => NormedAlgebra.restrictScalars ℚ ℂ _
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℝ] V q) :=
    fun q => NormedAlgebra.restrictScalars ℚ ℝ _
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q : P => V q →L[ℝ] V q
  intro ξ hξ
  let D := fun q : P => ASDAdjoint.AdjointFiber.toEnd _ (ξ q)
  let pos := fun q : P => NormedSpace.exp (D q)
  let neg := fun q : P => NormedSpace.exp (-D q)
  let map (q : P) : V q ≃L[ℂ] V q :=
    ContinuousLinearEquiv.equivOfInverse' (pos q) (neg q)
      (by
        change NormedSpace.exp (D q) * NormedSpace.exp (-D q) = 1
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (D q)).neg_right,
          add_neg_cancel, NormedSpace.exp_zero])
      (by
        change NormedSpace.exp (-D q) * NormedSpace.exp (D q) = 1
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (D q)).neg_left,
          neg_add_cancel, NormedSpace.exp_zero])
  have pres (q : P) :=
    actualAdjointExponential_preservesRankTwo
      ((EuclideanSpace.basisFun (Fin 2) ℂ).map
        (H.unitaryFrame q q (mem_baseSet_trivializationAt ASDWeightedGauge.EndModel
          (ASDWeightedGauge.EndFiber E) q)).symm) (ξ q) (E.bundle.determinant q.val).toAlternatingMap
  have hGeom (v : ASDAdjoint.Section E) (hv : ASDAdjoint.SmoothSection E J v) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞
        (fun q : P => (⟨q,(NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (v q))).restrictScalars ℝ⟩ :
          TotalSpace R Hom)) := by
    have hs := originalNativeHomExponential_smooth S _ (J.inclusion_smooth.comp hv)
    simpa only [originalComplexExponential_restrictScalars] using hs
  have hNeg : ASDAdjoint.SmoothSection E J (fun q => - ξ q) := by
    exact hξ.neg_section
  have hPosHom := hGeom ξ hξ
  have hNegHom := hGeom (fun q => -ξ q) hNeg
  have hp : ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) (𝓡 4) ∞ (π SU2Model V) :=
    Bundle.contMDiff_proj V
  let u : ASDConfiguration.SmoothGauge E :=
    { map := map
      hermitian := fun q v w => (pres q).1 v w
      determinant := fun q v w => by
        have h := (pres q).2 ![v,w]
        have hv : (fun i => pos q (![v,w] i)) = ![(map q) v,(map q) w] := by
          funext i
          fin_cases i <;> rfl
        rw [hv] at h
        exact h
      smooth := (hPosHom.comp hp).clm_bundle_apply contMDiff_id
      inverse_smooth := (hNegHom.comp hp).clm_bundle_apply contMDiff_id }
  exact ⟨u,fun _ => rfl,originalEnd_sectionSmooth_of_itsActualRealHom S _ hPosHom⟩

open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open scoped Matrix

/-- The two deck actions used in the original orbifold gauge lift are inverse
continuous linear maps on the actual original SU(2) model. -/
private theorem originalDeckUnitaryAction_hasLiteralEquivalence (ν ell : ℕ) (k : ℤ) :
    ∃ e : SU2Model ≃L[ℂ] SU2Model,
      (∀ v, e v = ASDAdjoint.deckUnitaryAction ν ell k v) ∧
        ∀ v, e.symm v = ASDAdjoint.deckUnitaryAction ν ell (-k) v := by
  let M := fun j : ℤ =>
    (deckGauge ell (ASDAdjoint.deckCircle ν j) : Matrix (Fin 2) (Fin 2) ℂ)
  let L : ℤ → SU2Model →L[ℂ] SU2Model := fun j => LinearMap.toContinuousLinearMap
    { toFun := ASDAdjoint.deckUnitaryAction ν ell j
      map_add' := fun v w => by
        ext i
        change (∑ l : Fin 2, M j i l * (v l + w l)) =
          (∑ l : Fin 2, M j i l * v l) + (∑ l : Fin 2, M j i l * w l)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        change (∑ l : Fin 2, M j i l * (c * v l)) = c * ∑ l : Fin 2, M j i l * v l
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring }
  have hNeg (j : ℤ) : ASDAdjoint.deckCircle ν (-j) = (ASDAdjoint.deckCircle ν j)⁻¹ := by
    unfold ASDAdjoint.deckCircle
    rw [← Circle.exp_neg]
    congr 1
    simp [Int.cast_neg] <;> ring
  have hMatrix (j : ℤ) : M j * M (-j) = 1 := by
    change ((deckGauge ell (ASDAdjoint.deckCircle ν j) *
      deckGauge ell (ASDAdjoint.deckCircle ν (-j)) : _ ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [hNeg, ← deckGauge_mul, mul_inv_cancel, deckGauge_one]
    rfl
  have hLeft (j : ℤ) (v : SU2Model) : L j (L (-j) v) = v := by
    change WithLp.toLp 2 ((M j) *ᵥ ((M (-j)) *ᵥ (fun i => v i))) = v
    rw [Matrix.mulVec_mulVec, hMatrix, Matrix.one_mulVec]
  let e := ContinuousLinearEquiv.equivOfInverse (L k) (L (-k))
    (fun v => by simpa only [neg_neg] using hLeft (-k) v) (hLeft k)
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩

/-- The approximant's full-axis lift keeps exactly the original deck action. -/
private theorem originalSmoothAdjointExponentiates_inItsOriginalOrbifoldChart
    {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (C : ASDAdjoint.OrbifoldChart E ν angle)
    (ξ : ASDAdjoint.Section E) (u : ASDConfiguration.SmoothGauge E)
    (hξ : ASDAdjoint.OrbifoldSmoothInChart E C ξ)
    (hVal : ∀ q, (u.map q).toContinuousLinearMap =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (ξ q))) :
    ASDWeightedGauge.OrbifoldSmoothGaugeInChart E C u := by
  let R := SU2Model →L[ℂ] SU2Model
  letI : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  obtain ⟨f,hf,hLift,hDeck⟩ := hξ
  let inc := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let F := fun z => NormedSpace.exp (inc (f z))
  have hExp : ContDiff ℝ ∞ (NormedSpace.exp : R → R) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp univ from fun x _ => NormedSpace.exp_analytic x).contDiff
  refine ⟨F,hExp.comp_contDiffOn (inc.contDiff.comp_contDiffOn hf),?_,?_,?_⟩
  · intro z v
    let U := (C.unitaryFrame z).toContinuousLinearEquiv
    have hConj : inc (f z.val) = U.conjContinuousAlgEquiv
        (ASDAdjoint.AdjointFiber.toEnd _ (ξ (ASDAdjoint.coverPoint ν C.chart z))) := by
      rw [hLift]
      exact C.frame_conjugation z _
    let W := E.Fiber (ASDAdjoint.coverPoint ν C.chart z)
    letI : NormedAlgebra ℚ (W →L[ℂ] W) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hMap := originalOperatorExponential_conj U
      (ASDAdjoint.AdjointFiber.toEnd _ (ξ (ASDAdjoint.coverPoint ν C.chart z)))
    change NormedSpace.exp (inc (f z.val)) v = _
    rw [hConj,← hMap,← hVal]
    rfl
  · intro z _ v w
    let basis := EuclideanSpace.basisFun (Fin 2) ℂ
    have hDet (v w : SU2Model) : basis.toBasis.det ![v,w] = v 0*w 1-v 1*w 0 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, basis, EuclideanSpace.basisFun_repr, mul_comm]
    have h := actualAdjointExponential_preservesRankTwo basis (f z) basis.toBasis.det
    refine ⟨h.1 v w,?_⟩
    have hd := h.2 ![v,w]
    change basis.toBasis.det ![F z v,F z w] = basis.toBasis.det ![v,w] at hd
    simpa only [hDet] using hd
  · intro k z hz v
    obtain ⟨e,he,heInv⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell k
    have hConj : inc (f (ASDAdjoint.deckCoordinates ν k z)) =
        e.conjContinuousAlgEquiv (inc (f z)) := by
      rw [hDeck k z hz]
      apply ContinuousLinearMap.ext
      intro w
      simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, he, heInv]
      exact C.isotropy_actual k (f z) w
    change NormedSpace.exp (inc (f (ASDAdjoint.deckCoordinates ν k z))) v =
      ASDAdjoint.deckUnitaryAction ν C.ell k (NormedSpace.exp (inc (f z))
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v))
    rw [hConj,← originalOperatorExponential_conj e (inc (f z))]
    simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, he, heInv]

/-- On every globally smooth adjoint test, the actual induced connection
of `Aref+a` has precisely the original commutator difference. -/
private theorem originalNativeAdjoint_difference_on_smoothSection :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Aref := S.reference.val.val;
  ∀ (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E S.adjoint (ASDAdjoint.addToConnection E Aref a))
      (ξ : ASDAdjoint.Section E),
    ASDAdjoint.SmoothSection E S.adjoint ξ →
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      let B := ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v));
      let T := ASDAdjoint.AdjointFiber.toEnd _ (ξ q);
      ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ q v) -
        ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val ξ q v) = B.comp T - T.comp B := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  intro a DA ξ hξ q v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
  rw [← hsw]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
  rw [DA.property.2 ξ s hξ hs q v, S.nativeAdjoint.property.2 ξ s hξ hs q v]
  simp only [ASDAdjoint.derivativeAction, ASDAdjoint.addToConnection_apply, map_add]
  abel

end OriginalSmoothGaugeExponential

section OriginalFirstCovariantExponential

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The commutator term in the original connection commutes with the
Fréchet derivative of the same operator exponential. -/
private theorem originalOperatorExponential_deriv_commutator (Γ A : R) :
    fderiv ℝ (NormedSpace.exp : R → R) A (Γ*A - A*Γ) =
      Γ*NormedSpace.exp A - NormedSpace.exp A*Γ := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let P := fun t : ℝ => NormedSpace.exp (t • Γ)
  let N := fun t : ℝ => NormedSpace.exp (t • (-Γ))
  let C := fun B : R => fun t : ℝ => P t * B * N t
  have hPN (t : ℝ) : P t * N t = 1 := by
    dsimp only [P,N]
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • Γ)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hNP (t : ℝ) : N t * P t = 1 := by
    dsimp only [P,N]
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • Γ)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hC (B : R) : HasDerivAt (C B) (Γ*B - B*Γ) 0 := by
    have hP : HasDerivAt P Γ 0 := by
      simpa only [P, zero_smul, NormedSpace.exp_zero, mul_one] using
        (hasDerivAt_exp_smul_const' Γ (0 : ℝ))
    have hN : HasDerivAt N (-Γ) 0 := by
      simpa only [N, zero_smul, NormedSpace.exp_zero, mul_one] using
        (hasDerivAt_exp_smul_const' (-Γ) (0 : ℝ))
    have hfn : C B = (fun y => P y * B) * N := rfl
    rw [hfn]
    simpa only [P, N, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
      mul_neg, sub_eq_add_neg] using (hP.mul_const B).mul hN
  have hSame (t : ℝ) : NormedSpace.exp (C A t) = C (NormedSpace.exp A) t := by
    have hh : SemiconjBy (P t) A (C A t) := by
      change P t * A = (P t * A * N t) * P t
      rw [mul_assoc (P t * A), hNP, mul_one]
    have he := hh.exp_right
    change P t * NormedSpace.exp A = NormedSpace.exp (C A t) * P t at he
    calc
      _ = (NormedSpace.exp (C A t) * P t) * N t := by rw [mul_assoc, hPN, mul_one]
      _ = _ := by rw [← he]
  have hCA : C A 0 = A := by simp [C,P,N,NormedSpace.exp_zero]
  have hExp := (NormedSpace.exp_analytic (𝕂 := ℝ) A).differentiableAt.hasFDerivAt
  have hExpAt : HasFDerivAt (NormedSpace.exp : R → R)
      (fderiv ℝ (NormedSpace.exp : R → R) A) (C A 0) := by
    rw [hCA]
    exact hExp
  have hComp := hExpAt.comp_hasDerivAt 0 (hC A)
  change HasDerivAt (fun t : ℝ => NormedSpace.exp (C A t))
    (fderiv ℝ (NormedSpace.exp : R → R) A (Γ*A - A*Γ)) 0 at hComp
  have hTarget := (hC (NormedSpace.exp A)).congr_of_eventuallyEq
    (Eventually.of_forall hSame)
  exact hComp.unique hTarget

/-- The directional native derivative is ordinary coefficient derivative
plus the same reference commutator, so it transports through the exp map. -/
private theorem originalOperatorExponential_referenceFirstJet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : R) (a : V → R) (x v : V) (ha : DifferentiableAt ℝ a x) :
    fderiv ℝ (fun y => NormedSpace.exp (a y)) x v +
      (Γ*NormedSpace.exp (a x) - NormedSpace.exp (a x)*Γ) =
    fderiv ℝ (NormedSpace.exp : R → R) (a x)
      (fderiv ℝ a x v + (Γ*a x - a x*Γ)) := by
  have hExp := (NormedSpace.exp_analytic (𝕂 := ℝ) (a x)).differentiableAt.hasFDerivAt
  have hComp := hExp.comp x ha.hasFDerivAt
  have hd : fderiv ℝ (fun y => NormedSpace.exp (a y)) x = _ := hComp.fderiv
  rw [hd, ContinuousLinearMap.comp_apply, map_add,
    originalOperatorExponential_deriv_commutator Γ (a x)]

/-- Small unitary coefficients, in particular either physical end limit near
identity, have a unique local skew logarithm for the same exponential. -/
private theorem originalSmallOperatorExponential_hasUniqueSkewLog
    [StarRing R] [NormedStarGroup R] :
    ∃ r > (0 : ℝ), ∃ O : Set R, IsOpen O ∧ (1 : R) ∈ O ∧
      Set.InjOn (NormedSpace.exp : R → R) (Metric.ball 0 r) ∧
      ∀ u ∈ O, u ∈ unitary R →
        ∃! ξ : R, ξ ∈ Metric.ball 0 r ∧ NormedSpace.exp ξ = u ∧ star ξ = -ξ := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let I := ContinuousLinearEquiv.refl ℝ R
  have hStrict : HasStrictFDerivAt (NormedSpace.exp : R → R)
      I.toContinuousLinearMap 0 := hasStrictFDerivAt_exp_zero
  let e := hStrict.toOpenPartialHomeomorph NormedSpace.exp
  have he₀ : (0 : R) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he₀)
  let O := e '' Metric.ball (0 : R) r
  have hOp : IsOpen O := e.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hMem : (1 : R) ∈ O := by
    refine ⟨0,Metric.mem_ball_self hr,?_⟩
    exact NormedSpace.exp_zero
  have hInj : Set.InjOn (NormedSpace.exp : R → R) (Metric.ball 0 r) := by
    intro a ha b hb hab
    exact e.injOn (hball ha) (hball hb) hab
  refine ⟨r,hr,O,hOp,hMem,hInj,?_⟩
  intro u hu0 hu
  obtain ⟨ξ,hξ,rfl⟩ := hu0
  change NormedSpace.exp ξ ∈ unitary R at hu
  have hx : ‖ξ‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hξ
  have hStar : star ξ ∈ Metric.ball (0 : R) r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_star] using hx
  have hNeg : -ξ ∈ Metric.ball (0 : R) r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
  have hMul : NormedSpace.exp ξ * NormedSpace.exp (-ξ) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl ξ).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hExp : NormedSpace.exp (star ξ) = NormedSpace.exp (-ξ) := by
    rw [← NormedSpace.star_exp]
    calc
      _ = star (NormedSpace.exp ξ) * (NormedSpace.exp ξ * NormedSpace.exp (-ξ)) := by
        rw [hMul, mul_one]
      _ = _ := by rw [← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]
  refine ⟨ξ,⟨hξ,rfl,hInj hStar hNeg hExp⟩,?_⟩
  intro x hx'
  exact hInj hx'.1 hξ hx'.2.1

end OriginalFirstCovariantExponential

run_cmd Lean.logInfo "B1527:STRICT_SPLIT_WEIGHTED_CORE_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
