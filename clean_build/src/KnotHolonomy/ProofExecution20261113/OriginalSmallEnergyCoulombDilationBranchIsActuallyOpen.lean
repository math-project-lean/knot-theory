import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckActionFixesItsActualLocalCoulombZero
import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCompositionHasItsActualParameterDerivative
import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombResidualKeepsItsActualDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeRetainsTheSuppliedPhysicalExponential
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeIncrementKeepsItsActualExponentialAndDeckRead
import KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeTransformCommutesWithItsActualDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalCoulombVariationUsesItsActualSignedNeumannInverse

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open scoped KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
open scoped KnotHolonomy.ProofExecution20261113.OriginalRoughPhysicalGaugeHasItsActualDifferential
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 240000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Jet weakJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (FirstJet)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (Value TraceJet SameTraceGraph derivative)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Radius)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd bracket)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (DilationWitness branchRadii GaugeJet)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualSmallEnergyCoulombBranchIsOpen : Prop :=
  ∀ (Γ : Type u) [Finite Γ] (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (X : Submodule ℝ (FirstJet V)) (tr : X →L[ℝ] Lp V 3 σ)
    (W : Submodule ℝ (Jet V)) (avg : W →L[ℝ] V)
    (Y : Submodule ℝ GaugeJet) [CompleteSpace Y],
    actualTraceGraph X tr →
    (W : Set (Jet V)) = {a | weakJet a} →
    (Y : Set GaugeJet) = {a | weakJet a} →
    (∀ w : W, avg w = (μ Set.univ).toReal⁻¹ • (∫ x : E4, w.val.1 x ∂μ)) →
    let W₀ := LinearMap.ker avg.toLinearMap
    ∀ [CompleteSpace W₀] (grad : W₀ →L[ℝ] (Fin 4 → X)),
      (∀ (w : W₀) i, (grad w i).val = (w.val.val.2.1 i, w.val.val.2.2 i)) →
      ∀ (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr] (defect : (Value × Tr) →L[ℝ] V),
        let Z := LinearMap.ker defect.toLinearMap
        ∀ (G : MetricField) (R : ℝ → (Fin 4 → X) →L[ℝ] Z),
          SameTraceGraph Tr →
          (∀ y : Value × Tr, defect y =
            (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) →
          (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ResidualRows X tr Tr defect G R →
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
            ∀ s ∈ Icc (0 : ℝ) 1, |s-r| < δ → ∀ a : Fin 4 → X, ‖R s a - R r a‖ ≤ ε * ‖a‖) →
          (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (rot γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
              rotationEntry (rot γ) i a * G x a b * rotationEntry (rot γ) j b) →
          ∀ (A : Fin 4 → E4 → V), (∀ i, ContDiff ℝ ∞ (A i)) →
            (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i : Fin 4, A i x =
              ∑ j : Fin 4, rotationEntry (rot γ) j i • actualAd (τ γ)⁻¹ (A j (rot γ x))) →
            ∀ δ : ℝ, 0 < δ →
            (∀ (t : Radius) (b : DilationWitness rot τ Y R A δ t), ‖b.critical‖ < δ) →
            (∀ (t : Radius) (b : DilationWitness rot τ Y R A δ t),
              let Gₜ : MetricField := fun x => G ((t : ℝ) • x)
              ∃ (c : Fin 4 → Lp V 4 μ) (L : W₀ →L[ℝ] Z) (K : Z →L[ℝ] W₀),
                (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x =>
                  ∑ j : Fin 4, Gₜ x i j • (b.physical j).val.1 x) ∧
                L.comp K = ContinuousLinearMap.id ℝ Z ∧ K.comp L = ContinuousLinearMap.id ℝ W₀ ∧
                ∀ w : W₀,
                  ((fun x : E4 => (L w).val.1 x) =ᵐ[μ] fun x =>
                    (∑ i : Fin 4, ∑ j : Fin 4,
                      (derivative (fun y : E4 => Gₜ y i j) i x • w.val.val.2.1 j x +
                        Gₜ x i j • w.val.val.2.2 j i x)) +
                      ∑ i : Fin 4, bracket (c i x) (w.val.val.2.1 i x)) ∧
                  ((fun θ : Sphere => (L w).val.2.val.1 θ) =ᵐ[σ] fun θ =>
                    -(∑ i : Fin 4, ∑ j : Fin 4,
                      ((θ : E4) i * Gₜ (θ : E4) i j) • tr (grad w j) θ))) →
            IsOpen (branchRadii rot τ Y R A δ)


open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (firstRows)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (actualGaugeRows matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalWeakGaugeCompositionPreservesItsActualRows
  (RealizesGaugeAction the_same_successive_weak_gauges_keep_their_actual_composition)
open OriginalRoughPhysicalGaugeHasItsActualDifferential (RoughGaugeOperations transform)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (the_same_actual_second_weak_graph_is_closed_and_complete)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets
  (the_same_orthogonal_pullback_acts_on_its_actual_first_and_second_weak_graphs)
open OriginalPhysicalGaugeIncrementKeepsItsActualExponentialAndDeckRead
  (the_same_actual_physical_exponential_is_its_literal_series_and_has_its_deck_read)
open OriginalRoughGaugeRetainsTheSuppliedPhysicalExponential
  (the_same_rough_gauge_retains_its_supplied_physical_exponential)
open OriginalRoughGaugeTransformCommutesWithItsActualDeckAction
  (the_same_rough_gauge_transform_commutes_with_its_actual_deck_action)
open OriginalSignedCoulombResidualKeepsItsActualDeckAction
  (the_same_signed_coulomb_residual_commutes_with_its_actual_deck_pullback)
open OriginalSignedCoulombCompositionHasItsActualParameterDerivative
  (the_same_signed_residual_composition_has_its_parameter_derivative_and_local_zero)
open OriginalFiniteDeckActionFixesItsActualLocalCoulombZero
  (the_same_finite_deck_action_fixes_its_actual_local_coulomb_zero)
open OriginalCoulombVariationUsesItsActualSignedNeumannInverse
  (the_same_signed_rough_derivative_uses_its_actual_neumann_inverse)
open OriginalSmoothDilationEntersItsActualFirstGraphContinuously
  (the_same_smooth_dilation_enters_its_actual_first_graph_continuously
   the_same_actual_first_graph_has_its_continuous_critical_reads)

open private first_graph_value_unique from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeCompositionPreservesItsActualRows
open private actual_trace_domain_is_first_rows from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombBracketHasItsActualTraceAndLinearizedRows

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev MeanZero {W : Submodule ℝ (Jet V)} (avg : W →L[ℝ] V) :=
  LinearMap.ker avg.toLinearMap

private abbrev Compatible {Tr : Submodule ℝ TraceJet} (defect : (Value × Tr) →L[ℝ] V) :=
  LinearMap.ker defect.toLinearMap

local instance (priority := 1100) : NormedSpace ℝ TraceJet := Prod.normedSpace

local instance (priority := 1100) (Tr : Submodule ℝ TraceJet) : NormedSpace ℝ Tr where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

local instance (priority := 1100) (Tr : Submodule ℝ TraceJet) : NormedSpace ℝ (Value × Tr) :=
  Prod.normedSpace

local instance (priority := 1100) {Tr : Submodule ℝ TraceJet}
    (defect : (Value × Tr) →L[ℝ] V) : NormedSpace ℝ (Compatible defect) where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

private theorem radius_operator_neighborhood
    {E F : Type*} [Norm E] [Norm F] [Sub F] (R : ℝ → E → F)
    (hR : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, |s-r| < δ → ∀ a : E, ‖R s a - R r a‖ ≤ ε * ‖a‖) :
    ∀ p : Radius, ∀ ε > (0 : ℝ), ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ a : E,
      ‖R q.val a - R p.val a‖ ≤ ε * ‖a‖ := by
  intro p ε hε
  obtain ⟨δ, hδ, hBound⟩ := hR p.val p.property ε hε
  let U : Set Radius := {q | |q.val - p.val| < δ}
  have hOpen : IsOpen U :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
  have hMem : p ∈ U := by
    change |p.val - p.val| < δ
    simpa only [sub_self, abs_zero] using hδ
  exact ⟨U, hOpen.mem_nhds hMem, fun q hq a => hBound q.val q.property hq a⟩

private theorem matrix_jet_value_ext (Y : Submodule ℝ GaugeJet)
    (hY : (Y : Set GaugeJet) = {a | weakJet a}) {a b : Y}
    (h : (fun x : E4 => a.val.1 x) =ᵐ[μ] fun x => b.val.1 x) : a = b := by
  obtain ⟨Y', hY', _, _, hExt, _, _⟩ :=
    the_same_actual_second_weak_graph_is_closed_and_complete Matrix2
  have hEqual : Y' = Y := SetLike.coe_injective (hY'.trans hY.symm)
  subst Y'
  exact hExt a b (Lp.ext h)

set_option backward.isDefEq.respectTransparency true in
private theorem mean_zero_rotation_generic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : Submodule ℝ (FirstJet E)) (W : Submodule ℝ (Jet E)) (avg : W →L[ℝ] E)
    (hX : (X : Set (FirstJet E)) = {a | firstRows a})
    (hW : (W : Set (Jet E)) = {a | weakJet a})
    (hAvg : ∀ w : W, avg w = (μ univ).toReal⁻¹ • (∫ x : E4, w.val.1 x ∂μ))
    (O : E4 ≃ₗᵢ[ℝ] E4) (C : E →L[ℝ] E) :
    ∃ S : LinearMap.ker avg.toLinearMap →L[ℝ] LinearMap.ker avg.toLinearMap,
      ∀ w : LinearMap.ker avg.toLinearMap,
        (fun x : E4 => (S w).val.val.1 x) =ᵐ[μ] fun x => C (w.val.val.1 (O x)) := by
  have hAction := the_same_orthogonal_pullback_acts_on_its_actual_first_and_second_weak_graphs
    E X W hX hW O C
  obtain ⟨_, P, _, hP, hKer⟩ := hAction
  obtain ⟨S, hS⟩ := hKer avg hAvg
  refine ⟨S, fun w => ?_⟩
  have hv := hP w.val
  rw [← hS w] at hv
  exact hv.1

private theorem gauge_on_smooth_dilation
    {X : Submodule ℝ (FirstJet V)} {Y : Submodule ℝ GaugeJet}
    (act : (Fin 4 → X) → Y → Fin 4 → X) (hAct : RealizesGaugeAction Y X act)
    (A : Fin 4 → E4 → V) (r : Radius) (raw : Fin 4 → X)
    (hRaw : ∀ i, ((fun x : E4 => (raw i).val.1 x) =ᵐ[μ] dilatedConnection r A i) ∧
      ∀ k, (fun x : E4 => (raw i).val.2 k x) =ᵐ[μ] direction (dilatedConnection r A i) k)
    (v : Y) (U : E4 → SU2) (hU : (fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) :
    ∀ᵐ x ∂μ, actualGaugeRows (U x)
      (fun i => dilatedConnection r A i x) (fun k i => direction (dilatedConnection r A i) k x)
      (fun i => v.val.2.1 i x) (fun k i => v.val.2.2 i k x)
      (fun i => (act raw v i).val.1 x) (fun k i => (act raw v i).val.2 k x) := by
  have hV : ∀ᵐ x ∂μ, ∀ i, (raw i).val.1 x = dilatedConnection r A i x :=
    eventually_all.2 (fun i => (hRaw i).1)
  have hJ : ∀ᵐ x ∂μ, ∀ i k, (raw i).val.2 k x = direction (dilatedConnection r A i) k x :=
    eventually_all.2 (fun i => eventually_all.2 (hRaw i).2)
  filter_upwards [hAct v U hU raw, hV, hJ] with x hx hv hj
  have hVal : (fun i => (raw i).val.1 x) = fun i => dilatedConnection r A i x := funext hv
  have hJet : (fun k i => (raw i).val.2 k x) = fun k i => direction (dilatedConnection r A i) k x :=
    funext (fun k => funext (fun i => hj i k))
  rwa [hVal, hJet] at hx

private theorem gauge_value_matches_stored
    {X : Submodule ℝ (FirstJet V)} {tr : X →L[ℝ] Lp V 3 σ} (hX : actualTraceGraph X tr)
    (a b : Fin 4 → X) {U : E4 → SU2}
    {A : E4 → Fin 4 → V} {J : E4 → Fin 4 → Fin 4 → V}
    {P : E4 → Fin 4 → Matrix2} {K : E4 → Fin 4 → Fin 4 → Matrix2}
    (ha : ∀ᵐ x ∂μ, actualGaugeRows (U x) (A x) (J x) (P x) (K x)
      (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x))
    (hb : ∀ᵐ x ∂μ, actualGaugeRows (U x) (A x) (J x) (P x) (K x)
      (fun i => (b i).val.1 x) (fun k i => (b i).val.2 k x)) : a = b := by
  funext i
  apply first_graph_value_unique hX
  apply Lp.ext
  filter_upwards [ha, hb] with x h₁ h₂
  exact the_original_adjoint_rows_read_the_same_unitary_matrix.1 ((h₁.2.1 i).trans (h₂.2.1 i).symm)

private theorem conjugate_inverse_cancels {D : Type*} [Group D] (τ z : D) :
    τ⁻¹ * (τ * z * τ⁻¹) * (τ⁻¹)⁻¹ = z := by group

private theorem recover_forward_conjugation {D : Type*} [Group D] (τ v w : D)
    (h : v = τ⁻¹ * w * (τ⁻¹)⁻¹) : w = τ * v * τ⁻¹ := by
  rw [h]
  group

private theorem product_conjugation {D : Type*} [Group D] (τ v w : D) :
    (τ * v * τ⁻¹) * (τ * w * τ⁻¹) = τ * (v * w) * τ⁻¹ := by group

private theorem smooth_on_subspace {E F H Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (act : E → Y → E) (expG : F → Y) (inc : H →L[ℝ] F)
    (hAct : ContDiff ℝ ∞ (fun p : E × F => act p.1 (expG p.2))) :
    ContDiff ℝ ∞ (fun p : E × H => act p.1 (expG (inc p.2))) := by
  let j : E × H →L[ℝ] E × F := (ContinuousLinearMap.id ℝ E).prodMap inc
  have hj : ContDiff ℝ ∞ (fun p : E × H => (p.1, inc p.2)) := j.contDiff
  exact hAct.comp hj

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 6200000 in
theorem the_same_small_energy_coulomb_dilation_branch_is_actually_open :
    ExpectedActualSmallEnergyCoulombBranchIsOpen.{u} := by
  classical
  intro Γ hΓ rot τ X tr W avg Y hYComplete hX hW hY hAvg W₀ hWComplete grad hGrad
    Tr hTrComplete defect Z G R hTr hDefect hG hRows hOp hMetric A hA hConnection
    δ hδ hStrict hNeumann

  obtain ⟨raw, hRawContinuous, _, hRawRead⟩ :=
    the_same_smooth_dilation_enters_its_actual_first_graph_continuously X tr hX A hA
  obtain ⟨E₄, _, _, _, hE₄⟩ := the_same_actual_first_graph_has_its_continuous_critical_reads X tr hX
  have hE₄Continuous : Continuous (fun a : X => E₄ a) := by
    rcases E₄ with ⟨_, hContinuous⟩
    exact hContinuous
  let critical (a : Fin 4 → X) (i : Fin 4) : Lp V 4 μ := E₄ (a i)
  have hCriticalContinuous : Continuous critical := by
    refine continuous_pi ?_
    intro i
    change Continuous (fun a : Fin 4 → X => E₄ (a i))
    have hCoordinate : Continuous (fun a : Fin 4 → X => a i) := continuous_apply i
    exact Continuous.comp hE₄Continuous hCoordinate
  have hCritical (a : Fin 4 → X) (i : Fin 4) :
      (fun x : E4 => critical a i x) =ᵐ[μ] fun x => (a i).val.1 x :=
    (hE₄ (a i)).2.2.1
  obtain ⟨I, expG, U, hExponential, hDeckExp⟩ :=
    the_same_actual_physical_exponential_is_its_literal_series_and_has_its_deck_read W Y hW hY
  have hAll := the_same_rough_gauge_retains_its_supplied_physical_exponential W Y X tr hW hY hX
    I expG U hExponential.1 hExponential.2.1 hExponential.2.2.1 hExponential.2.2.2.1
    (fun ξ => (hExponential.2.2.2.2 ξ).2.1)
  obtain ⟨M, B, hActSmooth, hReal, hExpActSmooth, _, hAtZero⟩ := hAll
  let hU := hExponential.2.2.2.2
  let act : (Fin 4 → X) → Y → Fin 4 → X := transform B
  let inc : W₀ →L[ℝ] W := W₀.subtypeL
  let T : (Fin 4 → X) × W₀ → Fin 4 → X := fun p => act p.1 (expG (inc p.2))
  have hFullAction : ContDiff ℝ ∞ (fun p : (Fin 4 → X) × W => act p.1 (expG p.2)) :=
    hExpActSmooth
  have hRestrictedAction :=
    smooth_on_subspace (E := Fin 4 → X) (F := W) (H := W₀) (Y := Y) act expG inc hFullAction
  have hT : ContDiff ℝ ∞ T := hRestrictedAction
  choose S hS using fun γ : Γ =>
    mean_zero_rotation_generic X W avg (actual_trace_domain_is_first_rows X tr hX)
      hW hAvg (rot γ) (actualAd ((τ γ)⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap
  choose P Q hPQ using fun γ : Γ =>
    the_same_rough_gauge_transform_commutes_with_its_actual_deck_action Y X tr hY hX
      (rot γ) ((τ γ)⁻¹)
  choose out hOut using fun γ : Γ =>
    the_same_signed_coulomb_residual_commutes_with_its_actual_deck_pullback X tr Tr defect G R
      hX hTr hDefect hG hRows (rot γ) (actualAd ((τ γ)⁻¹)) (hMetric γ)
  have hExpDeck (γ : Γ) (w : W₀) :
      (fun x : E4 => U (inc (S γ w)) x) =ᵐ[μ] fun x =>
        (τ γ)⁻¹ * U (inc w) (rot γ x) * ((τ γ)⁻¹)⁻¹ :=
    hDeckExp (inc w) (inc (S γ w)) (rot γ) ((τ γ)⁻¹) (hS γ w)
  have hMatrixDeck (γ : Γ) (w : W₀) : expG (inc (S γ w)) = Q γ (expG (inc w)) := by
    apply matrix_jet_value_ext Y hY
    have hR := ((hPQ γ).2.2.1 (expG (inc w)) (U (inc w)) (hU (inc w)).2.1).1
    have hE := (hExpDeck γ w).mono (fun _ hx => congrArg (fun a : SU2 => (a : Matrix2)) hx)
    exact ((hU (inc (S γ w))).2.1.trans hE).trans hR.symm
  obtain ⟨mul, _, _, _, _, hMul⟩ := the_same_successive_weak_gauges_keep_their_actual_composition Y hY
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨b⟩ : Nonempty (DilationWitness rot τ Y R A δ t) := ht
  let base (p : Radius) : Fin 4 → X := act (raw p.val) b.gaugeJet
  have hActionContinuous : Continuous (fun p : (Fin 4 → X) × Y => act p.1 p.2) :=
    hActSmooth.continuous
  have hRawAt : Continuous (fun p : Radius => raw p.val) :=
    hRawContinuous.comp continuous_subtype_val
  have hBaseInputs : Continuous (fun p : Radius => (raw p.val, b.gaugeJet)) :=
    hRawAt.prodMk continuous_const
  have hBaseContinuous := Continuous.comp hActionContinuous hBaseInputs
  have hBaseRead := gauge_on_smooth_dilation act hReal A t (raw t.val) (hRawRead t.val)
    b.gaugeJet b.gauge b.gaugeRead
  have hBase : base t = b.physical :=
    gauge_value_matches_stored hX (base t) b.physical hBaseRead b.physicalRead
  have hBaseFixed (γ : Γ) (p : Radius) : P γ (base p) = base p := by
    have hRawFixed := (hPQ γ).2.1 A p (raw p.val) (hConnection γ)
      (fun i => (hRawRead p.val i).1)
    have hConjugated : (fun x : E4 => (τ γ)⁻¹ * b.gauge (rot γ x) * ((τ γ)⁻¹)⁻¹) =ᵐ[μ] b.gauge := by
      filter_upwards [b.deckRead γ] with x hx
      rw [hx]
      exact conjugate_inverse_cancels (τ γ) (b.gauge x)
    have hGaugeFixed := ((hPQ γ).2.2.1 b.gaugeJet b.gauge b.gaugeRead).2 hConjugated
    have hAction := (hPQ γ).2.2.2 act hReal (raw p.val) b.gaugeJet b.gauge b.gaugeRead
    rw [hRawFixed, hGaugeFixed] at hAction
    exact hAction.symm
  let F (p : Radius) (w : W₀) : Z := R p.val (T (base p, w))
  let D (p : Radius) (w : W₀) : W₀ →L[ℝ] Z :=
    (R p.val).comp ((fderiv ℝ T (base p, w)).comp (ContinuousLinearMap.inr ℝ (Fin 4 → X) (W₀)))
  have hNeighborhood := radius_operator_neighborhood (E := Fin 4 → X) (F := Z)
    (fun r a => R r a) hOp
  let zNorm : NormedSpace ℝ Z :=
    { norm_smul_le := fun c x => by
        change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
        exact norm_smul_le c x.val }
  let op (p : Radius) : (Fin 4 → X) →L[ℝ] Z := R p.val
  have hBaseCont : Continuous base := hBaseContinuous
  have hPartial := @the_same_signed_residual_composition_has_its_parameter_derivative_and_local_zero
    Radius inferInstance W₀ inferInstance inferInstance hWComplete (Fin 4 → X)
    inferInstance inferInstance Z inferInstance zNorm op base T hNeighborhood hBaseCont hT
  obtain ⟨hF, hD, hDerivative, _⟩ := hPartial
  have hEquivariant (γ : Γ) (p : Radius) (w : W₀) : F p (S γ w) = out γ (F p w) := by
    have hActEq := (hPQ γ).2.2.2 act hReal (base p) (expG (inc w)) (U (inc w)) (hU (inc w)).2.1
    rw [hBaseFixed γ p] at hActEq
    have hTDeck : T (base p, S γ w) = P γ (T (base p, w)) := by
      change act (base p) (expG (inc (S γ w))) = _
      rw [hMatrixDeck γ w]
      exact hActEq
    change R p.val (T (base p, S γ w)) = _
    rw [hTDeck]
    exact (hOut γ).2 p.val p.property (T (base p, w)) (P γ (T (base p, w)))
      ((hPQ γ).1 (T (base p, w)))
  obtain ⟨hAtZeroBase, H, hH, hHRows⟩ := hAtZero b.physical
  have hIncZero : inc (0 : W₀) = 0 := map_zero inc
  have hTZero : T (base t, 0) = b.physical :=
    (congrArg₂ act hBase (congrArg expG hIncZero)).trans hAtZeroBase
  have hFZero : F t 0 = 0 := (congrArg (R t.val) hTZero).trans b.residualZero
  let H₀ : W₀ →L[ℝ] (Fin 4 → X) := H.comp inc
  have hBefore : HasFDerivAt (fun ξ : W => act b.physical (expG ξ)) H (inc 0) := by
    rw [hIncZero]
    exact hH
  have hIncDerivative :=
    @ContinuousLinearMap.hasFDerivAt ℝ inferInstance W₀ W₀.addCommGroup W₀.module
      instTopologicalSpaceSubtype W W.addCommGroup W.module instTopologicalSpaceSubtype inc (0 : W₀)
  have hComposed := HasFDerivAt.comp (0 : W₀) hBefore hIncDerivative
  have hSliceAtPhysical : HasFDerivAt
      (fun w : W₀ => act b.physical (expG (inc w))) H₀ 0 := hComposed
  have hSliceRead : (fun w : W₀ => T (base t, w)) =
      (fun w : W₀ => act b.physical (expG (inc w))) :=
    funext (fun w => congrArg (fun a => act a (expG (inc w))) hBase)
  have hSlice : HasFDerivAt (fun w : W₀ => T (base t, w)) H₀ 0 :=
    Eq.mpr (congrArg (fun f : W₀ → Fin 4 → X => HasFDerivAt f H₀ 0) hSliceRead)
      hSliceAtPhysical
  have hResidualDerivative :=
    @ContinuousLinearMap.hasFDerivAt ℝ inferInstance (Fin 4 → X) inferInstance inferInstance
      inferInstance Z Z.addCommGroup Z.module instTopologicalSpaceSubtype (R t.val) (T (base t, 0))
  have hFromTransform :=
    @HasFDerivAt.comp ℝ inferInstance W₀ inferInstance inferInstance (Fin 4 → X)
      inferInstance inferInstance Z inferInstance zNorm (fun w : W₀ => T (base t, w)) H₀
      (0 : W₀) (fun a : Fin 4 → X => R t.val a) (R t.val) hResidualDerivative hSlice
  have hFromPhysical : HasFDerivAt (F t) ((R t.val).comp H₀) 0 := hFromTransform
  have hAtCenter : HasFDerivAt (F t) (D t 0) 0 := hDerivative t 0
  have hDZero : D t 0 = (R t.val).comp H₀ := hAtCenter.unique hFromPhysical
  obtain ⟨c, L, K, hC, hLeft, hRight, hL⟩ := hNeumann t b
  obtain ⟨_, hDLeft, hDRight⟩ :=
    the_same_signed_rough_derivative_uses_its_actual_neumann_inverse X tr W avg hX hW Tr defect G R
      hTr hRows t.val t.property b.physical grad H₀ c L K b.residualZero hC hGrad
      (fun w i => hHRows (inc w) i) hL hLeft hRight
  have hKRight : (D t 0).comp K = ContinuousLinearMap.id ℝ Z :=
    (congrArg (fun J : W₀ →L[ℝ] Z => J.comp K) hDZero).trans hDLeft
  have hKLeft : K.comp (D t 0) = ContinuousLinearMap.id ℝ W₀ :=
    (congrArg (fun J : W₀ →L[ℝ] Z => K.comp J) hDZero).trans hDRight
  have hLocal := @the_same_finite_deck_action_fixes_its_actual_local_coulomb_zero
    Radius inferInstance W₀ inferInstance inferInstance hWComplete Z inferInstance zNorm Γ hΓ
    S (fun γ => (out γ).toContinuousLinearEquiv.toContinuousLinearMap) F D
    hF hD hDerivative hEquivariant t K 1 hFZero hKRight hKLeft zero_lt_one
  obtain ⟨U₀, _, hU₀, ht₀, _, _, s, hSContinuous, hCenter, _, hZero, _, _, hFixed⟩ := hLocal
  let physical (p : U₀) : Fin 4 → X := T (base (p : Radius), s p)
  have hLiftedBase : Continuous (fun p : U₀ => base (p : Radius)) :=
    hBaseContinuous.comp continuous_subtype_val
  have hPhysicalInputs : Continuous (fun p : U₀ => (base (p : Radius), s p)) :=
    hLiftedBase.prodMk hSContinuous
  have hTContinuous : Continuous T := hT.continuous
  have hPhysicalContinuous := Continuous.comp hTContinuous hPhysicalInputs
  let good : Set U₀ := {p | ‖critical (physical p)‖ < δ}
  have hNorm : Continuous (fun p : U₀ => ‖critical (physical p)‖) :=
    (hCriticalContinuous.comp hPhysicalContinuous).norm
  have hGood : IsOpen good := isOpen_lt hNorm continuous_const
  let t₀ : U₀ := ⟨t, ht₀⟩
  have hCenterPhysical : physical t₀ = b.physical :=
    (congrArg (fun w => T (base t, w)) (hCenter t₀ rfl)).trans hTZero
  have hCenterCritical : critical b.physical = b.critical := by
    funext i
    exact Lp.ext ((hCritical b.physical i).trans (b.criticalRead i).symm)
  have htGood : t₀ ∈ good := by
    change ‖critical (physical t₀)‖ < δ
    rw [hCenterPhysical, hCenterCritical]
    exact hStrict t b
  refine Filter.mem_of_superset ((hU₀.isOpenMap_subtype_val good hGood).mem_nhds
    (show t ∈ Subtype.val '' good from ⟨t₀, htGood, rfl⟩)) ?_
  rintro q ⟨p, hp, rfl⟩
  let ξ : W := inc (s p)
  let gaugeJet : Y := mul (expG ξ) b.gaugeJet
  let gauge (x : E4) : SU2 := U ξ x * b.gauge x
  obtain ⟨_, hGaugeRead, hComposition⟩ :=
    hMul X tr act hX hReal (expG ξ) b.gaugeJet (U ξ) b.gauge
      (hU ξ).1.aemeasurable b.gaugeMeasurable.aemeasurable (hU ξ).2.1 b.gaugeRead
  have hGaugeMeasurable : Measurable gauge := by
    have hIncrementMatrix : Measurable (fun x : E4 => (U ξ x : Matrix2)) :=
      measurable_subtype_coe.comp (hU ξ).1
    have hBaseMatrix : Measurable (fun x : E4 => (b.gauge x : Matrix2)) :=
      measurable_subtype_coe.comp b.gaugeMeasurable
    have hProductMatrix : Measurable (fun x : E4 => (gauge x : Matrix2)) := by
      refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
      change Measurable (fun x : E4 => ∑ k : Fin 2,
        (U ξ x : Matrix2) i k * (b.gauge x : Matrix2) k j)
      exact Finset.measurable_sum _ (fun k _ =>
        ((hIncrementMatrix.eval (a := i)).eval (a := k)).mul
          ((hBaseMatrix.eval (a := k)).eval (a := j)))
    exact hProductMatrix.subtype_mk (h := fun x => (gauge x).property)
  have hDeck (γ : Γ) : (fun x : E4 => gauge (rot γ x)) =ᵐ[μ] fun x => τ γ * gauge x * (τ γ)⁻¹ := by
    have hIncrement := hExpDeck γ (s p)
    rw [(hFixed p γ).2] at hIncrement
    filter_upwards [hIncrement, b.deckRead γ] with x hInc hB
    change U ξ x = (τ γ)⁻¹ * U ξ (rot γ x) * ((τ γ)⁻¹)⁻¹ at hInc
    change U ξ (rot γ x) * b.gauge (rot γ x) = τ γ * (U ξ x * b.gauge x) * (τ γ)⁻¹
    rw [recover_forward_conjugation (τ γ) _ _ hInc, hB]
    exact product_conjugation (τ γ) (U ξ x) (b.gauge x)
  have hCompose : act (raw (p : Radius).val) gaugeJet = physical p :=
    (hComposition (raw (p : Radius).val)).symm
  have hReadRows := gauge_on_smooth_dilation act hReal A (p : Radius) (raw (p : Radius).val)
    (hRawRead (p : Radius).val) gaugeJet gauge hGaugeRead
  rw [hCompose] at hReadRows
  exact ⟨{
    gaugeJet := gaugeJet
    gauge := gauge
    physical := physical p
    critical := critical (physical p)
    gaugeMeasurable := hGaugeMeasurable
    gaugeRead := hGaugeRead
    deckRead := hDeck
    criticalRead := hCritical (physical p)
    cutoff := (show ‖critical (physical p)‖ < δ from hp).le
    residualZero := hZero p
    physicalRead := hReadRows }⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen
