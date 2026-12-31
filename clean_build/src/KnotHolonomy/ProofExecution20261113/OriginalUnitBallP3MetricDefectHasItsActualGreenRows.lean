import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricActsOnItsActualWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier

noncomputable section
open MeasureTheory Set Filter Function Metric WithLp
open scoped ContDiff ENNReal NNReal _root_.Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDefectHasItsActualGreenRows

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure Sphere := (volume : Measure E4).toSphere
private abbrev ballSet : Set E4 := Metric.ball (0 : E4) 1
private abbrev μ : Measure E4 := (volume : Measure E4).restrict ballSet
private abbrev basis := S4StereographicMetric.basis

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev U := Lp V 3 μ
private abbrev B₀ := Lp V 3 σ
private abbrev B₁ := Lp V 3 (σ.prod σ)
private abbrev FirstJets := U × (Fin 4 → U)
private abbrev SecondJets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
private abbrev TraceAmbient := B₀ × B₁
private abbrev arc (x y : Sphere) : ℝ := Real.arccos (inner ℝ (x : E4) (y : E4))
private abbrev radial (i : Fin 4) (x : Sphere) : ℝ := (x : E4) i
private abbrev dtest (i : Fin 4) (ψ : E4 → ℝ) (x : E4) : ℝ := fderiv ℝ ψ x (basis i)

private def weakRow (a : FirstJets) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) = -(∫ x : E4, dtest i ψ x • a.1 x ∂μ)

private def expectedTraceGraph (Trace : Submodule ℝ TraceAmbient) : Prop :=
  (Trace : Set TraceAmbient) = {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ]
    fun q => ((arc q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (a.1 q.2 - a.1 q.1)}

private def greenRows (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
    (∫ x : E4, dtest i ψ x • a.val.1 x ∂μ) =
      -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
        (∫ θ : Sphere, (ψ (θ : E4) * radial i θ) • (tr a).val.1 θ ∂σ)

private theorem second_row_norm (a : SecondJets) (j : Fin 4) :
    ‖(a.2.1 j, a.2.2 j)‖ ≤ ‖a‖ := by
  change max ‖a.2.1 j‖ ‖a.2.2 j‖ ≤ ‖a‖
  exact max_le
    ((norm_le_pi_norm a.2.1 j).trans ((_root_.norm_fst_le a.2).trans (_root_.norm_snd_le a)))
    ((norm_le_pi_norm a.2.2 j).trans ((_root_.norm_snd_le a.2).trans (_root_.norm_snd_le a)))

private structure GradientRows (X : Submodule ℝ FirstJets) (W : Submodule ℝ SecondJets)
    (Wa : Submodule ℝ W) where
  operator : Wa →L[ℝ] (Fin 4 → X)
  norm_bound : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Fin 4 → X)
    (σ₁₂ := RingHom.id ℝ) operator ≤ 1
  reads : ∀ (a : Wa) (j : Fin 4),
    (operator a j).val = (a.val.val.2.1 j, a.val.val.2.2 j)
  pointwise : ∀ a : Wa, ‖operator a‖ ≤ ‖a‖

private theorem derivative_rows (X : Submodule ℝ FirstJets)
    (hX : (X : Set FirstJets) = {a | weakRow a}) (W : Submodule ℝ SecondJets)
    (hW : (W : Set SecondJets) = {a | weakRow (a.1, a.2.1) ∧
      ∀ j : Fin 4, weakRow (a.2.1 j, a.2.2 j)})
    (avg : W →L[ℝ] V) :
    Nonempty (GradientRows X W (LinearMap.ker avg.toLinearMap)) := by
  let Wa := LinearMap.ker avg.toLinearMap
  have hMem (a : Wa) (j : Fin 4) : (a.val.val.2.1 j, a.val.val.2.2 j) ∈ X := by
    have ha : a.val.val ∈ (W : Set SecondJets) := a.val.property
    rw [hW] at ha
    change weakRow (a.val.val.1, a.val.val.2.1) ∧
      ∀ j : Fin 4, weakRow (a.val.val.2.1 j, a.val.val.2.2 j) at ha
    change (a.val.val.2.1 j, a.val.val.2.2 j) ∈ (X : Set FirstJets)
    rw [hX]
    exact ha.2 j
  let linear : Wa →ₗ[ℝ] (Fin 4 → X) :=
    { toFun := fun a j => ⟨(a.val.val.2.1 j, a.val.val.2.2 j), hMem a j⟩
      map_add' := fun a a' => by funext j; apply Subtype.ext; rfl
      map_smul' := fun c a => by funext j; apply Subtype.ext; rfl }
  have hLinear₀ (a : Wa) : ‖linear a‖ ≤ ‖a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro j
    change ‖(a.val.val.2.1 j, a.val.val.2.2 j)‖ ≤ ‖a.val.val‖
    exact second_row_norm a.val.val j
  have hLinear (a : Wa) : ‖linear a‖ ≤ 1 * ‖a‖ :=
    (hLinear₀ a).trans_eq (one_mul ‖a‖).symm
  let grad : Wa →L[ℝ] (Fin 4 → X) :=
    { toLinearMap := linear
      cont := AddMonoidHomClass.continuous_of_bound linear 1 hLinear }
  have hGrad : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Fin 4 → X)
      (σ₁₂ := RingHom.id ℝ) grad ≤ 1 := by
    let bounds : Set ℝ := {c | 0 ≤ c ∧ ∀ a : Wa, ‖grad a‖ ≤ c * ‖a‖}
    change sInf bounds ≤ 1
    have hBelow : BddBelow bounds := ⟨0, fun _ hc => hc.1⟩
    have hOne : (1 : ℝ) ∈ bounds := ⟨zero_le_one, fun a => hLinear a⟩
    exact csInf_le hBelow hOne
  have hRead (a : Wa) (j : Fin 4) : (grad a j).val = (a.val.val.2.1 j, a.val.val.2.2 j) := rfl
  have hPointwise (a : Wa) : ‖grad a‖ ≤ ‖a‖ := hLinear₀ a
  exact ⟨⟨grad, hGrad, hRead, hPointwise⟩⟩

private structure RadialMultipliers (Trace : Submodule ℝ TraceAmbient) (K : ℝ) where
  operators : Fin 4 → (Trace →L[ℝ] Trace)
  norm_bound : ∀ i, ‖operators i‖ ≤ 2 + K ^ (1 / 3 : ℝ)
  reads : ∀ i (h : Trace), (fun θ : Sphere => (operators i h).val.1 θ) =ᵐ[σ]
    fun θ : Sphere => radial i θ • h.val.1 θ

private theorem radial_multipliers (Trace : Submodule ℝ TraceAmbient)
    (hTrace : expectedTraceGraph Trace) (K : ℝ) (hK : 0 < K)
    (hKernel : ∀ x : Sphere, Integrable (fun y : Sphere => ((arc x y) ^ 2)⁻¹) σ ∧
      (∫ y : Sphere, ((arc x y) ^ 2)⁻¹ ∂σ) ≤ K)
    (hChord : ∀ x y : Sphere, dist (x : E4) (y : E4) ≤ arc x y) :
    Nonempty (RadialMultipliers Trace K) := by
  have supply (i : Fin 4) : ∃ A : Trace →L[ℝ] Trace,
      ‖A‖ ≤ 2 + K ^ (1 / 3 : ℝ) ∧ ∀ h : Trace,
        (fun θ : Sphere => (A h).val.1 θ) =ᵐ[σ] fun θ : Sphere => radial i θ • h.val.1 θ := by
    have hAbs (θ : Sphere) : |radial i θ| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      have hθ : ‖(θ : E4)‖ = 1 := by
        have h := θ.property
        rw [Metric.mem_sphere, dist_zero_right] at h
        exact h
      exact (PiLp.norm_apply_le (θ : E4) i).trans_eq hθ
    have hLip (x y : Sphere) : |radial i y - radial i x| ≤ (1 : ℝ) * arc x y := by
      rw [one_mul, ← Real.norm_eq_abs]
      change ‖((y : E4) - (x : E4)) i‖ ≤ arc x y
      have h := PiLp.norm_apply_le ((y : E4) - (x : E4)) i
      rw [← dist_eq_norm, dist_comm] at h
      exact h.trans (hChord x y)
    have hMeas : Measurable (radial i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val).measurable
    obtain ⟨A, hA, hARead⟩ :=
      OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier.the_same_unit_ball_p3_trace_has_its_actual_boundary_multiplier
        V Trace hTrace (radial i) 1 1 K zero_le_one zero_le_one hK hMeas hAbs hLip hKernel
    exact ⟨A, by simpa only [mul_one, one_mul] using hA, fun h => (hARead h).1⟩
  exact ⟨⟨fun i => (supply i).choose, fun i => (supply i).choose_spec.1,
    fun i => (supply i).choose_spec.2⟩⟩


open private weightedIntegral weightedIntegral_apply bulk_memLp surf_memLp boundaryProjection from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux

private def columnsData {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ FirstJets}
    (tr : X →L[ℝ] Trace) (radialMultiplier : Fin 4 → (Trace →L[ℝ] Trace)) :
    (Fin 4 → X) →ₗ[ℝ] (U × Trace) where
  toFun p := (∑ i : Fin 4, (p i).val.2 i, -(∑ i : Fin 4, radialMultiplier i (tr (p i))))
  map_add' p q := by
    apply Prod.ext
    · change (∑ i : Fin 4, ((p + q) i).val.2 i) =
        (∑ i : Fin 4, (p i).val.2 i) + ∑ i : Fin 4, (q i).val.2 i
      simp [Finset.sum_add_distrib]
    · change -(∑ i : Fin 4, radialMultiplier i (tr ((p + q) i))) =
        -(∑ i : Fin 4, radialMultiplier i (tr (p i))) + -(∑ i : Fin 4, radialMultiplier i (tr (q i)))
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, neg_add_rev]
      exact add_comm _ _
  map_smul' c p := by
    apply Prod.ext
    · change (∑ i : Fin 4, ((c • p) i).val.2 i) = c • ∑ i : Fin 4, (p i).val.2 i
      simp [Finset.smul_sum]
    · change -(∑ i : Fin 4, radialMultiplier i (tr ((c • p) i))) =
        c • -(∑ i : Fin 4, radialMultiplier i (tr (p i)))
      simp [Finset.smul_sum]

private theorem columnsData_bound {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ FirstJets}
    (tr : X →L[ℝ] Trace) (radialMultiplier : Fin 4 → (Trace →L[ℝ] Trace))
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hTr : ‖tr‖ ≤ C)
    (hRad : ∀ i, ‖radialMultiplier i‖ ≤ 2 + K ^ (1 / 3 : ℝ)) (p : Fin 4 → X) :
    ‖columnsData tr radialMultiplier p‖ ≤ 4 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C) * ‖p‖ := by
  let A := 2 + K ^ (1 / 3 : ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hBulk (i : Fin 4) : ‖(p i).val.2 i‖ ≤ ‖p‖ :=
    (norm_le_pi_norm (p i).val.2 i).trans
      ((_root_.norm_snd_le (p i).val).trans (norm_le_pi_norm p i))
  have hTrace (i : Fin 4) : ‖radialMultiplier i (tr (p i))‖ ≤ A * C * ‖p‖ := by
    calc
      _ ≤ ‖radialMultiplier i‖ * ‖tr (p i)‖ := (radialMultiplier i).le_opNorm _
      _ ≤ A * ‖tr (p i)‖ := mul_le_mul_of_nonneg_right (hRad i) (norm_nonneg _)
      _ ≤ A * (‖tr‖ * ‖p i‖) := mul_le_mul_of_nonneg_left (tr.le_opNorm _) hA
      _ ≤ A * (C * ‖p‖) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hTr (norm_nonneg (p i))).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) hC)) hA
      _ = _ := by ring
  have hFirst : ‖∑ i : Fin 4, (p i).val.2 i‖ ≤ 4 * ‖p‖ := by
    calc
      _ ≤ ∑ i : Fin 4, ‖(p i).val.2 i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, ‖p‖ := Finset.sum_le_sum fun i _ => hBulk i
      _ = _ := by norm_num
  have hSecond : ‖-(∑ i : Fin 4, radialMultiplier i (tr (p i)))‖ ≤ 4 * (A * C * ‖p‖) := by
    rw [norm_neg]
    calc
      _ ≤ ∑ i : Fin 4, ‖radialMultiplier i (tr (p i))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, A * C * ‖p‖ := Finset.sum_le_sum fun i _ => hTrace i
      _ = _ := by norm_num
  change max ‖∑ i : Fin 4, (p i).val.2 i‖ ‖-(∑ i : Fin 4, radialMultiplier i (tr (p i)))‖ ≤
    4 * (1 + A * C) * ‖p‖
  calc
    _ ≤ 4 * ‖p‖ + 4 * (A * C * ‖p‖) :=
      max_le (hFirst.trans (le_add_of_nonneg_right (by positivity)))
        (hSecond.trans (le_add_of_nonneg_left (by positivity)))
    _ = _ := by ring

private theorem columnsData_boundary_read {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ FirstJets}
    (tr : X →L[ℝ] Trace) (radialMultiplier : Fin 4 → (Trace →L[ℝ] Trace))
    (hRead : ∀ i (h : Trace), (fun θ : Sphere => (radialMultiplier i h).val.1 θ) =ᵐ[σ]
      fun θ : Sphere => radial i θ • h.val.1 θ) (p : Fin 4 → X) :
    (fun θ : Sphere => (columnsData tr radialMultiplier p).2.val.1 θ) =ᵐ[σ]
      fun θ : Sphere => -(∑ i : Fin 4, radial i θ • (tr (p i)).val.1 θ) := by
  let first := boundaryProjection Trace
  change (fun θ : Sphere => first (-(∑ i : Fin 4, radialMultiplier i (tr (p i)))) θ) =ᵐ[σ] _
  rw [map_neg, map_sum]
  let f (i : Fin 4) : B₀ := first (radialMultiplier i (tr (p i)))
  have hAll : ∀ᵐ θ ∂σ, ∀ i : Fin 4, f i θ = radial i θ • (tr (p i)).val.1 θ :=
    Filter.eventually_all.2 fun i => hRead i (tr (p i))
  filter_upwards [Lp.coeFn_neg (∑ i : Fin 4, f i),
    Lp.coeFn_fun_finsetSum Finset.univ f, hAll] with θ hNeg hSum hAt
  change ((-(∑ i : Fin 4, f i)) : B₀) θ = -(∑ i : Fin 4, radial i θ • (tr (p i)).val.1 θ)
  change ((-(∑ i : Fin 4, f i)) : B₀) θ = -((∑ i : Fin 4, f i) : B₀) θ at hNeg
  rw [hNeg, hSum]
  exact congrArg (fun z : V => -z) (Finset.sum_congr rfl fun i _ => hAt i)

private theorem columnsData_green {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ FirstJets}
    (tr : X →L[ℝ] Trace) (hGreen : greenRows Trace X tr)
    (radialMultiplier : Fin 4 → (Trace →L[ℝ] Trace))
    (hRead : ∀ i (h : Trace), (fun θ : Sphere => (radialMultiplier i h).val.1 θ) =ᵐ[σ]
      fun θ : Sphere => radial i θ • h.val.1 θ) (p : Fin 4 → X)
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    (∑ i : Fin 4, ∫ x : E4, dtest i ψ x • (p i).val.1 x ∂μ) =
      -(∫ x : E4, ψ x • (columnsData tr radialMultiplier p).1 x ∂μ) -
        (∫ θ : Sphere, ψ (θ : E4) • (columnsData tr radialMultiplier p).2.val.1 θ ∂σ) := by
  let intBulk := weightedIntegral (bulk_memLp hψ.continuous)
  have hSmoothBoundary : Continuous (fun θ : Sphere => ψ (θ : E4)) :=
    hψ.continuous.comp continuous_subtype_val
  let intSurf := weightedIntegral (surf_memLp hSmoothBoundary)
  let intTrace : Trace →L[ℝ] V := intSurf.comp (boundaryProjection Trace)
  have hIntBulk (v : U) : intBulk v = ∫ x : E4, ψ x • v x ∂μ :=
    weightedIntegral_apply (bulk_memLp hψ.continuous) v
  have hIntTrace (v : Trace) : intTrace v = ∫ θ : Sphere, ψ (θ : E4) • v.val.1 θ ∂σ :=
    weightedIntegral_apply (surf_memLp hSmoothBoundary) (boundaryProjection Trace v)
  have hRadInt (i : Fin 4) :
      (∫ θ : Sphere, (ψ (θ : E4) * radial i θ) • (tr (p i)).val.1 θ ∂σ) =
        intTrace (radialMultiplier i (tr (p i))) := by
    rw [hIntTrace]
    apply integral_congr_ae
    filter_upwards [hRead i (tr (p i))] with θ hθ
    rw [hθ, mul_smul]
  have hParts (i : Fin 4) :
      (∫ x : E4, dtest i ψ x • (p i).val.1 x ∂μ) =
        -intBulk ((p i).val.2 i) + intTrace (radialMultiplier i (tr (p i))) := by
    rw [hGreen (p i) ψ hψ i, ← hIntBulk, hRadInt]
  calc
    _ = ∑ i : Fin 4, (-intBulk ((p i).val.2 i) + intTrace (radialMultiplier i (tr (p i)))) :=
      Finset.sum_congr rfl fun i _ => hParts i
    _ = -intBulk (∑ i : Fin 4, (p i).val.2 i) + intTrace (∑ i : Fin 4, radialMultiplier i (tr (p i))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, map_sum]
    _ = _ := by
      rw [← hIntBulk, ← hIntTrace]
      change -intBulk (∑ i : Fin 4, (p i).val.2 i) +
        intTrace (∑ i : Fin 4, radialMultiplier i (tr (p i))) =
        -intBulk (∑ i : Fin 4, (p i).val.2 i) -
          intTrace (-(∑ i : Fin 4, radialMultiplier i (tr (p i))))
      rw [map_neg, sub_neg_eq_add]

private theorem columnsData_defect {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ FirstJets}
    (tr : X →L[ℝ] Trace) (hGreen : greenRows Trace X tr)
    (radialMultiplier : Fin 4 → (Trace →L[ℝ] Trace))
    (hRead : ∀ i (h : Trace), (fun θ : Sphere => (radialMultiplier i h).val.1 θ) =ᵐ[σ]
      fun θ : Sphere => radial i θ • h.val.1 θ)
    (defect : (U × Trace) →L[ℝ] V)
    (hDefect : ∀ y : U × Trace, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ))
    (p : Fin 4 → X) : defect (columnsData tr radialMultiplier p) = 0 := by
  have hOne (i : Fin 4) (x : E4) : dtest i (Function.const E4 (1 : ℝ)) x = 0 := by
    simp [dtest]
  have hz := columnsData_green tr hGreen radialMultiplier hRead p (Function.const E4 (1 : ℝ)) contDiff_const
  simp only [hOne, zero_smul, integral_zero, Finset.sum_const_zero, Function.const_apply, one_smul] at hz
  rw [hDefect]
  apply neg_eq_zero.mp
  rw [neg_add_rev, add_comm, ← sub_eq_add_neg]
  exact hz.symm

private def representsRow (F : E4 → V) (a : FirstJets) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (basis i))

private structure SuppliedFirstJets (Trace : Submodule ℝ TraceAmbient) where
  carrier : Submodule ℝ FirstJets
  carrier_eq : (carrier : Set FirstJets) = {a | weakRow a}
  traceMap : carrier →L[ℝ] Trace
  bound : ℝ
  bound_pos : 0 < bound
  norm_bound : ‖traceMap‖ ≤ bound
  smooth_jet : ∀ (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F →
    ∃ a : carrier, representsRow F a.val
  smooth_read : ∀ (F : E4 → V) (a : carrier), ContDiff ℝ ∞ F → HasCompactSupport F →
    representsRow F a.val →
    (fun θ : Sphere => (traceMap a).val.1 θ) =ᵐ[σ] (fun θ : Sphere => F (θ : E4)) ∧
    (fun q : Sphere × Sphere => (traceMap a).val.2 q) =ᵐ[σ.prod σ]
      (fun q => ((arc q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (F (q.2 : E4) - F (q.1 : E4)))
  approximation : ∀ a : carrier, ∃ (F : ℕ → E4 → V) (A : ℕ → carrier),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ representsRow (F n) (A n).val) ∧
    Tendsto A atTop (nhds a) ∧ Tendsto (fun n => traceMap (A n)) atTop (nhds (traceMap a))
  green : greenRows Trace carrier traceMap

private theorem supplied_first_jets (Trace : Submodule ℝ TraceAmbient)
    (hTrace : expectedTraceGraph Trace) (hComplete : CompleteSpace Trace) :
    Nonempty (SuppliedFirstJets Trace) := by
  have original := OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux.the_same_unit_ball_p3_weak_first_jets_have_their_actual_green_and_bracket_flux
    Trace hTrace hComplete
  obtain ⟨X, hX, tr, C, hC, hTr, hSmooth, hRead, hApprox, hGreen, _⟩ := original
  exact ⟨⟨X, hX, tr, C, hC, hTr, hSmooth, hRead, hApprox, hGreen⟩⟩

private structure SuppliedMetricProduct (Trace : Submodule ℝ TraceAmbient)
    (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (Dg : E4 → Matrix (Fin 4) (Fin 4) ℝ) (m₀ m₁ : ℝ) where
  operator : (Fin 4 → X) →L[ℝ] (Fin 4 → X)
  norm_bound : ‖operator‖ ≤ 4 * (m₀ + m₁)
  reads : ∀ (a : Fin 4 → X) (i : Fin 4),
    ((fun x : E4 => (operator a i).val.1 x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, Dg x i j • (a j).val.1 x) ∧
    (∀ k : Fin 4, (fun x : E4 => (operator a i).val.2 k x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, ((fderiv ℝ (fun y : E4 => Dg y i j) x (basis k)) • (a j).val.1 x +
        Dg x i j • (a j).val.2 k x)) ∧
    ((fun θ : Sphere => (tr (operator a i)).val.1 θ) =ᵐ[σ]
      fun θ => ∑ j : Fin 4, Dg (θ : E4) i j • (tr (a j)).val.1 θ)

private theorem supplied_metric_product (Trace : Submodule ℝ TraceAmbient)
    (hTrace : expectedTraceGraph Trace) (first : SuppliedFirstJets Trace)
    (Dg : E4 → Matrix (Fin 4) (Fin 4) ℝ) (m₀ m₁ : ℝ)
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (fun x : E4 => Dg x i j))
    (hBulk : ∀ i j, ∀ᵐ x ∂μ, |Dg x i j| ≤ m₀)
    (hDeriv : ∀ i j k, ∀ᵐ x ∂μ,
      |fderiv ℝ (fun x : E4 => Dg x i j) x (basis k)| ≤ m₁) :
    Nonempty (SuppliedMetricProduct Trace first.carrier first.traceMap Dg m₀ m₁) := by
  let X := first.carrier
  let tr := first.traceMap
  have hRead (F : E4 → V) (a : X) (hF : ContDiff ℝ ∞ F) (hC : HasCompactSupport F)
      (hRep : representsRow F a.val) :
      (fun θ : Sphere => (tr a).val.1 θ) =ᵐ[σ] fun θ : Sphere => F (θ : E4) :=
    (first.smooth_read F a hF hC hRep).1
  have hApprox (a : X) : ∃ (F : ℕ → E4 → V) (A : ℕ → X),
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ representsRow (F n) (A n).val) ∧
      Tendsto A atTop (nhds a) := by
    obtain ⟨F, A, hA, ha, _⟩ := first.approximation a
    exact ⟨F, A, hA, ha⟩
  have original := OriginalUnitBallP3MetricActsOnItsActualWeakJets.the_same_unit_ball_p3_metric_acts_on_its_actual_weak_jets
    Trace hTrace X tr first.carrier_eq hRead hApprox Dg m₀ m₁ hm₀ hm₁ hSmooth hBulk hDeriv
  obtain ⟨op, hNorm, hReads⟩ := original
  exact ⟨⟨op, hNorm, hReads⟩⟩

private theorem metric_rows (Trace : Submodule ℝ TraceAmbient) (hTrace : expectedTraceGraph Trace)
    (first : SuppliedFirstJets Trace) (W : Submodule ℝ SecondJets) (Wa : Submodule ℝ W)
    (defect : (U × Trace) →L[ℝ] V)
    (hDefect : ∀ y : U × Trace, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ))
    (gradient : GradientRows first.carrier W Wa) :
    let X := first.carrier
    let tr := first.traceMap
    let C := first.bound
    let Ya := LinearMap.ker defect.toLinearMap
    let grad := gradient.operator
    let S := Sphere
    let dS := arc
    let b := basis
    ∀ (Dg : E4 → Matrix (Fin 4) (Fin 4) ℝ) (m₀ m₁ K : ℝ),
                0 ≤ m₀ → 0 ≤ m₁ → 0 < K →
                (∀ i j, ContDiff ℝ ∞ (fun x => Dg x i j)) →
                (∀ i j, ∀ᵐ x ∂μ, |Dg x i j| ≤ m₀) →
                (∀ i j k, ∀ᵐ x ∂μ,
                  |fderiv ℝ (fun y => Dg y i j) x (b k)| ≤ m₁) →
                (∀ x : S,
                  Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
                  (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ K) →
                (∀ x y : S, dist (x : E4) (y : E4) ≤ dS x y) →
                ∃ E : Wa →L[ℝ] Ya,
                  (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Ya) (σ₁₂ := RingHom.id ℝ) E) ≤ 16 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C) * (m₀ + m₁) ∧
                  ∀ a : Wa,
                    ((fun x : E4 => (E a).val.1 x) =ᵐ[μ]
                      fun x => ∑ i : Fin 4, ∑ j : Fin 4,
                        ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
                          Dg x i j • (grad a j).val.2 i x)) ∧
                    ((fun θ : S => (E a).val.2.val.1 θ) =ᵐ[σ]
                      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((θ : E4) i * Dg (θ : E4) i j) • (tr (grad a j)).val.1 θ)) ∧
                    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                      (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) •
                        (∑ j : Fin 4, Dg x i j • (grad a j).val.1 x) ∂μ) =
                        -(∫ x : E4, ψ x • (E a).val.1 x ∂μ) -
                          (∫ θ : S, ψ (θ : E4) • (E a).val.2.val.1 θ ∂σ) := by
  intro X tr C Ya grad S dS b
  let Data := U × Trace
  have hC := first.bound_pos
  have hTr := first.norm_bound
  have hGreen := first.green
  intro Dg m₀ m₁ K hm₀ hm₁ hK hSmooth hBulk hDeriv hKernel hChord
  have supplied : Nonempty (SuppliedMetricProduct Trace X tr Dg m₀ m₁) :=
    supplied_metric_product Trace hTrace first Dg m₀ m₁ hm₀ hm₁ hSmooth hBulk hDeriv
  obtain ⟨multiplier⟩ := supplied
  let multiply := multiplier.operator
  have hMultiply := multiplier.norm_bound
  have hMultiplyRead := multiplier.reads
  have suppliedRadial : Nonempty (RadialMultipliers Trace K) :=
    radial_multipliers Trace hTrace K hK hKernel hChord
  obtain ⟨radialData⟩ := suppliedRadial
  let radialMultiplier := radialData.operators
  have hRadNorm := radialData.norm_bound
  have hRadRead := radialData.reads
  let dataMap : Wa →ₗ[ℝ] Data :=
    (columnsData tr radialMultiplier).comp (multiply.toLinearMap.comp grad.toLinearMap)
  have hYa (a : Wa) : dataMap a ∈ Ya := by
    change defect (columnsData tr radialMultiplier (multiply (grad a))) = 0
    exact columnsData_defect tr hGreen radialMultiplier hRadRead defect hDefect (multiply (grad a))
  let linear : Wa →ₗ[ℝ] Ya := LinearMap.codRestrict Ya dataMap hYa
  let A := 4 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C)
  let bound := 16 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C) * (m₀ + m₁)
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hM₀ : 0 ≤ 4 * (m₀ + m₁) := by positivity
  have hBound₀ : 0 ≤ bound := by dsimp [bound]; positivity
  have hBound (a : Wa) : ‖linear a‖ ≤ bound * ‖a‖ := by
    have hMultiplyA : ‖multiply (grad a)‖ ≤ (4 * (m₀ + m₁)) * ‖grad a‖ :=
      (multiply.le_opNorm (grad a)).trans (mul_le_mul_of_nonneg_right hMultiply (norm_nonneg (grad a)))
    change ‖columnsData tr radialMultiplier (multiply (grad a))‖ ≤ _
    calc
      _ ≤ A * ‖multiply (grad a)‖ :=
        columnsData_bound tr radialMultiplier C K hC.le hK.le hTr hRadNorm (multiply (grad a))
      _ ≤ A * ((4 * (m₀ + m₁)) * ‖grad a‖) := mul_le_mul_of_nonneg_left hMultiplyA hA₀
      _ ≤ A * ((4 * (m₀ + m₁)) * ‖a‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gradient.pointwise a) hM₀) hA₀
      _ = _ := by dsimp [A, bound]; ring
  let E : Wa →L[ℝ] Ya :=
    { toLinearMap := linear
      cont := AddMonoidHomClass.continuous_of_bound linear bound hBound }
  have hE : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Ya)
      (σ₁₂ := RingHom.id ℝ) E ≤ bound := by
    let bounds : Set ℝ := {c | 0 ≤ c ∧ ∀ a : Wa, ‖E a‖ ≤ c * ‖a‖}
    change sInf bounds ≤ bound
    have hBelow : BddBelow bounds := ⟨0, fun _ hc => hc.1⟩
    have hMem : bound ∈ bounds := ⟨hBound₀, fun a => hBound a⟩
    exact csInf_le hBelow hMem
  refine ⟨E, hE, ?_⟩
  intro a
  let p : Fin 4 → X := multiply (grad a)
  refine ⟨?_, ?_, ?_⟩
  · change (fun x : E4 => (∑ i : Fin 4, (p i).val.2 i : U) x) =ᵐ[μ] _
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => (p i).val.2 i)).trans ?_
    have ha : ∀ᵐ x ∂μ, ∀ i : Fin 4, (p i).val.2 i x = ∑ j : Fin 4,
        ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
          Dg x i j • (grad a j).val.2 i x) :=
      Filter.eventually_all.2 fun i => (hMultiplyRead (grad a) i).2.1 i
    filter_upwards [ha] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  · change (fun θ : S => (columnsData tr radialMultiplier p).2.val.1 θ) =ᵐ[σ] _
    refine (columnsData_boundary_read tr radialMultiplier hRadRead p).trans ?_
    have ha : ∀ᵐ θ ∂σ, ∀ i : Fin 4, (tr (p i)).val.1 θ =
        ∑ j : Fin 4, Dg (θ : E4) i j • (tr (grad a j)).val.1 θ :=
      Filter.eventually_all.2 fun i => (hMultiplyRead (grad a) i).2.2
    filter_upwards [ha] with θ hθ
    apply congrArg (fun z : V => -z)
    apply Finset.sum_congr rfl
    intro i _
    rw [hθ i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  · intro ψ hψ
    calc
      _ = ∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) • (p i).val.1 x ∂μ := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        filter_upwards [(hMultiplyRead (grad a) i).1] with x hx
        rw [hx]
      _ = _ := columnsData_green tr hGreen radialMultiplier hRadRead p ψ hψ


theorem the_same_unit_ball_p3_metric_defect_has_its_actual_green_rows :
let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    ∃ X : Submodule ℝ (U × (Fin 4 → U)),
      (X : Set (U × (Fin 4 → U))) = {a | weak a} ∧
      ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
        (∀ F : E4 → V, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∃ a : X, agrees F a.val) ∧
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
          (fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))) ∧
        (∀ a : X, ∃ (F : ℕ → E4 → V) (approximants : ℕ → X),
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approximants n).val) ∧
          Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
        (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
          (∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.1 x ∂μ) =
            -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
              (∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • (tr a).val.1 θ ∂σ)) ∧
        let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
        ∀ (W : Submodule ℝ Jets),
          (W : Set Jets) = {a | weak (a.1, a.2.1) ∧ ∀ i : Fin 4, weak (a.2.1 i, a.2.2 i)} →
          let Data := U × Trace
          ∀ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
            (∀ y : Data, defect y =
              (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) →
            let Wa := LinearMap.ker avg.toLinearMap
            let Ya := LinearMap.ker defect.toLinearMap
            ∃ grad : Wa →L[ℝ] (Fin 4 → X),
              (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Fin 4 → X) (σ₁₂ := RingHom.id ℝ) grad) ≤ 1 ∧
              (∀ (a : Wa) (j : Fin 4), (grad a j).val =
                (a.val.val.2.1 j, a.val.val.2.2 j)) ∧
              ∀ (Dg : E4 → Matrix (Fin 4) (Fin 4) ℝ) (m₀ m₁ K : ℝ),
                0 ≤ m₀ → 0 ≤ m₁ → 0 < K →
                (∀ i j, ContDiff ℝ ∞ (fun x => Dg x i j)) →
                (∀ i j, ∀ᵐ x ∂μ, |Dg x i j| ≤ m₀) →
                (∀ i j k, ∀ᵐ x ∂μ,
                  |fderiv ℝ (fun y => Dg y i j) x (b k)| ≤ m₁) →
                (∀ x : S,
                  Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
                  (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ K) →
                (∀ x y : S, dist (x : E4) (y : E4) ≤ dS x y) →
                ∃ E : Wa →L[ℝ] Ya,
                  (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Ya) (σ₁₂ := RingHom.id ℝ) E) ≤ 16 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C) * (m₀ + m₁) ∧
                  ∀ a : Wa,
                    ((fun x : E4 => (E a).val.1 x) =ᵐ[μ]
                      fun x => ∑ i : Fin 4, ∑ j : Fin 4,
                        ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
                          Dg x i j • (grad a j).val.2 i x)) ∧
                    ((fun θ : S => (E a).val.2.val.1 θ) =ᵐ[σ]
                      fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((θ : E4) i * Dg (θ : E4) i j) • (tr (grad a j)).val.1 θ)) ∧
                    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                      (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) •
                        (∑ j : Fin 4, Dg x i j • (grad a j).val.1 x) ∂μ) =
                        -(∫ x : E4, ψ x • (E a).val.1 x ∂μ) -
                          (∫ θ : S, ψ (θ : E4) • (E a).val.2.val.1 θ ∂σ) := by
  intro E4 V S σ B μ b U B₀ B₁ dS gap weak agrees Trace hTrace hComplete
  have supplied : Nonempty (SuppliedFirstJets Trace) := supplied_first_jets Trace hTrace hComplete
  obtain ⟨first⟩ := supplied
  let X := first.carrier
  refine ⟨X, first.carrier_eq, first.traceMap, first.bound, first.bound_pos, first.norm_bound,
    first.smooth_jet, first.smooth_read, first.approximation, first.green, ?_⟩
  intro Jets W hW Data avg defect hDefect Wa Ya
  have suppliedGrad : Nonempty (GradientRows X W Wa) := derivative_rows X first.carrier_eq W hW avg
  obtain ⟨gradient⟩ := suppliedGrad
  let grad := gradient.operator
  refine ⟨grad, gradient.norm_bound, gradient.reads, ?_⟩
  exact metric_rows Trace hTrace first W Wa defect hDefect gradient

#print axioms the_same_unit_ball_p3_metric_defect_has_its_actual_green_rows

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDefectHasItsActualGreenRows
