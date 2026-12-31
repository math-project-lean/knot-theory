import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsActualSmallAdjointLogarithm

private def expectedType : Prop :=
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let A := ASDAdjoint.AdjointModel;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let scalar := fun a : X => (trace a).re / 2;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let conj := fun (U : V ≃ₗᵢ[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap));
  let Exp := fun x : A => ofOp (NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd V x));
  ∃ (π : X →L[ℝ] A) (Log : X → A) (r t s C : ℝ),
    0 < r ∧ 0 < t ∧ t < s ∧ 0 < C ∧
    (∀ a, (π a).val = skew a - (((trace (skew a)) / 2 : ℂ) • I)) ∧
    (∀ x : A, π x.val = x) ∧ π I = 0 ∧ Log I = 0 ∧
    (∀ x : A, SU (Exp x)) ∧
    ContDiffOn ℝ ∞ Log (Metric.ball I (2 * r)) ∧ HasFDerivAt Log π I ∧
    (∀ a ∈ Metric.ball I r, ‖Log a‖ < s) ∧
    (∀ a ∈ Metric.ball I r, SU a →
      0 < scalar a ∧ a = scalar a • I + (π a).val ∧ Exp (Log a) = a ∧
        ∀ x : A, ‖x‖ < s → Exp x = a → x = Log a) ∧
    (∀ x : A, ‖x‖ < t → Exp x ∈ Metric.ball I r ∧ Log (Exp x) = x) ∧
    (∀ a b, a ∈ Metric.closedBall I r → b ∈ Metric.closedBall I r →
      ‖Log a - Log b‖ ≤ C * ‖a - b‖) ∧
    (∀ n : ℕ, ∃ Cn ≥ (0 : ℝ), ∀ a ∈ Metric.closedBall I r,
      ‖iteratedFDeriv ℝ n Log a‖ ≤ Cn) ∧
    (∀ (U : V ≃ₗᵢ[ℂ] V), SU (ofOp U.toContinuousLinearMap) →
      ∀ a ∈ Metric.ball I r, SU a →
        conj U a ∈ Metric.ball I r ∧ (Log (conj U a)).val = conj U (Log a).val) ∧
    ∀ a ∈ Metric.ball I r, SU a →
      adj a ∈ Metric.ball I r ∧ Log (adj a) = - Log a


private theorem closed_ball_estimates {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {L : X → A} {one : X} {r : ℝ} (hr : 0 < r)
    (hL : ContDiffOn ℝ ∞ L (Metric.ball one (2 * r))) :
    (∃ C > (0 : ℝ), ∀ a b, a ∈ Metric.closedBall one r → b ∈ Metric.closedBall one r →
      ‖L a - L b‖ ≤ C * ‖a - b‖) ∧
    ∀ n : ℕ, ∃ Cn ≥ (0 : ℝ), ∀ a ∈ Metric.closedBall one r,
      ‖iteratedFDeriv ℝ n L a‖ ≤ Cn := by
  let B := Metric.ball one (2 * r)
  let K := Metric.closedBall one r
  have ho : IsOpen B := Metric.isOpen_ball
  have hKB : K ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hcompact : IsCompact K := isCompact_closedBall _ _
  have hbound (n : ℕ) : ∃ Cn ≥ (0 : ℝ), ∀ a ∈ K, ‖iteratedFDeriv ℝ n L a‖ ≤ Cn := by
    have hd : ContinuousOn (iteratedFDeriv ℝ n L) B := by
      apply (hL.continuousOn_iteratedFDerivWithin (m := n) (by simp) ho.uniqueDiffOn).congr
      intro a ha
      exact (iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
        ((hL.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt (ho.mem_nhds ha)) ha).symm
    obtain ⟨C,hC⟩ := hcompact.bddAbove_image (hd.mono hKB).norm
    exact ⟨max C 0,le_max_right _ _,fun a ha => (hC (mem_image_of_mem _ ha)).trans (le_max_left _ _)⟩
  refine ⟨?_,hbound⟩
  obtain ⟨C,_,hC⟩ := hbound 1
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro a b ha hb
  have hdiff (x : X) (hx : x ∈ K) : DifferentiableAt ℝ L x :=
    (hL.contDiffAt (ho.mem_nhds (hKB hx))).differentiableAt (by simp)
  have hderiv (x : X) (hx : x ∈ K) : ‖fderiv ℝ L x‖ ≤ max C 1 := by
    rw [← norm_iteratedFDeriv_one L]
    exact (hC x hx).trans (le_max_left _ _)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hderiv (convex_closedBall _ _) hb ha

private theorem small_inverse_data {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (π : X →L[ℝ] A) (Φ : A → X) (c : X → ℝ) (one : X)
    (hπ : π one = 0) (hΦ : Φ 0 = one) (hcont : Continuous Φ)
    (hAnalytic : AnalyticAt ℝ Φ 0) (hc : Continuous c) (hc₀ : 0 < c one)
    (hd : HasStrictFDerivAt (π ∘ Φ) ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0) :
    ∃ (L : X → A) (r t s : ℝ), 0 < r ∧ 0 < t ∧ t < s ∧ L one = 0 ∧
      ContDiffOn ℝ ∞ L (Metric.ball one (2 * r)) ∧ HasFDerivAt L π one ∧
      (∀ a ∈ Metric.ball one r, ‖L a‖ < s ∧ 0 < c a ∧ 0 < c (Φ (L a)) ∧ π (Φ (L a)) = π a) ∧
      (∀ a x, ‖x‖ < s → Φ x = a → x = L a) ∧
      ∀ x : A, ‖x‖ < t → Φ x ∈ Metric.ball one r ∧ L (Φ x) = x := by
  let f := π ∘ Φ
  let D := ContinuousLinearEquiv.refl ℝ A
  let e := hd.toOpenPartialHomeomorph f
  let g : A → A := e.symm
  let L := g ∘ π
  have hf0 : f 0 = 0 := by change π (Φ 0) = 0; rw [hΦ,hπ]
  have hsrc : (0 : A) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have htgt : (0 : A) ∈ e.target := by
    rw [← hf0]
    exact hd.image_mem_toOpenPartialHomeomorph_target
  have hg0 : g 0 = 0 := calc
    g 0 = g (f 0) := congrArg g hf0.symm
    _ = 0 := e.left_inv hsrc
  have hL0 : L one = 0 := by
    change g (π one) = 0
    rw [hπ,hg0]
  have hgAn0 : AnalyticAt ℝ g 0 := by
    have h : AnalyticAt ℝ g (f 0) := by
      apply e.analyticAt_symm' (i := D) hsrc
      · exact (π.analyticAt (Φ 0)).comp hAnalytic
      · exact hd.hasFDerivAt.fderiv
    rwa [hf0] at h
  have hgDiff : HasFDerivAt g (ContinuousLinearMap.id ℝ A) 0 := by
    have h := hd.to_localInverse.hasFDerivAt
    change HasFDerivAt g (ContinuousLinearMap.id ℝ A) (f 0) at h
    rwa [hf0] at h
  have hLDiff : HasFDerivAt L π one := by
    have h : HasFDerivAt g (ContinuousLinearMap.id ℝ A) (π one) := by
      rwa [hπ]
    simpa only [ContinuousLinearMap.id_comp] using h.comp one π.hasFDerivAt
  obtain ⟨s,hs,hsSub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hsrc)
  obtain ⟨ρ,hρ,hρAn⟩ := hgAn0.exists_ball_analyticOnNhd
  have hπT : Tendsto π (𝓝 one) (𝓝 (0 : A)) := by
    have h := π.continuous.continuousAt (x := one)
    change Tendsto π (𝓝 one) (𝓝 (π one)) at h
    simpa only [hπ] using h
  have hLT : Tendsto L (𝓝 one) (𝓝 (0 : A)) := by
    have h := hLDiff.continuousAt
    change Tendsto L (𝓝 one) (𝓝 (L one)) at h
    simpa only [hL0] using h
  have hΦT : Tendsto Φ (𝓝 (0 : A)) (𝓝 one) := by
    have h := hcont.continuousAt (x := (0 : A))
    change Tendsto Φ (𝓝 (0 : A)) (𝓝 (Φ 0)) at h
    simpa only [hΦ] using h
  have hcp : {a : X | 0 < c a} ∈ 𝓝 one :=
    (isOpen_lt continuous_const hc).mem_nhds hc₀
  let Good := {a : X | π a ∈ e.target ∧ π a ∈ Metric.ball (0 : A) ρ ∧
    L a ∈ Metric.ball (0 : A) s ∧ 0 < c a ∧ 0 < c (Φ (L a))}
  have hGood : Good ∈ 𝓝 one := by
    have h₁ := hπT.eventually (e.open_target.mem_nhds htgt)
    have h₂ := hπT.eventually (Metric.ball_mem_nhds (0 : A) hρ)
    have h₃ := hLT.eventually (Metric.ball_mem_nhds (0 : A) hs)
    have h₄ := (hΦT.comp hLT).eventually hcp
    filter_upwards [h₁,h₂,h₃,hcp,h₄] with a ha₁ ha₂ ha₃ ha₄ ha₅
    exact ⟨ha₁,ha₂,ha₃,ha₄,ha₅⟩
  obtain ⟨δ,hδ,hδSub⟩ := Metric.mem_nhds_iff.mp hGood
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r ≤ δ := by dsimp [r]; linarith
  have h2r : 2 * r = δ := by dsimp [r]; ring
  have hSm : ContDiffOn ℝ ∞ L (Metric.ball one (2 * r)) := by
    apply hρAn.contDiffOn_of_completeSpace.comp π.contDiff.contDiffOn
    intro a ha
    rw [h2r] at ha
    exact (hδSub ha).2.1
  obtain ⟨t₀,ht₀,ht₀Sub⟩ := Metric.mem_nhds_iff.mp
    (hΦT.eventually (Metric.ball_mem_nhds one hr))
  let t := min t₀ (s / 2)
  have ht : 0 < t := lt_min ht₀ (half_pos hs)
  have hts : t < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  have hleft (x : A) (hx : ‖x‖ < s) : L (Φ x) = x := by
    have hx' : x ∈ Metric.ball (0 : A) s := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    exact e.left_inv (hsSub hx')
  refine ⟨L,r,t,s,hr,ht,hts,hL0,hSm,hLDiff,?_,?_,?_⟩
  · intro a ha
    obtain ⟨htarget,_,hL,ha₀,hLΦ⟩ := hδSub (Metric.ball_subset_ball hrδ ha)
    have hL' : ‖L a‖ < s := by simpa only [Metric.mem_ball,dist_zero_right] using hL
    exact ⟨hL',ha₀,hLΦ,e.right_inv htarget⟩
  · intro a x hx hxa
    rw [← hxa]
    exact (hleft x hx).symm
  · intro x hx
    have hx' : x ∈ Metric.ball (0 : A) t₀ := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hx.trans_le (min_le_left _ _)
    exact ⟨ht₀Sub hx',hleft x (hx.trans hts)⟩

open scoped ComplexConjugate

open private identityEnd adjointEnd trace matrix equiv op ofOp frame op_identity op_adjoint op_ofOp
  matrix_identity matrix_adjoint matrix_smul trace_matrix trace_entries adjointReal skewPart
  removeTracePart project project_formula determinantPair OriginalSU2 actual_su2_is_fixed
  norm_sq_from_gram inner_trace conjugation conj_adjoint conj_identity conj_norm conj_trace from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

open private actualAdjointExponential_preservesRankTwo from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

private abbrev ModelSU := SU2Model
private abbrev End := ASDWeightedGauge.EndModel
private abbrev Lie := ASDAdjoint.AdjointModel
private abbrev Operator := ModelSU →L[ℂ] ModelSU

private theorem adjoint_twice (a : End) : adjointEnd (adjointEnd a) = a := by
  apply equiv.injective
  change op (adjointEnd (adjointEnd a)) = op a
  rw [op_adjoint,op_adjoint,adjoint_adjoint]

private theorem adjoint_identity : adjointEnd identityEnd = identityEnd := by
  apply equiv.injective
  change op (adjointEnd identityEnd) = op identityEnd
  rw [op_adjoint,op_identity,adjoint_id]

private theorem adjoint_csmul (z : ℂ) (a : End) :
    adjointEnd (z • a) = star z • adjointEnd a := by
  apply equiv.injective
  change op (adjointEnd (z • a)) = star z • op (adjointEnd a)
  simp only [op_adjoint]
  change (z • op a).adjoint = star z • (op a).adjoint
  exact map_smulₛₗ _ _ _

private theorem trace_identity : trace identityEnd = (2 : ℂ) := by
  rw [trace_matrix,matrix_identity,Matrix.trace_fin_two]
  norm_num

private theorem trace_adjoint (a : End) : trace (adjointEnd a) = star (trace a) := by
  rw [trace_matrix,matrix_adjoint,Matrix.trace_conjTranspose,← trace_matrix]

private theorem trace_csmul (z : ℂ) (a : End) : trace (z • a) = z * trace a := by
  rw [trace_matrix,matrix_smul,Matrix.trace_smul,← trace_matrix,smul_eq_mul]

private theorem adjoint_skew (a : End) :
    adjointEnd (skewPart a) = -skewPart a := by
  change adjointReal ((1/2 : ℝ) • (a - adjointEnd a)) = -((1/2 : ℝ) • (a - adjointEnd a))
  rw [map_smul,map_sub]
  change (1/2 : ℝ) • (adjointEnd a - adjointEnd (adjointEnd a)) =
    -((1/2 : ℝ) • (a - adjointEnd a))
  rw [adjoint_twice,← smul_neg,neg_sub]

private theorem tangent_part_mem (a : End) :
    removeTracePart (skewPart a) ∈ ASDAdjoint.adjointSubmodule ModelSU := by
  let b := skewPart a
  let c : ℂ := trace b / 2
  have hb : adjointEnd b = -b := adjoint_skew a
  have hc : star c = -c := by
    have h : star (trace b) = -trace b := by
      rw [← trace_adjoint,hb,map_neg]
    change (starRingEnd ℂ) (trace b / 2) = -(trace b / 2)
    rw [map_div₀,map_ofNat]
    change star (trace b) / 2 = -(trace b / 2)
    rw [h,neg_div]
  change b - c • identityEnd ∈ ASDAdjoint.adjointSubmodule ModelSU
  refine ⟨?_,?_⟩
  · change adjointReal (b - c • identityEnd) = -(b - c • identityEnd)
    rw [map_sub]
    change adjointEnd b - adjointEnd (c • identityEnd) = -(b - c • identityEnd)
    rw [hb,adjoint_csmul,adjoint_identity,hc,neg_smul]
    abel
  · change trace (b - c • identityEnd) = 0
    rw [map_sub,trace_csmul,trace_identity]
    dsimp [c]
    ring

private def tangentPart : End →L[ℝ] Lie :=
  (removeTracePart.comp skewPart).toContinuousLinearMap.codRestrict
    (ASDAdjoint.adjointSubmodule ModelSU) tangent_part_mem

private theorem tangentPart_value (a : End) :
    (tangentPart a).val = removeTracePart (skewPart a) := rfl

private theorem lie_adjoint (x : Lie) : adjointEnd x.val = -x.val :=
  skewAdjoint.mem_iff.mp x.property.1

private theorem lie_trace (x : Lie) : trace x.val = 0 := x.property.2

private theorem tangentPart_fixed (x : Lie) : tangentPart x.val = x := by
  apply Subtype.ext
  rw [tangentPart_value]
  have h : skewPart x.val = x.val := by
    change (1/2 : ℝ) • (x.val - adjointEnd x.val) = x.val
    rw [lie_adjoint,sub_neg_eq_add,← two_smul ℝ,smul_smul]
    norm_num
  rw [h]
  change x.val - ((trace x.val / 2 : ℂ) • identityEnd) = x.val
  rw [lie_trace,zero_div,zero_smul,sub_zero]

private theorem tangentPart_identity : tangentPart identityEnd = 0 := by
  apply Subtype.ext
  change removeTracePart (skewPart identityEnd) = 0
  have h : skewPart identityEnd = 0 := by
    change (1/2 : ℝ) • (identityEnd - adjointEnd identityEnd) = 0
    rw [adjoint_identity,sub_self,smul_zero]
  rw [h,map_zero]

private def scalarPart (a : End) : ℝ := (trace a).re / 2

private theorem scalarPart_identity : scalarPart identityEnd = 1 := by
  change (trace identityEnd).re / 2 = 1
  rw [trace_identity]
  norm_num

private theorem scalarPart_continuous : Continuous scalarPart :=
  (Complex.continuous_re.comp trace.toContinuousLinearMap.continuous).div_const 2

private theorem su_coordinates (a : End) (ha : OriginalSU2 a) :
    a = scalarPart a • identityEnd + (tangentPart a).val := by
  have hp := (actual_su2_is_fixed a ha).2
  change a = project a
  exact hp.symm

private theorem identity_norm : ‖identityEnd‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact norm_sq_from_gram identityEnd 1 (by
    rw [matrix_identity,Matrix.conjTranspose_one,Matrix.one_mul,Complex.ofReal_one,one_smul])

private theorem identity_orthogonal (x : Lie) : inner ℝ identityEnd x.val = 0 := by
  rw [inner_trace,matrix_identity,Matrix.conjTranspose_one,Matrix.one_mul,
    ← trace_matrix,lie_trace,mul_zero]
  rfl

private theorem su_squares (a : End) (ha : OriginalSU2 a) :
    scalarPart a ^ 2 + ‖(tangentPart a).val‖ ^ 2 = 1 := by
  have horth : inner ℝ (scalarPart a • identityEnd) (tangentPart a).val = 0 := by
    rw [real_inner_smul_left,identity_orthogonal,mul_zero]
  have h : ‖scalarPart a • identityEnd + (tangentPart a).val‖ ^ 2 =
      ‖scalarPart a • identityEnd‖ ^ 2 + ‖(tangentPart a).val‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [← su_coordinates a ha, (actual_su2_is_fixed a ha).1, one_pow,
    norm_smul,identity_norm,mul_one,Real.norm_eq_abs,sq_abs] at h
  exact h.symm

private theorem su_positive_coordinates_injective {a b : End}
    (ha : OriginalSU2 a) (hb : OriginalSU2 b) (hpa : 0 < scalarPart a) (hpb : 0 < scalarPart b)
    (h : tangentPart a = tangentPart b) : a = b := by
  have hA := su_squares a ha
  have hB := su_squares b hb
  rw [h] at hA
  have hSq : scalarPart a ^ 2 = scalarPart b ^ 2 := by linarith
  have hScalar : scalarPart a = scalarPart b := (sq_eq_sq₀ hpa.le hpb.le).mp hSq
  calc
    a = scalarPart a • identityEnd + (tangentPart a).val := su_coordinates a ha
    _ = scalarPart b • identityEnd + (tangentPart b).val := by rw [hScalar,h]
    _ = b := (su_coordinates b hb).symm

private def originalExp (x : Lie) : End :=
  ofOp (NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd ModelSU x))

private theorem originalExp_op (x : Lie) :
    op (originalExp x) = NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd ModelSU x) :=
  op_ofOp _

private theorem originalExp_zero : originalExp (0 : Lie) = identityEnd := by
  change ofOp (NormedSpace.exp (0 : Operator)) = _
  rw [NormedSpace.exp_zero]
  rfl

private theorem basis_det_pair (v w : ModelSU) : frame.toBasis.det ![v,w] = determinantPair v w := by
  rw [Module.Basis.det_apply,Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
  change v 0 * w 1 - w 0 * v 1 = _
  exact congrArg (fun z : ℂ => v 0 * w 1 - z) (mul_comm (w 0) (v 1))

private theorem originalExp_su (x : Lie) : OriginalSU2 (originalExp x) := by
  have h := actualAdjointExponential_preservesRankTwo frame x frame.toBasis.det
  constructor
  · intro v w
    rw [originalExp_op]
    exact h.1 v w
  · intro v w
    have hvol := h.2 ![v,w]
    have hargs : (fun i : Fin 2 =>
        NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd ModelSU x) (![v,w] i)) =
        ![op (originalExp x) v,op (originalExp x) w] := by
      funext i
      fin_cases i <;> simp only [originalExp_op] <;> rfl
    rw [hargs,basis_det_pair,basis_det_pair] at hvol
    exact hvol

private abbrev inOperator : Lie →L[ℝ] Operator := ASDAdjoint.AdjointFiber.endInclusion ModelSU
private abbrev outOperator : Operator →L[ℝ] End := equiv.symm.toContinuousLinearMap.restrictScalars ℝ

private theorem originalExp_analytic (x : Lie) : AnalyticAt ℝ originalExp x :=
  (outOperator.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℝ) (inOperator x)).comp
    (inOperator.analyticAt x))

private theorem coordinate_exp_strict_derivative :
    HasStrictFDerivAt (tangentPart ∘ originalExp)
      ((ContinuousLinearEquiv.refl ℝ Lie : Lie ≃L[ℝ] Lie) : Lie →L[ℝ] Lie) 0 := by
  have hExp : HasStrictFDerivAt (NormedSpace.exp : Operator → Operator)
      (ContinuousLinearMap.id ℝ Operator) (inOperator 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have hIn := hExp.comp (0 : Lie) inOperator.hasStrictFDerivAt
  have hOut := (tangentPart.comp outOperator).hasStrictFDerivAt.comp (0 : Lie) hIn
  refine hOut.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change tangentPart (ofOp (op x.val)) = x
  change tangentPart (equiv.symm (equiv x.val)) = x
  rw [equiv.symm_apply_apply]
  exact tangentPart_fixed x

private theorem adjoint_norm (a : End) : ‖adjointEnd a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_trace,inner_trace,matrix_adjoint]
  rw [Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm (matrix a) (matrix a)ᴴ]

private theorem originalExp_neg (x : Lie) : adjointEnd (originalExp x) = originalExp (-x) := by
  apply equiv.injective
  change op (adjointEnd (originalExp x)) = op (originalExp (-x))
  rw [op_adjoint,originalExp_op,originalExp_op]
  change star (NormedSpace.exp (op x.val)) = NormedSpace.exp (-(op x.val))
  rw [NormedSpace.star_exp]
  exact congrArg NormedSpace.exp (congrArg op (lie_adjoint x))

private def lieConjugate (U : ModelSU ≃ₗᵢ[ℂ] ModelSU)
    (hU : OriginalSU2 (ofOp U.toContinuousLinearEquiv.toContinuousLinearMap)) (x : Lie) : Lie := by
  let L := U.toContinuousLinearEquiv
  refine ⟨conjugation L x.val,⟨?_,?_⟩⟩
  · change adjointEnd (conjugation L x.val) = -conjugation L x.val
    rw [conj_adjoint L hU,lie_adjoint,map_neg]
  · change trace (conjugation L x.val) = 0
    rw [conj_trace,lie_trace]

private theorem lieConjugate_norm (U : ModelSU ≃ₗᵢ[ℂ] ModelSU)
    (hU : OriginalSU2 (ofOp U.toContinuousLinearEquiv.toContinuousLinearMap)) (x : Lie) :
    ‖lieConjugate U hU x‖ = ‖x‖ :=
  conj_norm U.toContinuousLinearEquiv hU x.val

private theorem originalExp_conjugate (U : ModelSU ≃ₗᵢ[ℂ] ModelSU)
    (hU : OriginalSU2 (ofOp U.toContinuousLinearEquiv.toContinuousLinearMap)) (x : Lie) :
    originalExp (lieConjugate U hU x) = conjugation U.toContinuousLinearEquiv (originalExp x) := by
  let F := U.conjStarAlgEquiv
  let : NormedAlgebra ℚ Operator := NormedAlgebra.restrictScalars ℚ ℂ _
  have hF : Continuous F := F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  apply equiv.injective
  change op (originalExp (lieConjugate U hU x)) =
    op (conjugation U.toContinuousLinearEquiv (originalExp x))
  rw [originalExp_op]
  have hCon (a : End) : op (conjugation U.toContinuousLinearEquiv a) = F (op a) := by
    apply ContinuousLinearMap.ext
    intro v
    change op (conjugation U.toContinuousLinearEquiv a) v = U (op a (U.symm v))
    rw [show conjugation U.toContinuousLinearEquiv a =
      ofOp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((op a).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) from rfl,op_ofOp]
    rfl
  rw [hCon,originalExp_op]
  change NormedSpace.exp (op (conjugation U.toContinuousLinearEquiv x.val)) =
    F (NormedSpace.exp (op x.val))
  rw [hCon]
  exact (NormedSpace.map_exp F hF (op x.val)).symm

theorem the_original_end_su2_has_its_smooth_equivariant_small_adjoint_logarithm :
    expectedType := by
  have hExpCont : Continuous originalExp :=
    continuous_iff_continuousAt.mpr (fun x => (originalExp_analytic x).continuousAt)
  have hScalar : 0 < scalarPart identityEnd := by rw [scalarPart_identity]; exact zero_lt_one
  obtain ⟨L,r,t,s,hr,ht,hts,hL0,hSmooth,hLD,hNear,hUnique,hExpClose⟩ :=
    small_inverse_data tangentPart originalExp scalarPart identityEnd tangentPart_identity
      originalExp_zero hExpCont (originalExp_analytic 0) scalarPart_continuous hScalar
      coordinate_exp_strict_derivative
  obtain ⟨⟨C,hC,hLip⟩,hBounds⟩ := closed_ball_estimates hr hSmooth
  have hFull (a : End) (ha : a ∈ Metric.ball identityEnd r) (hSU : OriginalSU2 a) :
      originalExp (L a) = a := by
    obtain ⟨_,haPos,hExpPos,hCoord⟩ := hNear a ha
    exact su_positive_coordinates_injective
      (originalExp_su (L a)) hSU hExpPos haPos hCoord
  refine ⟨tangentPart,L,r,t,s,C,hr,ht,hts,hC,fun a => rfl,tangentPart_fixed,
    tangentPart_identity,hL0,originalExp_su,hSmooth,hLD,
    fun a ha => (hNear a ha).1,?_,hExpClose,hLip,hBounds,?_,?_⟩
  · intro a ha hSU
    exact ⟨(hNear a ha).2.1,su_coordinates a hSU,hFull a ha hSU,
      fun x hx heq => hUnique a x hx heq⟩
  · intro U hU a ha hSU
    let Q := conjugation U.toContinuousLinearEquiv
    have hSub : Q (a - identityEnd) = Q a - identityEnd := by
      rw [map_sub]
      exact congrArg (fun b : End => Q a - b) (conj_identity U.toContinuousLinearEquiv)
    have hBall : Q a ∈ Metric.ball identityEnd r := by
      rw [Metric.mem_ball,dist_eq_norm,← hSub,conj_norm U.toContinuousLinearEquiv hU]
      change a ∈ Metric.ball identityEnd r at ha
      rw [Metric.mem_ball,dist_eq_norm] at ha
      exact ha
    let x := lieConjugate U hU (L a)
    have hx : ‖x‖ < s := by
      rw [show x = lieConjugate U hU (L a) from rfl,lieConjugate_norm]
      exact (hNear a ha).1
    have heq : originalExp x = Q a :=
      (originalExp_conjugate U hU (L a)).trans (congrArg Q (hFull a ha hSU))
    exact ⟨hBall,congrArg Subtype.val (hUnique (Q a) x hx heq).symm⟩
  · intro a ha hSU
    have hSub : adjointEnd (a - identityEnd) = adjointEnd a - identityEnd := by
      change adjointReal (a - identityEnd) = _
      rw [map_sub]
      change adjointEnd a - adjointEnd identityEnd = _
      rw [adjoint_identity]
    have hBall : adjointEnd a ∈ Metric.ball identityEnd r := by
      rw [Metric.mem_ball,dist_eq_norm,← hSub,adjoint_norm]
      change a ∈ Metric.ball identityEnd r at ha
      rw [Metric.mem_ball,dist_eq_norm] at ha
      exact ha
    have hx : ‖-L a‖ < s := by rw [norm_neg]; exact (hNear a ha).1
    have heq : originalExp (-L a) = adjointEnd a :=
      (originalExp_neg (L a)).symm.trans (congrArg adjointEnd (hFull a ha hSU))
    exact ⟨hBall,(hUnique (adjointEnd a) (-L a) hx heq).symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsActualSmallAdjointLogarithm
