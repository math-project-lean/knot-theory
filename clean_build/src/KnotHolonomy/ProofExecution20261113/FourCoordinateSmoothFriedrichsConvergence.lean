import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderBound
import KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFormalAdjoint
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsPointwiseIdentity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators BoundedContinuousFunction InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothFriedrichsConvergence

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B335:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_06459bd79a5d_B335_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B335" then
    IO.FS.withFile "B335_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev μ : Measure E4 := volume
private abbrev L2 := Lp Coordinates 2 μ
private abbrev Coefficient := BoundedContinuousFunction E4 Operator

private abbrev direction (i : Fin 4) (f : E4 → Coordinates) (x : E4) : Coordinates :=
  fderiv ℝ f x (basis i)

private abbrev applyOperator (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (v : E4 → Coordinates) (x : E4) : Coordinates :=
  (∑ i : Fin 4, A i x (direction i v x)) + B x (v x)

private abbrev formalAdjoint (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (fun y => (A i y).adjoint (φ y)) x) + (B x).adjoint (φ x)

private theorem inner_integrable_swap {f g : E4 → Coordinates}
    (h : Integrable (fun x : E4 => inner ℂ (f x) (g x)) μ) :
    Integrable (fun x : E4 => inner ℂ (g x) (f x)) μ :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp h).congr
    (Eventually.of_forall (fun x => inner_conj_symm (g x) (f x)))

private theorem inner_integral_swap (f g : E4 → Coordinates) :
    (∫ x : E4, inner ℂ (g x) (f x) ∂μ) =
      Complex.conjCLE (∫ x : E4, inner ℂ (f x) (g x) ∂μ) := by
  rw [← Complex.conjCLE.integral_comp_comm]
  exact integral_congr_ae (Eventually.of_forall (fun x => (inner_conj_symm (g x) (f x)).symm))

private theorem smooth_weak_direction (v : E4 → Coordinates) (hv : ContDiff ℝ ∞ v) (i : Fin 4)
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) (hφCompact : HasCompactSupport φ) :
    Integrable (fun x : E4 => inner ℂ (direction i v x) (φ x)) μ ∧
    Integrable (fun x : E4 => inner ℂ (v x) (direction i φ x)) μ ∧
    (∫ x : E4, inner ℂ (direction i v x) (φ x) ∂μ) =
      -(∫ x : E4, inner ℂ (v x) (direction i φ x) ∂μ) := by
  let A (j : Fin 4) (_ : E4) : Operator :=
    if j = i then ContinuousLinearMap.id ℂ Coordinates else 0
  let B (_ : E4) : Operator := 0
  have hA (j : Fin 4) : ContDiff ℝ ∞ (A j) := contDiff_const
  have hB : ContDiff ℝ ∞ B := contDiff_const
  have hDirect : applyOperator A B v = direction i v := by
    funext x
    change (∑ j : Fin 4, A j x (direction j v x)) + (0 : Operator) (v x) = _
    simp only [zero_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [A]
    · intro j _ hj
      simp [A, hj]
    · simp
  have hAdjointTerm (j : Fin 4) :
      (fun y : E4 => (A j y).adjoint (φ y)) =
        if j = i then φ else fun _ : E4 => (0 : Coordinates) := by
    by_cases hj : j = i <;> funext y <;>
      simp [A, hj, ← ContinuousLinearMap.star_eq_adjoint]
  have hAdjoint : formalAdjoint A B φ = fun x : E4 => -direction i φ x := by
    funext x
    have hAdjointZero : (0 : Operator).adjoint = 0 := by
      simp [← ContinuousLinearMap.star_eq_adjoint]
    change -(∑ j : Fin 4, direction j (fun y => (A j y).adjoint (φ y)) x) +
      (0 : Operator).adjoint (φ x) = -direction i φ x
    simp only [hAdjointZero, zero_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · rw [hAdjointTerm i, if_pos rfl]
    · intro j _ hj
      rw [hAdjointTerm j, if_neg hj]
      simp [direction]
    · simp
  have hGreen :
      Integrable (fun x : E4 => inner ℂ (φ x) (applyOperator A B v x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (formalAdjoint A B φ x) (v x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (applyOperator A B v x) ∂μ) =
        ∫ x : E4, inner ℂ (formalAdjoint A B φ x) (v x) ∂μ :=
    FourCoordinateDiracFormalAdjoint.original_euclidean_dirac_formal_adjoint
      A B hA hB v φ hv hφ hφCompact
  rw [hDirect, hAdjoint] at hGreen
  simp only [inner_neg_left, integral_neg] at hGreen
  have hInt : Integrable (fun x : E4 => inner ℂ (direction i φ x) (v x)) μ := by
    have h := hGreen.2.1.neg
    change Integrable (fun x : E4 => -(-inner ℂ (direction i φ x) (v x))) μ at h
    simpa only [neg_neg] using h
  refine ⟨inner_integrable_swap hGreen.1, inner_integrable_swap hInt, ?_⟩
  rw [inner_integral_swap φ (direction i v), inner_integral_swap (direction i φ) v,
    hGreen.2.2, map_neg]

run_cmd recordBoundary "ACTUAL_DIRECTIONAL_WEAK_TEST_FROM_GREEN_END"

private abbrev l2Average (k : E4 → ℝ) (T : E4 → L2 →ₗᵢ[ℝ] L2)
    (ε : ℝ) (u : L2) : L2 :=
  ∫ z : E4, k z • T (ε • z) u ∂μ

private abbrev pointAverage (k : E4 → ℝ) (ε : ℝ) (u : E4 → Coordinates) (x : E4) :
    Coordinates :=
  ∫ z : E4, k z • u (x - ε • z) ∂μ

private theorem average_ae (k : E4 → ℝ) (T : E4 → L2 →ₗᵢ[ℝ] L2)
    (hk : ContDiff ℝ ∞ k) (hkBall : tsupport k ⊆ Metric.closedBall (0 : E4) 1)
    (hT : ∀ (z : E4) (u : L2), (fun x : E4 => T z u x) =ᵐ[μ] fun x : E4 => u (x - z))
    (hTCont : ∀ u : L2, Continuous (fun z : E4 => T z u))
    (K : Set E4) (hK : IsCompact K) (u : E4 → Coordinates) (hu : MemLp u 2 μ)
    (hSupport : Function.support u ⊆ K) (ε : ℝ) (hε : 0 < ε) :
    (fun x : E4 => l2Average k T ε (hu.toLp u) x) =ᵐ[μ] pointAverage k ε u := by
  obtain ⟨_, _, _, hMem, hValue⟩ :=
    S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
      k T hk hkBall hT hTCont K u hu ε hK hSupport hε
  have hAvg : hMem.toLp (pointAverage k ε u) = l2Average k T ε (hu.toLp u) := hValue
  rw [← hAvg]
  exact hMem.coeFn_toLp

private theorem coefficient_combination_ae
    (M : Coefficient →L[ℂ] (L2 →L[ℂ] L2))
    (hM : ∀ (a : Coefficient) (u : L2), (fun x : E4 => M a u x) =ᵐ[μ] fun x => a x (u x))
    (a : Fin 4 → Coefficient) (c : Coefficient)
    (u : Fin 4 → L2) (v g : L2)
    (du : Fin 4 → E4 → Coordinates) (rv rg : E4 → Coordinates)
    (hu : ∀ i, (fun x : E4 => u i x) =ᵐ[μ] du i)
    (hv : (fun x : E4 => v x) =ᵐ[μ] rv) (hg : (fun x : E4 => g x) =ᵐ[μ] rg) :
    (fun x : E4 => ((∑ i : Fin 4, M (a i) (u i)) + M c v - g) x) =ᵐ[μ]
      fun x => (∑ i : Fin 4, a i x (du i x)) + c x (rv x) - rg x := by
  let principal (i : Fin 4) := M (a i) (u i)
  let lower := M c v
  have hPrincipal (i : Fin 4) :
      (fun x : E4 => principal i x) =ᵐ[μ] fun x : E4 => a i x (du i x) :=
    (hM (a i) (u i)).trans ((hu i).mono (fun x hx => congrArg (a i x) hx))
  have hAll : ∀ᵐ x ∂μ, ∀ i : Fin 4, principal i x = a i x (du i x) :=
    Filter.eventually_all.mpr hPrincipal
  have hLower : (fun x : E4 => lower x) =ᵐ[μ] fun x : E4 => c x (rv x) :=
    (hM c v).trans (hv.mono (fun x hx => congrArg (c x) hx))
  filter_upwards [Lp.coeFn_sub ((∑ i : Fin 4, principal i) + lower) g,
    Lp.coeFn_add (∑ i : Fin 4, principal i) lower,
    Lp.coeFn_fun_finsetSum Finset.univ principal, hAll, hLower, hg]
    with x hSub hAdd hSum hPx hLx hGx
  change (((∑ i : Fin 4, principal i) + lower) - g) x =
    ((∑ i : Fin 4, principal i) + lower) x - g x at hSub
  change ((∑ i : Fin 4, principal i) + lower) x =
    (∑ i : Fin 4, principal i) x + lower x at hAdd
  change (∑ i : Fin 4, principal i) x = ∑ i : Fin 4, principal i x at hSum
  change (((∑ i : Fin 4, principal i) + lower) - g) x =
    (∑ i : Fin 4, a i x (du i x)) + c x (rv x) - rg x
  rw [hSub, hAdd, hSum, hLx, hGx]
  exact congrArg (fun t : Coordinates => t + c x (rv x) - rg x)
    (Finset.sum_congr rfl (fun i _ => hPx i))

run_cmd recordBoundary "ACTUAL_L2_AVERAGE_AND_MULTIPLIER_REPRESENTATIVES_END"

theorem original_smooth_friedrichs_remainder_l2_limit :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    let H := Lp C 2 μ;
    let A := BoundedContinuousFunction E4 (C →L[ℂ] C);
    ∀ (k : E4 → ℝ) (T : E4 → H →ₗᵢ[ℝ] H),
      ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
      (∀ (z : E4) (u : H), (fun x : E4 => T z u x) =ᵐ[μ] fun x : E4 => u (x - z)) →
      (∀ u : H, Continuous (fun z : E4 => T z u)) →
      (∀ u : H, Tendsto (fun ε : ℝ => ∫ z : E4, k z • T (ε • z) u ∂μ) (𝓝 (0 : ℝ)) (𝓝 u)) →
    ∀ (a : Fin 4 → A) (c : A), (∀ i : Fin 4, ContDiff ℝ ∞ (a i)) → ContDiff ℝ ∞ c →
    ∀ v : E4 → C, ContDiff ℝ ∞ v → HasCompactSupport v →
      let Dk := fun (i : Fin 4) (z : E4) => fderiv ℝ k z (basis i);
      let r := fun (ε : ℝ) (i : Fin 4) (x z : E4) =>
        (Dk i z / ε) • (a i x - a i (x - ε • z)) (v (x - ε • z)) +
          k z • (fderiv ℝ (a i) (x - ε • z) (basis i)) (v (x - ε • z));
      let r0 := fun (ε : ℝ) (x z : E4) =>
        k z • (c x - c (x - ε • z)) (v (x - ε • z));
      ∃ F : ℝ → H, Tendsto F (𝓝 (0 : ℝ)) (𝓝 0) ∧ ∀ (ε : ℝ), 0 < ε →
        (fun x : E4 => F ε x) =ᵐ[μ] fun x : E4 =>
          (∑ i : Fin 4, ∫ z : E4, r ε i x z ∂μ) + ∫ z : E4, r0 ε x z ∂μ := by
  intro C measure H A k T hk hkCompact hkBall hT hTCont hApprox a c ha hc v hv hvCompact Dk r r0
  let K := tsupport v
  let dv (i : Fin 4) := direction i v
  let g := applyOperator (fun i x => a i x) (fun x => c x) v
  have hK : IsCompact K := hvCompact
  have hDvCont (i : Fin 4) : Continuous (dv i) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDvSupport (i : Fin 4) : Function.support (dv i) ⊆ K :=
    (subset_tsupport (dv i)).trans (tsupport_fderiv_apply_subset ℝ (basis i))
  have hDvCompact (i : Fin 4) : HasCompactSupport (dv i) := hvCompact.fderiv_apply ℝ (basis i)
  have hgCont : Continuous g :=
    (continuous_finsetSum Finset.univ (fun i _ => (ha i).continuous.clm_apply (hDvCont i))).add
      (hc.continuous.clm_apply hv.continuous)
  have hgSupport : Function.support g ⊆ K := by
    intro x hx
    by_contra hOutside
    have hvZero : v x = 0 := image_eq_zero_of_notMem_tsupport hOutside
    have hDvZero (i : Fin 4) : dv i x = 0 := by
      by_contra hNonzero
      exact hOutside (hDvSupport i hNonzero)
    apply hx
    change (∑ i : Fin 4, a i x (dv i x)) + c x (v x) = 0
    simp only [hDvZero, hvZero, map_zero, Finset.sum_const_zero, add_zero]
  have hgCompact : HasCompactSupport g :=
    hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal hgSupport (isClosed_tsupport v))
  have hvMem : MemLp v 2 μ := hv.continuous.memLp_of_hasCompactSupport hvCompact
  have hdvMem (i : Fin 4) : MemLp (dv i) 2 μ :=
    (hDvCont i).memLp_of_hasCompactSupport (hDvCompact i)
  have hgMem : MemLp g 2 μ := hgCont.memLp_of_hasCompactSupport hgCompact
  let V : L2 := hvMem.toLp v
  let U (i : Fin 4) : L2 := (hdvMem i).toLp (dv i)
  let G : L2 := hgMem.toLp g
  obtain ⟨M, _, hM, _⟩ := FourCoordinateFriedrichsRemainderBound.original_friedrichs_principal_remainder_l2_bound
  let F (ε : ℝ) : L2 :=
    (∑ i : Fin 4, M (a i) (l2Average k T ε (U i))) + M c (l2Average k T ε V) -
      l2Average k T ε G
  have hLimitZero : (∑ i : Fin 4, M (a i) (U i)) + M c V - G = 0 := by
    apply Lp.ext
    have hRepr := coefficient_combination_ae M hM a c U V G dv v g
      (fun i => (hdvMem i).coeFn_toLp) hvMem.coeFn_toLp hgMem.coeFn_toLp
    filter_upwards [hRepr, Lp.coeFn_zero Coordinates 2 μ] with x hx hZero
    change ((∑ i : Fin 4, M (a i) (U i)) + M c V - G) x = (0 : L2) x
    change (0 : L2) x = 0 at hZero
    rw [hx, hZero]
    exact sub_self (g x)
  have hPrincipal : Tendsto (fun ε : ℝ => ∑ i : Fin 4, M (a i) (l2Average k T ε (U i)))
      (𝓝 0) (𝓝 (∑ i : Fin 4, M (a i) (U i))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      ((M (a i)).continuous.tendsto (U i)).comp (hApprox (U i))
  have hLower : Tendsto (fun ε : ℝ => M c (l2Average k T ε V)) (𝓝 0) (𝓝 (M c V)) :=
    ((M c).continuous.tendsto V).comp (hApprox V)
  have hConverges : Tendsto F (𝓝 0) (𝓝 ((∑ i : Fin 4, M (a i) (U i)) + M c V - G)) :=
    (hPrincipal.add hLower).sub (hApprox G)
  refine ⟨F, hLimitZero ▸ hConverges, ?_⟩
  intro ε hε
  have hAverage := average_ae k T hk hkBall hT hTCont K hK
  have hU (i : Fin 4) :
      (fun x : E4 => l2Average k T ε (U i) x) =ᵐ[μ] pointAverage k ε (dv i) :=
    hAverage (dv i) (hdvMem i) (hDvSupport i) ε hε
  have hV : (fun x : E4 => l2Average k T ε V x) =ᵐ[μ] pointAverage k ε v :=
    hAverage v hvMem (subset_tsupport v) ε hε
  have hG : (fun x : E4 => l2Average k T ε G x) =ᵐ[μ] pointAverage k ε g :=
    hAverage g hgMem hgSupport ε hε
  have hDerivative (i : Fin 4) (x : E4) :
      fderiv ℝ (pointAverage k ε v) x (basis i) = pointAverage k ε (dv i) x :=
    S4FourCoordinateMollifierWeakDerivative.four_coordinate_mollification_commutes_with_weak_derivative
      k hk hkCompact v (dv i) i hvMem (hdvMem i) (smooth_weak_direction v hv i) ε hε x
  have hWeak (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) (hφCompact : HasCompactSupport φ) :
      Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (formalAdjoint (fun i y => a i y) (fun y => c y) φ x) (v x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) =
        ∫ x : E4, inner ℂ (formalAdjoint (fun i y => a i y) (fun y => c y) φ x) (v x) ∂μ :=
    FourCoordinateDiracFormalAdjoint.original_euclidean_dirac_formal_adjoint
      (fun i y => a i y) (fun y => c y) ha hc v φ hv hφ hφCompact
  have hNative := FourCoordinateFriedrichsPointwiseIdentity.original_weak_dirac_mollifier_commutator_identity
    (fun i y => a i y) (fun y => c y) ha hc v g hvMem hgMem hWeak k hk hkCompact ε hε
  have hRepr := coefficient_combination_ae M hM a c
    (fun i => l2Average k T ε (U i)) (l2Average k T ε V) (l2Average k T ε G)
    (fun i => pointAverage k ε (dv i)) (pointAverage k ε v) (pointAverage k ε g) hU hV hG
  refine hRepr.trans (Eventually.of_forall fun x => ?_)
  have hEq : (∑ i : Fin 4, a i x (fderiv ℝ (pointAverage k ε v) x (basis i))) +
      c x (pointAverage k ε v x) =
        pointAverage k ε g x + (∑ i : Fin 4, ∫ z : E4, r ε i x z ∂μ) +
          ∫ z : E4, r0 ε x z ∂μ :=
    (hNative x).2.2
  simp only [hDerivative] at hEq
  change (∑ i : Fin 4, a i x (pointAverage k ε (dv i) x)) + c x (pointAverage k ε v x) -
    pointAverage k ε g x = (∑ i : Fin 4, ∫ z : E4, r ε i x z ∂μ) + ∫ z : E4, r0 ε x z ∂μ
  rw [hEq]
  abel

run_cmd recordBoundary "EXACT_SMOOTH_FRIEDRICHS_STRONG_CONVERGENCE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothFriedrichsConvergence

set_option linter.ambiguousOpen false
