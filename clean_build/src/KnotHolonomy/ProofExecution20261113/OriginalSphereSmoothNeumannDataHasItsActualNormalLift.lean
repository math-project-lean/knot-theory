import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualOutwardFluxAndTraceBound
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereSmoothNeumannDataHasItsActualNormalLift


open scoped InnerProductSpace

#eval IO.eprintln "B960:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev B : Set X := Metric.ball 0 1
private abbrev K : Set X := Metric.closedBall 0 1
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev M := Lp ℝ 2 σ
private abbrev b := S4StereographicMetric.basis
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) : ℝ := fderiv ℝ f x (b i)
private abbrev normal (f : X → ℝ) (θ : S) : ℝ := fderiv ℝ f (θ : X) (θ : X)
private abbrev lap (f : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, d (d f i) i x

private def cutoff : ContDiffBump (1 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private abbrev lift (h : X → ℝ) (x : X) : ℝ :=
  cutoff ‖x‖ * (‖x‖ - 1) * h (‖x‖⁻¹ • x)

private abbrev annulus : Set X := (fun x : X => ‖x‖) ⁻¹' Icc (3 / 4 : ℝ) (5 / 4)

private theorem annulus_closed : IsClosed annulus :=
  isClosed_Icc.preimage continuous_norm

private theorem annulus_compact : IsCompact annulus := by
  apply (isCompact_closedBall (0 : X) (5 / 4)).of_isClosed_subset annulus_closed
  intro x hx
  change dist x 0 ≤ 5 / 4
  rw [dist_zero_right]
  exact hx.2

private theorem lift_support (h : X → ℝ) : tsupport (lift h) ⊆ annulus := by
  apply closure_minimal _ annulus_closed
  intro x hx
  by_contra hOut
  have hDist : (1 / 4 : ℝ) ≤ dist ‖x‖ 1 := by
    rw [Real.dist_eq]
    by_contra! h
    have h' := abs_lt.mp h
    apply hOut
    change (3 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hCut := cutoff.zero_of_le_dist hDist
  exact hx (by simp only [lift, hCut, zero_mul])

private theorem lift_compact (h : X → ℝ) : HasCompactSupport (lift h) :=
  annulus_compact.of_isClosed_subset (isClosed_tsupport _) (lift_support h)

private theorem lift_smooth {h : X → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (lift h) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hNot : (0 : X) ∉ tsupport (lift h) := by
      intro hIn
      have hLow := (lift_support h hIn).1
      norm_num at hLow
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp hNot
  · have hNorm : ContDiffAt ℝ ∞ (fun y : X => ‖y‖) x := contDiffAt_norm ℝ hx
    have hCut : ContDiff ℝ ∞ (cutoff : ℝ → ℝ) := cutoff.contDiff
    have hRadial : ContDiffAt ℝ ∞ (fun y : X => ‖y‖⁻¹ • y) x :=
      (hNorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    exact ((hCut.contDiffAt.comp x hNorm).mul (hNorm.sub contDiffAt_const)).mul
      (hh.contDiffAt.comp x hRadial)

private theorem unit_norm (θ : S) : ‖(θ : X)‖ = 1 := by
  have h := Metric.mem_sphere.mp θ.property
  simpa only [dist_zero_right] using h

private theorem lift_boundary {h : X → ℝ} (hSmooth : ContDiff ℝ ∞ (lift h)) (θ : S) :
    lift h (θ : X) = 0 ∧ normal (lift h) θ = h (θ : X) := by
  have hθ := unit_norm θ
  refine ⟨by simp only [lift, hθ, sub_self, mul_zero, zero_mul], ?_⟩
  let curve (s : ℝ) : X := (1 + s) • (θ : X)
  have hCurve : HasDerivAt curve (θ : X) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id' 0).const_add 1
    simpa only [one_smul] using hlin.smul_const (θ : X)
  have hDer : HasDerivAt (lift h ∘ curve) (normal (lift h) θ) 0 :=
    ((hSmooth.differentiable (by simp) (θ : X)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hCurve
      (by simp only [curve, add_zero, one_smul])
  have hEq : (lift h ∘ curve) =ᶠ[𝓝 (0 : ℝ)] (fun s => s * h (θ : X)) := by
    filter_upwards [Ioo_mem_nhds (show -(1 / 8 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num)] with s hs
    have hp : 0 < 1 + s := by linarith [hs.1]
    have hNorm : ‖curve s‖ = 1 + s := by
      change ‖(1 + s) • (θ : X)‖ = 1 + s
      rw [norm_smul, Real.norm_of_nonneg hp.le, hθ, mul_one]
    have hInv : ‖curve s‖⁻¹ • curve s = (θ : X) := by
      rw [hNorm]
      change (1 + s)⁻¹ • ((1 + s) • (θ : X)) = (θ : X)
      rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    have hCut : cutoff (1 + s) = 1 := by
      apply cutoff.one_of_mem_closedBall
      change dist (1 + s) 1 ≤ (1 / 8 : ℝ)
      rw [Real.dist_eq, show 1 + s - 1 = s by ring]
      exact abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    change cutoff ‖curve s‖ * (‖curve s‖ - 1) * h (‖curve s‖⁻¹ • curve s) = _
    rw [hInv, hNorm, hCut]
    ring
  have hLine : HasDerivAt (fun s : ℝ => s * h (θ : X)) (h (θ : X)) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (h (θ : X))
  exact hDer.deriv.symm.trans (hLine.congr_of_eventuallyEq hEq).deriv

#eval IO.eprintln "B960:EXACT_RADIAL_LIFT_AND_NORMAL:NOT_PASS"

private abbrev grad (f : X → ℝ) (x : X) : X :=
  ∑ i : Fin 4, d f i x • b i

private theorem read_c1 {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ 1 (d f i) :=
  (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem grad_c1 {f : X → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (grad f) :=
  ContDiff.sum (fun i _ => (read_c1 hf i).smul contDiff_const)

private theorem inner_basis (i j : Fin 4) : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  have ho := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal
  simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
    (orthonormal_iff_ite.mp ho i j)

private theorem lap_from_grad {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x : X) :
    (∑ j : Fin 4, inner ℝ (fderiv ℝ (grad f) x (b j)) (b j)) = lap f x := by
  have hD : fderiv ℝ (grad f) x = ∑ i : Fin 4, (fderiv ℝ (d f i) x).smulRight (b i) :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((read_c1 hf i).differentiable one_ne_zero x).hasFDerivAt.smul_const (b i))).fderiv
  have hDiag (j : Fin 4) : inner ℝ (fderiv ℝ (grad f) x (b j)) (b j) = d (d f j) j x := by
    rw [hD]
    simp only [sum_apply, sum_inner, ContinuousLinearMap.smulRight_apply,
      real_inner_smul_left, inner_basis, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
  exact Finset.sum_congr rfl (fun j _ => hDiag j)

private theorem normal_from_grad (f : X → ℝ) (θ : S) :
    inner ℝ (grad f (θ : X)) (θ : X) = normal f θ := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hExpansion : ∑ i : Fin 4, inner ℝ (b i) (θ : X) • b i = (θ : X) := by
    simpa only [e, EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      e.sum_repr' (θ : X)
  have hApply : (∑ i : Fin 4, inner ℝ (b i) (θ : X) * d f i (θ : X)) = normal f θ := by
    simpa only [map_sum, map_smul, smul_eq_mul, d, normal] using
      congrArg (fun w : X => fderiv ℝ f (θ : X) w) hExpansion
  simp only [grad, sum_inner, real_inner_smul_left]
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans hApply

private theorem volume_flux {h : X → ℝ} (hs : ContDiff ℝ ∞ (lift h))
    (hn : ∀ θ : S, normal (lift h) θ = h (θ : X)) :
    (∫ x, lap (lift h) x ∂μ) = ∫ θ : S, h (θ : X) ∂σ := by
  have hActual := (OriginalUnitBallHasItsActualOutwardFluxAndTraceBound.the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure.2.2.2
    univ isOpen_univ (subset_univ K)).1 (grad (lift h)) (grad_c1 hs).contDiffOn
  calc
    _ = ∫ x, ∑ j : Fin 4, inner ℝ (fderiv ℝ (grad (lift h)) x (b j)) (b j) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => (lap_from_grad hs x).symm)
    _ = ∫ θ : S, inner ℝ (grad (lift h) (θ : X)) (θ : X) ∂σ := hActual.2.2
    _ = _ := integral_congr_ae (Eventually.of_forall fun θ =>
      (normal_from_grad (lift h) θ).trans (hn θ))

#eval IO.eprintln "B960:SAME_VOLUME_AND_SPHERE_FLUX:NOT_PASS"

private def SmoothCore : Set A := {a | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧
  ((a 0 : F) : X → ℝ) =ᵐ[μ] f ∧
  ∀ i : Fin 4, ((a i.succ : F) : X → ℝ) =ᵐ[μ] d f i}

private def TraceReads (H : Submodule ℝ A) (T : H →L[ℝ] M) : Prop :=
  ∀ (v : H) (g : X → ℝ), ContDiff ℝ ∞ g →
    ((v.val 0 : F) : X → ℝ) =ᵐ[μ] g →
    (∀ i : Fin 4, ((v.val i.succ : F) : X → ℝ) =ᵐ[μ] d g i) →
    ((T v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => g (θ : X))

private theorem trace_unique (H : Submodule ℝ A) (hH : (H : Set A) = closure SmoothCore)
    (T T₀ : H →L[ℝ] M) (hT : TraceReads H T) (hT₀ : TraceReads H T₀) : T = T₀ := by
  let core : Set H := {v | v.val ∈ SmoothCore}
  have hImg : ((↑) : H → A) '' core = SmoothCore := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hw
      have hwH : w ∈ (H : Set A) := by
        rw [hH]
        exact subset_closure hw
      exact ⟨⟨w, hwH⟩, hw, rfl⟩
  have hDense : Dense core := by
    intro v
    apply closure_subtype.mpr
    rw [hImg, ← hH]
    exact v.property
  have hCore : core ⊆ {v : H | T v = T₀ v} := by
    intro v hv
    obtain ⟨g, hg, h0, hd⟩ := hv
    apply Lp.ext
    exact (hT v g hg h0 hd).trans (hT₀ v g hg h0 hd).symm
  apply ContinuousLinearMap.ext
  intro v
  exact closure_minimal hCore (isClosed_eq T.continuous T₀.continuous) (hDense v)

private theorem actual_load {h : X → ℝ} (hs : ContDiff ℝ ∞ (lift h))
    (hn : ∀ θ : S, normal (lift h) θ = h (θ : X))
    (H : Submodule ℝ A) (T : H →L[ℝ] M) (hH : (H : Set A) = closure SmoothCore)
    (hT : TraceReads H T) (v : H) :
    (∑ i : Fin 4, ∫ x, d (lift h) i x * (v.val i.succ : F) x ∂μ) =
      (∫ θ : S, h (θ : X) * (T v : M) θ ∂σ) -
      (∫ x, lap (lift h) x * (v.val 0 : F) x ∂μ) := by
  obtain ⟨T₀, _, hReads, hGreen⟩ :=
    OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity.the_same_unit_ball_H1_core_has_actual_trace_and_first_green_identity
      H hH
  have hSame := trace_unique H hH T T₀ hT hReads
  have hLift : ContDiffOn ℝ 2 (lift h) (univ : Set X) := (hs.of_le (by simp)).contDiffOn
  have hExact := (hGreen univ isOpen_univ (subset_univ K) (lift h) hLift v).2.2.2
  rw [← hSame] at hExact
  simpa only [hn] using hExact

#eval IO.eprintln "B960:DENSE_SAME_TRACE_AND_LOAD:NOT_PASS"

set_option linter.unusedVariables false in
theorem the_original_sphere_data_have_their_smooth_normal_lift_and_weak_load :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let K := Metric.closedBall (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let σ : Measure S := (volume : Measure E4).toSphere;
  let M := Lp ℝ 2 σ;
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  ∃ χ : ContDiffBump (1 : ℝ),
    χ.rIn = 1/8 ∧ χ.rOut = 1/4 ∧
    let lift := fun (h : E4 → ℝ) (x : E4) =>
      χ ‖x‖ * (‖x‖-1) * h (‖x‖⁻¹ • x);
    ∀ h : E4 → ℝ, ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ (lift h) ∧ HasCompactSupport (lift h) ∧
      (∀ θ : S, lift h (θ : E4) = 0 ∧ normal (lift h) θ = h (θ : E4)) ∧
      (∫ x : E4, lap (lift h) x ∂μ) = (∫ θ : S, h (θ : E4) ∂σ) ∧
      ∀ (H : Submodule ℝ A) (trace : H →L[ℝ] M), (H : Set A) = closure Smooth →
        (∀ (v : H) (g : E4 → ℝ), ContDiff ℝ ∞ g →
          ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] g →
          (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d g i) →
          ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => g (θ : E4))) →
        ∀ v : H,
          (∑ i : Fin 4, ∫ x : E4, d (lift h) i x * (v.val i.succ : F) x ∂μ) =
            (∫ θ : S, h (θ : E4) * (trace v : M) θ ∂σ) -
            (∫ x : E4, lap (lift h) x * (v.val 0 : F) x ∂μ)
:= by
  refine ⟨cutoff, rfl, rfl, ?_⟩
  intro _originalLift h hh
  have hs := lift_smooth hh
  have hB := lift_boundary hs
  have hn (θ : S) := (hB θ).2
  exact ⟨hs, lift_compact h, hB, volume_flux hs hn, actual_load hs hn⟩

#eval IO.eprintln "B960:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalSphereSmoothNeumannDataHasItsActualNormalLift

