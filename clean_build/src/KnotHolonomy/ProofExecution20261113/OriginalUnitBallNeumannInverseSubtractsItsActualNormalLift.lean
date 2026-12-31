import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallFullWeakDomainHasItsActualNeumannInverse
import KnotHolonomy.ProofExecution20261113.OriginalSphereSmoothNeumannDataHasItsActualNormalLift

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseSubtractsItsActualNormalLift

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B967:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_PUBLISHED_NEUMANN_AND_LIFT"

private abbrev X := S4StereographicMetric.E4
private abbrev B := Metric.ball (0 : X) 1
private abbrev K := Metric.closedBall (0 : X) 1
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev m : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 m
private abbrev M := Lp ℝ 2 σ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev Data := WithLp 2 (F × M)
private abbrev b := S4StereographicMetric.basis
private abbrev d (u : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ u x (b i)
private abbrev lap (u : X → ℝ) (x : X) := ∑ i : Fin 4, d (d u i) i x

private def Smooth : Set A := {a | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧
  ((a 0 : F) : X → ℝ) =ᵐ[m] f ∧ ∀ i : Fin 4, ((a i.succ : F) : X → ℝ) =ᵐ[m] d f i}

private def Compatible : Set Data := {a |
  (∫ x, ((WithLp.ofLp a).1 : F) x ∂m) = ∫ θ, ((WithLp.ofLp a).2 : M) θ ∂σ}

private abbrev pair {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    (a b : Lp ℝ 2 η) := ∫ x, a x * b x ∂η

private abbrev weakTest {H : Submodule ℝ A} (trace : H →L[ℝ] M) (e : Data) (u v : H) :=
  (∑ i : Fin 4, pair (u.val i.succ) (v.val i.succ)) =
    pair (WithLp.ofLp e).2 (trace v) - pair (WithLp.ofLp e).1 (v.val 0)

private theorem ball_finite : m univ < ⊤ := by
  rw [Measure.restrict_apply_univ]
  exact measure_ball_lt_top

private theorem ball_memLp {f : X → ℝ} (hf : Continuous f) : MemLp f 2 m := by
  let _ : IsFiniteMeasure m := ⟨ball_finite⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hf.continuousOn
  apply (memLp_const C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private theorem d_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d f i) :=
  (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem lap_memLp {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : MemLp (lap f) 2 m :=
  ball_memLp (continuous_finsetSum _ (fun i _ => (d_smooth (d_smooth hf i) i).continuous))

private theorem smooth_jet (H : Submodule ℝ A) (hH : (H : Set A) = closure Smooth)
    (f : X → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ ell : H, ((ell.val 0 : F) : X → ℝ) =ᵐ[m] f ∧
      ∀ i : Fin 4, ((ell.val i.succ : F) : X → ℝ) =ᵐ[m] d f i := by
  let hf₀ := ball_memLp hf.continuous
  let hfd (i : Fin 4) := ball_memLp (d_smooth hf i).continuous
  let a : A := WithLp.toLp 2 ((Fin.cases (hf₀.toLp f) (fun i => (hfd i).toLp (d f i))) : Fin 5 → F)
  have h0 : ((a 0 : F) : X → ℝ) =ᵐ[m] f := hf₀.coeFn_toLp
  have hi (i : Fin 4) : ((a i.succ : F) : X → ℝ) =ᵐ[m] d f i := (hfd i).coeFn_toLp
  have hMem : a ∈ H := by
    change a ∈ (H : Set A)
    rw [hH]
    exact subset_closure ⟨f, hf, h0, hi⟩
  exact ⟨⟨a,hMem⟩, h0, hi⟩

private theorem pair_read {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    {a : Lp ℝ 2 η} {f : Ω → ℝ} (h : (a : Ω → ℝ) =ᵐ[η] f) (c : Lp ℝ 2 η) :
    pair a c = ∫ x, f x * c x ∂η := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

private theorem pair_sub {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    (a b c : Lp ℝ 2 η) : pair (a-b) c = pair a c - pair b c := by
  have hIntA := (Lp.memLp a).integrable_mul (Lp.memLp c)
  have hIntB := (Lp.memLp b).integrable_mul (Lp.memLp c)
  calc
    _ = ∫ x, (a x * c x - b x * c x) ∂η := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub a b] with x hx
      change (a - b) x = a x - b x at hx
      rw [hx, sub_mul]
    _ = _ := integral_sub hIntA hIntB

private theorem pair_zero {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    (c : Lp ℝ 2 η) : pair (0 : Lp ℝ 2 η) c = 0 := by
  rw [pair_read (Lp.coeFn_zero ℝ 2 η) c]
  simp

private theorem ball_integral_sub (a b : F) :
    (∫ x, (a - b) x ∂m) = (∫ x, a x ∂m) - (∫ x, b x ∂m) := by
  let _ : IsFiniteMeasure m := ⟨ball_finite⟩
  rw [integral_congr_ae (Lp.coeFn_sub a b)]
  exact integral_sub ((Lp.memLp a).integrable (by norm_num)) ((Lp.memLp b).integrable (by norm_num))

run_cmd recordBoundary "SAME_LIFT_JET_AND_COMPATIBLE_BODY"

private theorem subtract_lift (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ)
    (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M) (P : Submodule ℝ Data)
    (inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap)
    (hH : (H : Set A) = closure Smooth)
    (hConstAvg : ∀ t : ℝ, avg (constant t) = t)
    (hConstGrad : ∀ (t : ℝ) (i : Fin 4), (constant t).val i.succ = 0)
    (hTrace : ∀ (x : H) (f : X → ℝ), ContDiff ℝ ∞ f → ((x.val 0 : F) : X → ℝ) =ᵐ[m] f →
      (∀ i : Fin 4, ((x.val i.succ : F) : X → ℝ) =ᵐ[m] d f i) →
      ((trace x : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : X)))
    (hP : (P : Set Data) = Compatible)
    (hSolve : ∀ (a : P) (φ : H), weakTest trace a.val (inverse a).val φ)
    (hUnique : ∀ (a : P) (u : H), avg u = 0 →
      (∀ φ : H, weakTest trace a.val u φ) → u = (inverse a).val)
    (d₀ : P) (lift : X → ℝ) (hSmooth : ContDiff ℝ ∞ lift) (hZero : ∀ θ : S, lift (θ : X) = 0)
    (hFlux : (∫ x, lap lift x ∂m) = ∫ θ, ((WithLp.ofLp d₀.val).2 : M) θ ∂σ)
    (hLoad : ∀ φ : H, (∑ i : Fin 4, ∫ x, d lift i x * (φ.val i.succ : F) x ∂m) =
      pair (WithLp.ofLp d₀.val).2 (trace φ) - ∫ x, lap lift x * (φ.val 0 : F) x ∂m) :
    ∃ (ell : H) (lapLift : F) (e : P),
      ((ell.val 0 : F) : X → ℝ) =ᵐ[m] lift ∧
      (∀ i : Fin 4, ((ell.val i.succ : F) : X → ℝ) =ᵐ[m] d lift i) ∧
      (lapLift : X → ℝ) =ᵐ[m] lap lift ∧ trace ell = 0 ∧
      (WithLp.ofLp e.val).1 = (WithLp.ofLp d₀.val).1 - lapLift ∧
      (WithLp.ofLp e.val).2 = 0 ∧
      let v : H := (inverse d₀).val - ell;
      (∀ φ : H, weakTest trace e.val v φ) ∧ (inverse e).val + constant (avg v) = v := by
  obtain ⟨ell, hell, hGrad⟩ := smooth_jet H hH lift hSmooth
  let hℓ := lap_memLp hSmooth
  let lapLift := hℓ.toLp (lap lift)
  have hLap : (lapLift : X → ℝ) =ᵐ[m] lap lift := hℓ.coeFn_toLp
  have hZ : trace ell = 0 := by
    apply Lp.ext
    filter_upwards [hTrace ell lift hSmooth hell hGrad, Lp.coeFn_zero ℝ 2 σ] with θ hθ h0
    rw [hθ, h0, hZero]
    rfl
  let f : F := (WithLp.ofLp d₀.val).1
  let g : M := (WithLp.ofLp d₀.val).2
  let re : Data := WithLp.toLp 2 (f-lapLift, (0 : M))
  have hOld : (∫ x, f x ∂m) = ∫ θ, g θ ∂σ := by
    have h := d₀.property
    change d₀.val ∈ (P : Set Data) at h
    rw [hP] at h
    exact h
  have hC : re ∈ P := by
    change re ∈ (P : Set Data)
    rw [hP]
    change (∫ x, (f-lapLift) x ∂m) = ∫ θ, (0 : M) θ ∂σ
    rw [ball_integral_sub, integral_congr_ae hLap, hFlux, hOld, sub_self,
      integral_congr_ae (Lp.coeFn_zero ℝ 2 σ)]
    simp only [Pi.zero_apply, integral_zero]
  let e : P := ⟨re, hC⟩
  let u : H := (inverse d₀).val
  let v : H := u - ell
  have hTest (φ : H) : weakTest trace e.val v φ := by
    have hU : (∑ i : Fin 4, pair (u.val i.succ) (φ.val i.succ)) =
        pair g (trace φ) - pair f (φ.val 0) :=
      hSolve d₀ φ
    have hE : (∑ i : Fin 4, pair (ell.val i.succ) (φ.val i.succ)) =
        pair g (trace φ) - pair lapLift (φ.val 0) := by
      simp_rw [pair_read (hGrad _)]
      rw [pair_read hLap]
      exact hLoad φ
    have hS (i : Fin 4) : pair (v.val i.succ) (φ.val i.succ) =
        pair (u.val i.succ) (φ.val i.succ) - pair (ell.val i.succ) (φ.val i.succ) :=
      pair_sub _ _ _
    change (∑ i : Fin 4, pair (v.val i.succ) (φ.val i.succ)) =
      pair (0 : M) (trace φ) - pair (f-lapLift) (φ.val 0)
    simp_rw [hS]
    rw [Finset.sum_sub_distrib, hU, hE, pair_zero, pair_sub]
    ring
  let w : H := v - constant (avg v)
  have hw : avg w = 0 := by rw [show w = v - constant (avg v) from rfl, map_sub, hConstAvg, sub_self]
  have hSame (i : Fin 4) : w.val i.succ = v.val i.succ := by
    change v.val i.succ - (constant (avg v)).val i.succ = _
    rw [hConstGrad, sub_zero]
  have hW (φ : H) : weakTest trace e.val w φ := by
    unfold weakTest
    simp_rw [hSame]
    exact hTest φ
  have he := hUnique e w hw hW
  refine ⟨ell, lapLift, e, hell, hGrad, hLap, hZ, rfl, rfl, hTest, ?_⟩
  change (inverse e).val + constant (avg v) = v
  rw [← he]
  exact sub_add_cancel _ _

theorem the_same_original_neumann_inverse_reduces_by_the_actual_normal_lift :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∃ χ : ContDiffBump (1 : ℝ),
          χ.rIn = 1/8 ∧ χ.rOut = 1/4 ∧
          ∀ (d₀ : P) (h : E4 → ℝ), ContDiff ℝ ∞ h →
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] (fun θ : S => h (θ : E4)) →
            let lift := fun x : E4 => χ ‖x‖ * (‖x‖-1) * h (‖x‖⁻¹ • x);
            let u : H := (inverse d₀).val;
            ∃ (ell : H) (lapLift : F) (e : P),
              ContDiff ℝ ∞ lift ∧ HasCompactSupport lift ∧
              (∀ θ : S, lift (θ : E4) = 0 ∧ normal lift θ = h (θ : E4)) ∧
              ((ell.val 0 : F) : E4 → ℝ) =ᵐ[μ] lift ∧
              (∀ i : Fin 4, ((ell.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d lift i) ∧
              (lapLift : E4 → ℝ) =ᵐ[μ] lap lift ∧ trace ell = 0 ∧
              (WithLp.ofLp e.val).1 = (WithLp.ofLp d₀.val).1 - lapLift ∧
              (WithLp.ofLp e.val).2 = 0 ∧
              let v : H := u - ell;
              (∀ φ : H, test e.val v φ) ∧ (inverse e).val + constant (avg v) = v := by
  intro E4 B₀ S₀ μ₀ σ₀ F₀ M₀ A₀ G₀ V₀ b₀ d₀ Smooth₀ Weak₀ normal₀ lap₀
  obtain ⟨hV,H,avg,constant,trace,hDom,hH,hClosed,hInj,hAvg,hConst,hTr,hPoincare,hTrace,
    P,hP,hPC,inverse,hInverse,hClassical⟩ :=
    OriginalUnitBallFullWeakDomainHasItsActualNeumannInverse.the_actual_unit_ball_weak_domain_and_its_compatible_data_have_a_neumann_inverse
  refine ⟨hV,H,avg,constant,trace,hDom,hH,hClosed,hInj,hAvg,hConst,hTr,hPoincare,hTrace,
    P,hP,hPC,inverse,hInverse,hClassical,?_⟩
  obtain ⟨χ,hIn,hOut,hLift⟩ :=
    OriginalSphereSmoothNeumannDataHasItsActualNormalLift.the_original_sphere_data_have_their_smooth_normal_lift_and_weak_load
  refine ⟨χ,hIn,hOut,?_⟩
  intro data h hh hBdry lift u
  obtain ⟨hSmooth, hComp, hNormal, hFlux, hWeak⟩ := hLift h hh
  have hSameFlux : (∫ x, lap lift x ∂m) = ∫ θ, ((WithLp.ofLp data.val).2 : M) θ ∂σ :=
    hFlux.trans (integral_congr_ae hBdry).symm
  have hSameWeak (φ : H) :
      (∑ i : Fin 4, ∫ x, d lift i x * (φ.val i.succ : F) x ∂m) =
        pair (WithLp.ofLp data.val).2 (trace φ) - ∫ x, lap lift x * (φ.val 0 : F) x ∂m := by
    rw [pair_read hBdry]
    exact hWeak H trace hH hTrace φ
  obtain ⟨ell, lapLift, e, he0, he1, hLap, hZ, hVol, hSurf, hTest, hRec⟩ :=
    subtract_lift H avg constant trace P inverse hH (fun t => (hConst t).1)
      (fun t => (hConst t).2.2.2) hTrace hP (fun a => (hInverse a).2.2.1)
      (fun a => (hInverse a).2.2.2) data lift hSmooth (fun θ => (hNormal θ).1) hSameFlux hSameWeak
  exact ⟨ell,lapLift,e,hSmooth,hComp,hNormal,he0,he1,hLap,hZ,hVol,hSurf,hTest,hRec⟩

run_cmd recordBoundary "SAME_INVERSE_AND_MEAN_ZERO_UNIQUENESS"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseSubtractsItsActualNormalLift
