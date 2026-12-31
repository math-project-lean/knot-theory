import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseSubtractsItsActualNormalLift
import KnotHolonomy.ProofExecution20261113.OriginalNeumannSmoothClosedBallLimitHasItsLiteralTraceAndFlux
import KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannSolutionIsSmoothOnItsActualClosedBall

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasTheActualSmoothPoissonAndFlux

open scoped BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1026:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B967_B1023_B1025"

private abbrev X := S4StereographicMetric.E4
private abbrev B := Metric.ball (0 : X) 1
private abbrev C := Metric.closedBall (0 : X) 1
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev b := S4StereographicMetric.basis
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)
private abbrev dc (f : X → ℝ) (i : Fin 4) (x : X) := fderivWithin ℝ f C x (b i)
private def lap (f : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, d (d f i) i x
private def lapC (f : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, dc (dc f i) i x

private def Weak : Set A := {a | ∀ φ : X → ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
  ∀ i : Fin 4, (∫ x : X, (a i.succ : F) x * φ x ∂μ) =
    -(∫ x : X, (a 0 : F) x * d φ i x ∂μ)}

private theorem unique_closed_ball : UniqueDiffOn ℝ C := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
  refine ⟨0, ?_⟩
  change (0 : X) ∈ interior (Metric.closedBall (0 : X) 1)
  rw [interior_closedBall (0 : X) (by norm_num : (1 : ℝ) ≠ 0)]
  exact Metric.mem_ball_self (by norm_num)

private theorem d_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dc_smooth {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f C) (i : Fin 4) :
    ContDiffOn ℝ ∞ (dc f i) C :=
  (hf.fderivWithin unique_closed_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem d_add {f l : X → ℝ} (hf : ContDiff ℝ ∞ f) (hl : ContDiff ℝ ∞ l) (i : Fin 4) :
    d (f + l) i = d f i + d l i := by
  ext x
  change fderiv ℝ (f + l) x (b i) = d f i x + d l i x
  rw [fderiv_add (hf.differentiable (by simp) x) (hl.differentiable (by simp) x)]
  rfl

private theorem lap_add {f l : X → ℝ} (hf : ContDiff ℝ ∞ f) (hl : ContDiff ℝ ∞ l) :
    lap (f + l) = lap f + lap l := by
  funext x
  change (∑ i : Fin 4, d (d (f + l) i) i x) =
    (∑ i : Fin 4, d (d f i) i x) + ∑ i : Fin 4, d (d l i) i x
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d_add hf hl i, d_add (d_smooth hf i) (d_smooth hl i) i]
  rfl

private theorem dc_add {f l : X → ℝ} (hf : ContDiffOn ℝ ∞ f C) (hl : ContDiffOn ℝ ∞ l C)
    (i : Fin 4) : EqOn (dc (f + l) i) (dc f i + dc l i) C := by
  intro x hx
  change fderivWithin ℝ (f + l) C x (b i) = dc f i x + dc l i x
  rw [fderivWithin_add (unique_closed_ball x hx)
    (hf.differentiableOn (by simp) x hx) (hl.differentiableOn (by simp) x hx)]
  rfl

private theorem dc_eq_d {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    EqOn (dc f i) (d f i) C := by
  intro x hx
  change fderivWithin ℝ f C x (b i) = fderiv ℝ f x (b i)
  rw [(hf.differentiable (by simp) x).fderivWithin (unique_closed_ball x hx)]

private theorem dc_add_lift {f l : X → ℝ} (hf : ContDiffOn ℝ ∞ f C) (hl : ContDiff ℝ ∞ l)
    (i : Fin 4) : EqOn (dc (f + l) i) (dc f i + d l i) C := by
  intro x hx
  exact (dc_add hf hl.contDiffOn i hx).trans (congrArg (dc f i x + ·) (dc_eq_d hl i hx))

private theorem lapC_add_lift {f l : X → ℝ} (hf : ContDiffOn ℝ ∞ f C) (hl : ContDiff ℝ ∞ l) :
    EqOn (lapC (f + l)) (lapC f + lap l) C := by
  intro x hx
  change (∑ i : Fin 4, dc (dc (f + l) i) i x) =
    (∑ i : Fin 4, dc (dc f i) i x) + ∑ i : Fin 4, d (d l i) i x
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : fderivWithin ℝ (dc (f + l) i) C x =
      fderivWithin ℝ (dc f i + d l i) C x :=
    fderivWithin_congr' (dc_add_lift hf hl i) hx
  change fderivWithin ℝ (dc (f + l) i) C x (b i) =
    dc (dc f i) i x + d (d l i) i x
  rw [he]
  exact dc_add_lift (dc_smooth hf i) (d_smooth hl i) i hx

private theorem uniform_add_fixed {f g : ℕ → X → ℝ} {l a b₀ : X → ℝ}
    (hf : TendstoUniformlyOn f a atTop C) (hg : ∀ n, g n = f n + l)
    (hb : EqOn b₀ (a + l) C) : TendstoUniformlyOn g b₀ atTop C := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  filter_upwards [hf ε hε] with n hn x hx
  rw [hg n, hb hx]
  change dist (a x + l x) (f n x + l x) < ε
  rw [dist_add_right]
  exact hn x hx

private theorem ae_C : ∀ᵐ x ∂μ, x ∈ C :=
  (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx =>
    Metric.ball_subset_closedBall hx

private theorem slot_add {H : Submodule ℝ A} {u v ell : H} (hu : v + ell = u)
    (i : Fin 5) {f l : X → ℝ}
    (hf : ((v.val i : F) : X → ℝ) =ᵐ[μ] f)
    (hl : ((ell.val i : F) : X → ℝ) =ᵐ[μ] l) :
    ((u.val i : F) : X → ℝ) =ᵐ[μ] f + l := by
  have hi : u.val i = v.val i + ell.val i := (congrArg (fun w : H => w.val i) hu).symm
  rw [hi]
  filter_upwards [Lp.coeFn_add (v.val i) (ell.val i), hf, hl] with x h hx hx'
  exact h.trans (congrArg₂ (· + ·) hx hx')

private theorem zero_boundary_pair (q : M) :
    (∫ θ : S, (0 : M) θ * q θ ∂σ) = 0 := by
  calc
    _ = ∫ _ : S, (0 : ℝ) ∂σ := integral_congr_ae
      ((Lp.coeFn_zero ℝ 2 σ).mono fun θ h => by rw [h]; simp)
    _ = 0 := integral_zero S ℝ

run_cmd recordBoundary "SAME_CLOSED_BALL_DERIVATIVE_AND_LIFT_LEMMAS"

theorem same_original_neumann_inverse_has_smooth_value_and_pointwise_poisson_and_flux :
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
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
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
              (∀ φ : H, test e.val v φ) ∧ (inverse e).val + constant (avg v) = v ∧
              ∀ (fSmooth : E4 → ℝ), ContDiff ℝ ∞ fSmooth →
                (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
                ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                  ContDiffOn ℝ ∞ uSmooth C ∧
                  ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                  (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                  EqOn (lapC uSmooth) fSmooth C ∧
                  (∀ θ : S, normalC uSmooth θ = h (θ : E4)) ∧
                  ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                  (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                  (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                  TendstoUniformlyOn approximants uSmooth atTop C ∧
                  (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                  TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C := by
  dsimp only
  have hOriginal :=
    OriginalUnitBallNeumannInverseSubtractsItsActualNormalLift.the_same_original_neumann_inverse_reduces_by_the_actual_normal_lift
  dsimp only at hOriginal
  obtain ⟨hV, H, avg, constant, trace, hHWeak, hHClosure, hHClosed, hInject, hAvg,
    hConstant, hTraceBound, hPoincare, hTrace, P, hP, hPClosed, inverse,
    hSolve, hSmoothData, χ, hχi, hχo, hLift⟩ := hOriginal
  refine ⟨hV, H, avg, constant, trace, hHWeak, hHClosure, hHClosed, hInject, hAvg,
    hConstant, hTraceBound, hPoincare, hTrace, P, hP, hPClosed, inverse,
    hSolve, hSmoothData, χ, hχi, hχo, ?_⟩
  intro d₀ h hh hFlux
  let lift : X → ℝ := fun x => χ ‖x‖ * (‖x‖ - 1) * h (‖x‖⁻¹ • x)
  let u : H := (inverse d₀).val
  obtain ⟨ell, lapLift, e, hLiftSmooth, hLiftSupp, hLiftNormal, hEllValue, hEllGrad, hLapLift,
    hEllTrace, hBodyE, hFluxE, hTestE, hInverseE⟩ := hLift d₀ h hh hFlux
  refine ⟨ell, lapLift, e, hLiftSmooth, hLiftSupp, hLiftNormal, hEllValue, hEllGrad, hLapLift,
    hEllTrace, hBodyE, hFluxE, hTestE, hInverseE, ?_⟩
  intro fSmooth hfSmooth hBody
  have hl : ContDiff ℝ ∞ lift := hLiftSmooth
  have hLapLift' : (lapLift : X → ℝ) =ᵐ[μ] lap lift := hLapLift
  let v : H := u - ell
  have huv : v + ell = u := sub_add_cancel u ell
  have hHW : (H : Set A) = Weak := hHWeak
  have hvW : v.val ∈ Weak := hHW ▸ v.property
  let body : F := (WithLp.ofLp d₀.val).1
  let bodyE : F := (WithLp.ofLp e.val).1
  let forcing : X → ℝ := fSmooth - lap lift
  have hLapSmooth : ContDiff ℝ ∞ (lap lift) := by
    unfold lap
    exact ContDiff.sum fun i _ => d_smooth (d_smooth hl i) i
  have hForcingSmooth : ContDiff ℝ ∞ forcing := hfSmooth.sub hLapSmooth
  have hBodyE' : bodyE = body - lapLift := hBodyE
  have hForcing : (bodyE : X → ℝ) =ᵐ[μ] forcing := by
    rw [hBodyE']
    filter_upwards [Lp.coeFn_sub body lapLift, hBody, hLapLift'] with x hsub h₀ h₁
    exact hsub.trans (congrArg₂ (· - ·) h₀ h₁)
  have hvEq : ∀ w : A, w ∈ Weak →
      (∑ i : Fin 4, ∫ x : X, (v.val i.succ : F) x * (w i.succ : F) x ∂μ) =
        -(∫ x : X, bodyE x * (w 0 : F) x ∂μ) := by
    intro w hw
    let wH : H := ⟨w, by
      change w ∈ (H : Set A)
      rw [hHW]
      exact hw⟩
    have heq := hTestE wH
    change (∑ i : Fin 4, ∫ x : X, (v.val i.succ : F) x * (w i.succ : F) x ∂μ) =
      (∫ θ : S, ((WithLp.ofLp e.val).2 : M) θ * trace wH θ ∂σ) -
        (∫ x : X, bodyE x * (w 0 : F) x ∂μ) at heq
    rw [hFluxE, zero_boundary_pair, zero_sub] at heq
    exact heq
  obtain ⟨g, fs, hg, hgValue, hgGrad, hgLap, hfs, hfsValue, hfsGrad, hfsLap⟩ :=
    OriginalHomogeneousNeumannSolutionIsSmoothOnItsActualClosedBall.same_original_homogeneous_neumann_inverse_has_actual_smooth_value_and_poisson
      v.val bodyE forcing hForcingSmooth hForcing hvW hvEq
  let uSmooth : X → ℝ := g + lift
  let approximants (n : ℕ) : X → ℝ := fs n + lift
  have hSmooth : ContDiffOn ℝ ∞ uSmooth C := hg.add hl.contDiffOn
  have hValue : ((u.val 0 : F) : X → ℝ) =ᵐ[μ] uSmooth :=
    slot_add huv 0 hgValue.symm hEllValue
  have hGrad (i : Fin 4) : ((u.val i.succ : F) : X → ℝ) =ᵐ[μ] dc uSmooth i := by
    refine (slot_add huv i.succ (hgGrad i).symm (hEllGrad i)).trans (ae_C.mono ?_)
    exact fun _ hx => (dc_add_lift hg hl i hx).symm
  have hLap : EqOn (lapC uSmooth) fSmooth C := by
    intro x hx
    calc
      lapC uSmooth x = (lapC g + lap lift) x := lapC_add_lift hg hl hx
      _ = fSmooth x := by
        have he : lapC g x = fSmooth x - lap lift x := hgLap hx
        exact (congrArg (· + lap lift x) he).trans (sub_add_cancel _ _)
  have hBodyC : (body : X → ℝ) =ᵐ[μ] lapC uSmooth :=
    hBody.trans (ae_C.mono fun _ hx => (hLap hx).symm)
  have hApprox (n : ℕ) : ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n) :=
    ⟨(hfs n).1.add hl, (hfs n).2.add hLiftSupp⟩
  have hApproxValue : TendstoUniformlyOn approximants uSmooth atTop C :=
    uniform_add_fixed hfsValue (fun _ => rfl) (fun _ _ => rfl)
  have hApproxGrad (i : Fin 4) :
      TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C :=
    uniform_add_fixed (hfsGrad i) (fun n => d_add (hfs n).1 hl i) (dc_add_lift hg hl i)
  have hApproxLap :
      TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C :=
    uniform_add_fixed hfsLap (fun n => lap_add (hfs n).1 hl) (lapC_add_lift hg hl)
  obtain ⟨hActualTrace, hActualNormal⟩ :=
    OriginalNeumannSmoothClosedBallLimitHasItsLiteralTraceAndFlux.same_weak_neumann_value_has_its_exact_closed_ball_trace_and_pointwise_normal
      H trace hHClosure hTrace u body (WithLp.ofLp d₀.val).2 h hh hFlux (hSolve d₀).2.2.1
      uSmooth approximants hSmooth hValue hGrad hBodyC (fun n => (hApprox n).1)
      hApproxValue hApproxGrad hApproxLap
  have hMean : (∫ x : X, uSmooth x ∂μ) = 0 := by
    have hz := (hAvg u).symm.trans (hSolve d₀).1
    have hμ := (div_eq_zero_iff.mp hz).resolve_right hV.ne'
    exact (integral_congr_ae hValue).symm.trans hμ
  exact ⟨uSmooth, approximants, hSmooth, hValue, hGrad, hLap, hActualNormal, hActualTrace,
    hMean, hApprox, hApproxValue, hApproxGrad, hApproxLap⟩

run_cmd recordBoundary "SAME_INVERSE_LIFT_TRACE_AND_POINTWISE_FLUX"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasTheActualSmoothPoissonAndFlux
