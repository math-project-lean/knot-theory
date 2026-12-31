import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)

def ballDeck (R : E4 ≃ₗᵢ[ℝ] E4) (x : Closed) : Closed :=
  ⟨R (x : E4), by
    change dist (R (x : E4)) 0 ≤ (1 : ℝ)
    rw [← R.map_zero, R.dist_map]
    exact x.property⟩

def matrixConjugate (T : SU2) (F : Matrix2) : Matrix2 :=
  (T : Matrix2) * F * ((T⁻¹ : SU2) : Matrix2)

def ExpectedActualOrthogonalUnitBallPreservesItsRestrictedVolume : Prop :=
  ∀ R : E4 ≃ₗᵢ[ℝ] E4, MeasurePreserving (fun x : E4 => R x) μ μ

def ExpectedActualUniformGaugeLimitKeepsItsOriginalDeckRead : Prop :=
  ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2),
    ∀ (f : ℕ → C(Closed, Matrix2)) (U : ℕ → E4 → SU2) (s : ℕ → ℕ)
      (F : C(Closed, Matrix2)) (Ulim : E4 → SU2),
      (∀ n, readClosed (f n) =ᵐ[μ] fun x => (U n x : Matrix2)) →
      (∀ n γ, (fun x : E4 => U n (rot γ x)) =ᵐ[μ] fun x => τ γ * U n x * (τ γ)⁻¹) →
      Tendsto (fun n => f (s n)) atTop (𝓝 F) →
      (∀ x : Closed, (Ulim x : Matrix2) = F x) →
      (∀ γ (x : Closed), F (ballDeck (rot γ) x) = matrixConjugate (τ γ) (F x)) ∧
      (∀ γ (x : Closed), Ulim (rot γ x) = τ γ * Ulim x * (τ γ)⁻¹) ∧
      ∀ γ, (fun x : E4 => Ulim (rot γ x)) =ᵐ[μ] fun x => τ γ * Ulim x * (τ γ)⁻¹

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (the_same_continuous_closed_representative_is_unique)

theorem the_actual_orthogonal_unit_ball_preserves_its_restricted_volume :
    ExpectedActualOrthogonalUnitBallPreservesItsRestrictedVolume := by
  intro R
  have hBall : (fun x : E4 => R x) ⁻¹' Ball = Ball := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hVol : MeasurePreserving (fun x : E4 => R x) volume volume :=
    LinearIsometryEquiv.measurePreserving R
  have h := hVol.restrict_preimage (Metric.isOpen_ball (x := (0 : E4)) (ε := 1)).measurableSet
  change MeasurePreserving (fun x : E4 => R x)
    (volume.restrict ((fun x : E4 => R x) ⁻¹' Ball)) μ at h
  rw [hBall] at h
  exact h

private def continuousBallDeck (R : E4 ≃ₗᵢ[ℝ] E4) : C(Closed, Closed) :=
  ⟨ballDeck R, (R.continuous.comp continuous_subtype_val).subtype_mk
    (fun x => (ballDeck R x).property)⟩

private theorem matrixConjugate_continuous (T : SU2) : Continuous (matrixConjugate T) :=
  (continuous_const.mul continuous_id).mul continuous_const

private theorem ae_mem_closed : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : E4) 1 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
    (Metric.isOpen_ball (x := (0 : E4)) (ε := 1)).measurableSet] with x hx
  exact Metric.ball_subset_closedBall hx

private theorem readClosed_at (f : C(Closed, Matrix2)) (x : Closed) :
    readClosed f x = f x := by
  simp only [readClosed, dite_eq_left x.property]

private theorem closed_deck_read
    (R : E4 ≃ₗᵢ[ℝ] E4) (T : SU2) (f : C(Closed, Matrix2)) (U : E4 → SU2)
    (hf : readClosed f =ᵐ[μ] fun x => (U x : Matrix2))
    (hU : (fun x : E4 => U (R x)) =ᵐ[μ] fun x => T * U x * T⁻¹) :
    ∀ x : Closed, f (ballDeck R x) = matrixConjugate T (f x) := by
  let left : C(Closed, Matrix2) := f.comp (continuousBallDeck R)
  let right : C(Closed, Matrix2) := ⟨fun x => matrixConjugate T (f x),
    (matrixConjugate_continuous T).comp f.continuous⟩
  have hPreserve := the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R
  have hPull : (fun x : E4 => readClosed f (R x)) =ᵐ[μ] fun x => (U (R x) : Matrix2) :=
    hPreserve.quasiMeasurePreserving.ae_eq_comp hf
  have hReadLeft : readClosed left =ᵐ[μ] fun x => (U (R x) : Matrix2) := by
    filter_upwards [ae_mem_closed, hPull] with x hx h
    let xC : Closed := ⟨x, hx⟩
    have hLeft := readClosed_at left xC
    have hRight := readClosed_at f (ballDeck R xC)
    change readClosed left x = f (ballDeck R xC) at hLeft
    change readClosed f (R x) = f (ballDeck R xC) at hRight
    exact hLeft.trans (hRight.symm.trans h)
  have hReadRight : readClosed right =ᵐ[μ] fun x => matrixConjugate T (U x : Matrix2) := by
    filter_upwards [ae_mem_closed, hf] with x hx h
    let xC : Closed := ⟨x, hx⟩
    have hRight := readClosed_at right xC
    change readClosed right x = matrixConjugate T (f xC) at hRight
    have hF : f xC = (U x : Matrix2) := (readClosed_at f xC).symm.trans h
    exact hRight.trans (congrArg (matrixConjugate T) hF)
  have hMatrix : (fun x : E4 => (U (R x) : Matrix2)) =ᵐ[μ]
      fun x => matrixConjugate T (U x : Matrix2) := by
    filter_upwards [hU] with x hx
    exact congrArg (fun u : SU2 => (u : Matrix2)) hx
  have hIdent : left = right :=
    the_same_continuous_closed_representative_is_unique Matrix2 left right
      (hReadLeft.trans (hMatrix.trans hReadRight.symm))
  intro x
  exact congrArg (fun F : C(Closed, Matrix2) => F x) hIdent

theorem the_same_uniform_gauge_limit_keeps_its_actual_deck_read :
    ExpectedActualUniformGaugeLimitKeepsItsOriginalDeckRead.{u} := by
  intro Γ rot τ f U s F Ulim hf hU hLim hUlim
  have hDeck (γ : Γ) (x : Closed) :
      F (ballDeck (rot γ) x) = matrixConjugate (τ γ) (F x) := by
    have hLeft : Tendsto (fun n => f (s n) (ballDeck (rot γ) x)) atTop
        (𝓝 (F (ballDeck (rot γ) x))) :=
      ((continuous_eval_const (ballDeck (rot γ) x)).tendsto F).comp hLim
    have hAt : Tendsto (fun n => f (s n) x) atTop (𝓝 (F x)) :=
      ((continuous_eval_const x).tendsto F).comp hLim
    have hRight : Tendsto (fun n => matrixConjugate (τ γ) (f (s n) x)) atTop
        (𝓝 (matrixConjugate (τ γ) (F x))) :=
      ((matrixConjugate_continuous (τ γ)).tendsto (F x)).comp hAt
    have hEq (n : ℕ) :
        f (s n) (ballDeck (rot γ) x) = matrixConjugate (τ γ) (f (s n) x) :=
      closed_deck_read (rot γ) (τ γ) (f (s n)) (U (s n)) (hf (s n)) (hU (s n) γ) x
    exact tendsto_nhds_unique hLeft (hRight.congr fun n => (hEq n).symm)
  have hDeckU (γ : Γ) (x : Closed) : Ulim (rot γ x) = τ γ * Ulim x * (τ γ)⁻¹ := by
    apply Subtype.ext
    change (Ulim (ballDeck (rot γ) x) : Matrix2) =
      matrixConjugate (τ γ) (Ulim x : Matrix2)
    rw [hUlim (ballDeck (rot γ) x), hUlim x]
    exact hDeck γ x
  refine ⟨hDeck, hDeckU, fun γ => ?_⟩
  filter_upwards [ae_mem_closed] with x hx
  exact hDeckU γ ⟨x, hx⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction

#print axioms KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction.the_actual_orthogonal_unit_ball_preserves_its_restricted_volume
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction.the_same_uniform_gauge_limit_keeps_its_actual_deck_read
