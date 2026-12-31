import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 68000000
set_option maxHeartbeats 92000000
set_option maxRecDepth 28000
set_option maxHeartbeats 112000000
set_option maxRecDepth 40000

namespace KnotHolonomy.ProofExecution20261113.OriginalConvergentFirstRowsAreAllTheClassicalDerivativesOfTheSameLimit

/-- Reconstruct a real linear operator from its four physical matrix values.
The two identities specify both directions of the coordinate change, so that
the same map can be used on the approximants and on the limiting rows. -/
private theorem reconstruction_on_the_physical_basis :
    ∃ R : (Fin 4 → Matrix2) →L[ℝ] (E4 →L[ℝ] Matrix2),
      (∀ d : Fin 4 → Matrix2, ∀ j : Fin 4,
        R d (S4StereographicMetric.basis j) = d j) ∧
      (∀ A : E4 →L[ℝ] Matrix2,
        R (fun j => A (S4StereographicMetric.basis j)) = A) := by
  let b : Module.Basis (Fin 4) ℝ E4 :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb (j : Fin 4) : b j = S4StereographicMetric.basis j := by
    change EuclideanSpace.basisFun (Fin 4) ℝ j =
      EuclideanSpace.single j (1 : ℝ)
    simp
  let L : (Fin 4 → Matrix2) ≃ₗ[ℝ] (E4 →ₗ[ℝ] Matrix2) :=
    b.constr ℝ
  let T : (Fin 4 → Matrix2) ≃ₗ[ℝ] (E4 →L[ℝ] Matrix2) :=
    L.trans LinearMap.toContinuousLinearMap
  let R : (Fin 4 → Matrix2) →L[ℝ] (E4 →L[ℝ] Matrix2) :=
    LinearMap.toContinuousLinearMap T.toLinearMap
  have heval (d : Fin 4 → Matrix2) (j : Fin 4) :
      R d (S4StereographicMetric.basis j) = d j := by
    rw [← hb j]
    change (b.constr ℝ d) (b j) = d j
    exact b.constr_basis ℝ d j
  refine ⟨R, heval, ?_⟩
  intro A
  have hrows :
      (fun j => A (S4StereographicMetric.basis j)) = T.symm A := by
    funext j
    rw [← hb j]
    rfl
  rw [hrows]
  exact T.apply_symm_apply A

/-- The same index works for all four directions and all points of the set.
The product distance is the maximum of the four matrix distances. -/
private theorem uniform_convergence_of_the_row_tuple
    (K : Set E4)
    (F : ℕ → E4 → Fin 4 → Matrix2)
    (d : E4 → Fin 4 → Matrix2)
    (hrows : ∀ j : Fin 4,
      TendstoUniformlyOn (fun n z => F n z j) (fun z => d z j) atTop K) :
    TendstoUniformlyOn F d atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsingle :
      ∀ j : Fin 4, ∀ᶠ n in atTop,
        ∀ z ∈ K, dist (d z j) (F n z j) < ε := by
    intro j
    exact Metric.tendstoUniformlyOn_iff.mp (hrows j) ε hε
  have hall :
      ∀ᶠ n in atTop, ∀ j : Fin 4,
        ∀ z ∈ K, dist (d z j) (F n z j) < ε :=
    Filter.eventually_all.mpr hsingle
  refine hall.mono ?_
  intro n hn z hz
  apply (dist_pi_lt_iff hε).mpr
  intro j
  exact hn j z hz

/-- Pass from the row tuple to the operator norm. No isometry between these
norms is needed, since the reconstruction map is uniformly continuous. -/
private theorem uniform_convergence_of_the_reconstructed_operators
    (K : Set E4)
    (A : ℕ → E4 → E4 →L[ℝ] Matrix2)
    (D : Fin 4 → E4 → Matrix2)
    (R : (Fin 4 → Matrix2) →L[ℝ] (E4 →L[ℝ] Matrix2))
    (hR : ∀ T : E4 →L[ℝ] Matrix2,
      R (fun j => T (S4StereographicMetric.basis j)) = T)
    (hrows : ∀ j : Fin 4,
      TendstoUniformlyOn
        (fun n z => A n z (S4StereographicMetric.basis j))
        (D j) atTop K) :
    TendstoUniformlyOn A (fun z => R (fun j => D j z)) atTop K := by
  let F : ℕ → E4 → Fin 4 → Matrix2 :=
    fun n z j => A n z (S4StereographicMetric.basis j)
  let d : E4 → Fin 4 → Matrix2 :=
    fun z j => D j z
  have htuple : TendstoUniformlyOn F d atTop K :=
    uniform_convergence_of_the_row_tuple K F d hrows
  have hpush :
      TendstoUniformlyOn (fun n => R ∘ F n) (R ∘ d) atTop K :=
    R.uniformContinuous.comp_tendstoUniformlyOn htuple
  have hrecover (n : ℕ) : EqOn (R ∘ F n) (A n) K := by
    intro z _
    exact hR (A n z)
  exact hpush.congr (Eventually.of_forall hrecover)

/-- At an arbitrary interior point, first use compactness on a closed ball
and then restrict the derivative convergence to its open interior. -/
private theorem derivative_on_an_interior_ball
    (X : Set E4)
    (H : ℕ → E4 → Matrix2)
    (h : E4 → Matrix2)
    (G : E4 → E4 →L[ℝ] Matrix2)
    (hX : IsOpen X)
    (hsmooth : ∀ n, ContDiffOn ℝ 1 (H n) X)
    (hpoint : ∀ z ∈ X, Tendsto (fun n => H n z) atTop (𝓝 (h z)))
    (huniform : ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn (fun n => fderiv ℝ (H n)) G atTop K)
    (z : E4) (hz : z ∈ X) :
    HasFDerivAt h (G z) z := by
  obtain ⟨r, hr, hclosed⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hX.mem_nhds hz)
  have hcompact : IsCompact (Metric.closedBall z r) :=
    isCompact_closedBall z r
  have hsub : Metric.ball z r ⊆ Metric.closedBall z r :=
    Metric.ball_subset_closedBall
  have hinside : Metric.ball z r ⊆ X :=
    hsub.trans hclosed
  have hlim :
      TendstoUniformlyOn (fun n => fderiv ℝ (H n)) G atTop
        (Metric.ball z r) :=
    (huniform (Metric.closedBall z r) hcompact hclosed).mono hsub
  have hdiff :
      ∀ n : ℕ, ∀ y ∈ Metric.ball z r,
        HasFDerivAt (H n) (fderiv ℝ (H n) y) y := by
    intro n y hy
    have hyX : y ∈ X := hinside hy
    have hon : DifferentiableOn ℝ (H n) X :=
      (hsmooth n).differentiableOn one_ne_zero
    have hat : DifferentiableAt ℝ (H n) y :=
      hon.differentiableAt (hX.mem_nhds hyX)
    exact hat.hasFDerivAt
  have hvalues :
      ∀ y ∈ Metric.ball z r,
        Tendsto (fun n => H n y) atTop (𝓝 (h y)) := by
    intro y hy
    exact hpoint y (hinside hy)
  exact hasFDerivAt_of_tendstoUniformlyOn
    Metric.isOpen_ball hlim hdiff hvalues (Metric.mem_ball_self hr)

/-- Identify the actual derivative on the open set before transporting
continuity or uniform convergence from the candidate field. -/
private theorem classical_regularity_of_the_reconstructed_limit
    (X : Set E4)
    (h : E4 → Matrix2)
    (G : E4 → E4 →L[ℝ] Matrix2)
    (hX : IsOpen X)
    (hG : ContinuousOn G X)
    (hder : ∀ z ∈ X, HasFDerivAt h (G z) z) :
    ContDiffOn ℝ 1 h X ∧ EqOn (fderiv ℝ h) G X := by
  have heq : EqOn (fderiv ℝ h) G X := by
    intro z hz
    exact (hder z hz).fderiv
  have hd : DifferentiableOn ℝ h X := by
    intro z hz
    exact (hder z hz).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (fderiv ℝ h) X :=
    hG.congr heq
  have hzero : ContDiffOn ℝ 0 (fderiv ℝ h) X :=
    contDiffOn_zero.mpr hc
  have hone : ContDiffOn ℝ (0 + 1) h X := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hX).mpr
    exact ⟨hd, by simp, hzero⟩
  exact ⟨by simpa using hone, heq⟩


theorem locally_uniform_limits_of_all_four_actual_directional_rows_determine_the_classical_matrix_derivative :
  ∀ (X : Set E4) (H : ℕ → E4 → Matrix2) (h : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2),
    let e := S4StereographicMetric.basis
    IsOpen X → (∀ n, ContDiffOn ℝ 1 (H n) X) →
    (∀ z ∈ X, Tendsto (fun n => H n z) atTop (𝓝 (h z))) →
    (∀ j, ContinuousOn (D j) X) →
    (∀ K : Set E4, IsCompact K → K ⊆ X → ∀ j,
      TendstoUniformlyOn (fun n z => fderiv ℝ (H n) z (e j)) (D j) atTop K) →
    ContDiffOn ℝ 1 h X ∧
    (∀ z ∈ X, ∀ j, fderiv ℝ h z (e j) = D j z) ∧
    ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn (fun n => fderiv ℝ (H n)) (fderiv ℝ h) atTop K := by
  intro X H h D e hX hsmooth hpoint hD hrows
  obtain ⟨R, heval, hrecover⟩ :=
    reconstruction_on_the_physical_basis
  let d : E4 → Fin 4 → Matrix2 :=
    fun z j => D j z
  let G : E4 → E4 →L[ℝ] Matrix2 :=
    fun z => R (d z)
  have hd : ContinuousOn d X := by
    apply continuousOn_pi.mpr
    intro j
    exact hD j
  have hG : ContinuousOn G X :=
    R.continuous.comp_continuousOn hd
  have hGrows (z : E4) (j : Fin 4) :
      G z (e j) = D j z :=
    heval (d z) j
  have huniform :
      ∀ K : Set E4, IsCompact K → K ⊆ X →
        TendstoUniformlyOn (fun n => fderiv ℝ (H n)) G atTop K := by
    intro K hK hsub
    exact uniform_convergence_of_the_reconstructed_operators
      K (fun n => fderiv ℝ (H n)) D R hrecover
      (hrows K hK hsub)
  have hder :
      ∀ z ∈ X, HasFDerivAt h (G z) z :=
    derivative_on_an_interior_ball
      X H h G hX hsmooth hpoint huniform
  obtain ⟨hc, heq⟩ :=
    classical_regularity_of_the_reconstructed_limit
      X h G hX hG hder
  refine ⟨hc, ?_, ?_⟩
  · intro z hz j
    calc
      fderiv ℝ h z (e j) = G z (e j) := by rw [heq hz]
      _ = D j z := hGrows z j
  · intro K hK hsub
    have hreplace : EqOn G (fderiv ℝ h) K := by
      intro z hz
      exact (heq (hsub hz)).symm
    exact (huniform K hK hsub).congr_right hreplace

end KnotHolonomy.ProofExecution20261113.OriginalConvergentFirstRowsAreAllTheClassicalDerivativesOfTheSameLimit
