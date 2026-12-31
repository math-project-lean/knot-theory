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
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.MeanValue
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
set_option maxHeartbeats 84000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocallyBoundedMatrixRowsGiveACompactFamilyOnEachPhysicalWindow

/-- Expand in the actual Euclidean frame, with the coefficients in the real
scalar field of the derivative. The target keeps its elementwise norm. -/
private theorem bound_from_four_columns
    (L : E4 →L[ℝ] Matrix2)
    (D : ℝ) (hD : 0 ≤ D)
    (hcol : ∀ j, ‖L (S4StereographicMetric.basis j)‖ ≤ D) :
    ‖L‖ ≤ 4 * D := by
  have hpos : 0 ≤ 4 * D := mul_nonneg (by norm_num) hD
  apply L.opNorm_le_bound hpos
  intro v
  let e := S4StereographicMetric.basis
  have hexpand : ∑ j : Fin 4, v.ofLp j • e j = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      e, S4StereographicMetric.basis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have himage : L v = ∑ j : Fin 4, v.ofLp j • L (e j) := by
    calc
      L v = L (∑ j : Fin 4, v.ofLp j • e j) :=
        congrArg L hexpand.symm
      _ = ∑ j : Fin 4, L (v.ofLp j • e j) := map_sum L _ _
      _ = ∑ j : Fin 4, v.ofLp j • L (e j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact map_smul L _ _
  have hterm (j : Fin 4) :
      ‖v.ofLp j • L (e j)‖ ≤ ‖v‖ * D := by
    have hj : ‖v.ofLp j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
    calc
      ‖v.ofLp j • L (e j)‖ = ‖v.ofLp j‖ * ‖L (e j)‖ :=
        norm_smul _ _
      _ ≤ ‖v‖ * ‖L (e j)‖ :=
        mul_le_mul_of_nonneg_right hj (norm_nonneg _)
      _ ≤ ‖v‖ * D :=
        mul_le_mul_of_nonneg_left (hcol j) (norm_nonneg _)
  calc
    ‖L v‖ = ‖∑ j : Fin 4, v.ofLp j • L (e j)‖ :=
      congrArg norm himage
    _ ≤ ∑ j : Fin 4, ‖v.ofLp j • L (e j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, ‖v‖ * D :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = 4 * (‖v‖ * D) := by simp
    _ = 4 * D * ‖v‖ := by ring

/-- Work on a closed ball whose points are still interior points of the
original domain. This gives ordinary derivatives even at its boundary. -/
private theorem comparison_inside_ball
    {X : Set E4} (hX : IsOpen X)
    (H : ℕ → E4 → Matrix2)
    (hd : ∀ n, ContDiffOn ℝ 1 (H n) X)
    (x : E4) (r : ℝ)
    (hsub : Metric.closedBall x r ⊆ X)
    (D : ℝ) (hD : 0 ≤ D)
    (hrows : ∀ n j z, z ∈ Metric.closedBall x r →
      ‖fderiv ℝ (H n) z (S4StereographicMetric.basis j)‖ ≤ D) :
    ∀ n a b, a ∈ Metric.closedBall x r → b ∈ Metric.closedBall x r →
      dist (H n a) (H n b) ≤ 4 * D * dist a b := by
  intro n a b ha hb
  have hdiff : DifferentiableOn ℝ (H n) X :=
    (hd n).differentiableOn one_ne_zero
  have hat (z : E4) (hz : z ∈ Metric.closedBall x r) :
      DifferentiableAt ℝ (H n) z := by
    have hzX := hsub hz
    exact (hdiff z hzX).differentiableAt (hX.mem_nhds hzX)
  have hop (z : E4) (hz : z ∈ Metric.closedBall x r) :
      ‖fderiv ℝ (H n) z‖ ≤ 4 * D := by
    apply bound_from_four_columns _ D hD
    intro j
    exact hrows n j z hz
  have hc : Convex ℝ (Metric.closedBall x r) :=
    convex_closedBall x r
  have hsegment :
      ‖H n a - H n b‖ ≤ 4 * D * ‖a - b‖ :=
    hc.norm_image_sub_le_of_norm_fderiv_le hat hop hb ha
  rw [dist_eq_norm, dist_eq_norm]
  exact hsegment

/-- Obtain one radius and one positive Lipschitz constant for the whole
sequence near a specified point. Neither depends on the sequence index. -/
private theorem local_comparison
    {X : Set E4} (hX : IsOpen X)
    (H : ℕ → E4 → Matrix2)
    (hd : ∀ n, ContDiffOn ℝ 1 (H n) X)
    (hrows : ∀ K : Set E4, IsCompact K → K ⊆ X → ∃ D : ℝ, 0 ≤ D ∧
      ∀ n j z, z ∈ K →
        ‖fderiv ℝ (H n) z (S4StereographicMetric.basis j)‖ ≤ D)
    (x : E4) (hx : x ∈ X) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ y : E4, dist y x < r → ∀ n,
        dist (H n x) (H n y) ≤ C * dist y x := by
  have hnb : X ∈ 𝓝 x := hX.mem_nhds hx
  obtain ⟨r, hr, hsub⟩ :
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ X :=
    Metric.nhds_basis_closedBall.mem_iff.mp hnb
  have hcompact : IsCompact (Metric.closedBall x r) :=
    isCompact_closedBall x r
  obtain ⟨D, hD, hbound⟩ :=
    hrows (Metric.closedBall x r) hcompact hsub
  have hnonneg : 0 ≤ 4 * D :=
    mul_nonneg (by norm_num) hD
  have hpos : 0 < 4 * D + 1 :=
    add_pos_of_nonneg_of_pos hnonneg one_pos
  refine ⟨r, 4 * D + 1, hr, hpos, ?_⟩
  intro y hy n
  have hxB : x ∈ Metric.closedBall x r :=
    Metric.mem_closedBall_self hr.le
  have hyB : y ∈ Metric.closedBall x r :=
    Metric.mem_closedBall.mpr hy.le
  calc
    dist (H n x) (H n y) ≤ 4 * D * dist x y :=
      comparison_inside_ball hX H hd x r hsub D hD hbound n x y hxB hyB
    _ = 4 * D * dist y x := by rw [dist_comm x y]
    _ ≤ (4 * D + 1) * dist y x :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg

/-- The topology on the compact subset uses the ambient distance. We only
test that distance against the radius obtained at the center, so the
connecting segment need not be contained in the compact subset. -/
private theorem equicontinuous_restrictions
    {K : Set E4}
    (H : ℕ → E4 → Matrix2)
    (h : ℕ → (↥K →ᵇ Matrix2))
    (heval : ∀ n z, h n z = H n z)
    (hloc : ∀ x : ↥K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ y : E4, dist y x.val < r → ∀ n,
        dist (H n x.val) (H n y) ≤ C * dist y x.val) :
    Equicontinuous (fun f : ↥(Set.range h) => (f.val : ↥K → Matrix2)) := by
  intro x
  obtain ⟨r, C, hr, hC, hcompare⟩ := hloc x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hquot : 0 < ε / C := div_pos hε hC
  let δ := min r (ε / C)
  have hδ : 0 < δ := lt_min hr hquot
  refine ⟨δ, hδ, ?_⟩
  intro y hy f
  have hdist : dist y.val x.val < δ := hy
  have hradius : dist y.val x.val < r :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hscale : dist y.val x.val < ε / C :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  have hsmall : C * dist y.val x.val < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hscale
  obtain ⟨n, hn⟩ := f.property
  change dist (f.val x) (f.val y) < ε
  rw [← hn, heval n x, heval n y]
  exact lt_of_le_of_lt (hcompare y.val hradius n) hsmall

/-- The fixed compact range is taken in the same matrix norm as the
hypothesis. The range family itself need not be closed. -/
private theorem compact_closure_of_restrictions
    {K : Set E4} [CompactSpace ↥K]
    (h : ℕ → (↥K →ᵇ Matrix2))
    (hb : ∀ n z, ‖h n z‖ ≤ 1)
    (heq : Equicontinuous
      (fun f : ↥(Set.range h) => (f.val : ↥K → Matrix2))) :
    IsCompact (closure (Set.range h)) := by
  let S := Metric.closedBall (0 : Matrix2) 1
  have hS : IsCompact S :=
    isCompact_closedBall (0 : Matrix2) 1
  have hvalue : ∀ (f : ↥K →ᵇ Matrix2) (x : ↥K),
      f ∈ Set.range h → f x ∈ S := by
    intro f x hf
    obtain ⟨n, rfl⟩ := hf
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact hb n x
  exact BoundedContinuousFunction.arzela_ascoli S hS (Set.range h) hvalue heq

theorem the_actual_first_rows_and_uniform_value_bound_give_compactness_on_every_smaller_set :
  ∀ (X : Set E4) (H : ℕ → E4 → Matrix2),
    let e := S4StereographicMetric.basis
    IsOpen X → (∀ n, ContDiffOn ℝ 1 (H n) X) →
    (∀ n z, z ∈ X → ‖H n z‖ ≤ 1) →
    (∀ K : Set E4, IsCompact K → K ⊆ X → ∃ D : ℝ, 0 ≤ D ∧
      ∀ n j z, z ∈ K → ‖fderiv ℝ (H n) z (e j)‖ ≤ D) →
    ∀ K : Set E4, IsCompact K → K ⊆ X →
      ∃ h : ℕ → (↥K →ᵇ Matrix2), (∀ n z, h n z = H n z) ∧
        IsCompact (closure (Set.range h)) := by
  intro X H e hX hd hb hrows K hK hsub
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hcontinuous (n : ℕ) : ContinuousOn (H n) K :=
    (hd n).continuousOn.mono hsub
  let c (n : ℕ) : C(↥K, Matrix2) :=
    ⟨fun z => H n z.val, continuousOn_iff_continuous_domRestrict.mp (hcontinuous n)⟩
  let h (n : ℕ) : ↥K →ᵇ Matrix2 :=
    BoundedContinuousFunction.mkOfCompact (c n)
  have heval (n : ℕ) (z : ↥K) : h n z = H n z.val := rfl
  refine ⟨h, heval, ?_⟩
  have hbounded (n : ℕ) (z : ↥K) : ‖h n z‖ ≤ 1 := by
    rw [heval]
    exact hb n z.val (hsub z.property)
  apply compact_closure_of_restrictions h hbounded
  apply equicontinuous_restrictions H h heval
  intro x
  exact local_comparison hX H hd hrows x.val (hsub x.property)

end KnotHolonomy.ProofExecution20261113.OriginalLocallyBoundedMatrixRowsGiveACompactFamilyOnEachPhysicalWindow
