import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall

universe u

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

private def radial (s : ℝ) (p : E₃) : E₃ :=
  (1 + s - s * ‖p‖) • p

private theorem radial_contDiffAt (s : ℝ) {p : E₃} (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (radial s) p := by
  have hn : ContDiffAt ℝ 1 (fun q : E₃ => ‖q‖) p := contDiffAt_norm ℝ hp
  have hc : ContDiffAt ℝ 1 (fun q : E₃ => 1 + s - s * ‖q‖) p :=
    contDiffAt_const.sub (contDiffAt_const.mul hn)
  exact hc.smul contDiffAt_id

private theorem radial_on_sphere (s : ℝ) {p : E₃} (hp : ‖p‖ = 1) :
    radial s p = p ∧
    HasFDerivAt (radial s)
      (ContinuousLinearMap.id ℝ E₃ - s • (innerSL ℝ p).smulRight p) p := by
  have hp₀ : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hc : ContDiffAt ℝ 1 (fun q : E₃ => ‖q‖) p := contDiffAt_norm ℝ hp₀
  have hn := (hc.differentiableAt (by simp)).hasFDerivAt
  have hsquare := (hn.pow 2).fderiv.symm.trans (fderiv_norm_sq_apply p)
  have hn' : HasFDerivAt (fun q : E₃ => ‖q‖) (innerSL ℝ p) p := by
    apply hn.congr_fderiv
    ext h
    have hx := congrArg (fun L : E₃ →L[ℝ] ℝ => L h) hsquare
    simp [hp, smul_apply] at hx
    change (fderiv ℝ (fun q : E₃ => ‖q‖) p) h = ⟪p, h⟫_ℝ
    exact hx
  have hscale : 1 + s - s * ‖p‖ = 1 := by rw [hp]; ring
  refine ⟨by simp [radial, hscale], ?_⟩
  have ha := (hasFDerivAt_const (1 + s) p).sub (hn'.const_mul s)
  refine (ha.smul (hasFDerivAt_id p)).congr_fderiv ?_
  ext h
  simp [hscale, mul_smul, sub_eq_add_neg]

private theorem reflected_matches {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E₃ → F) (hf : Differentiable ℝ f) {p : E₃}
    (hp : ‖p‖ = 1) :
    f p = (3 : ℝ) • f (radial 2 p) - (2 : ℝ) • f (radial 3 p) ∧
    HasFDerivAt (fun q => (3 : ℝ) • f (radial 2 q) - (2 : ℝ) • f (radial 3 q))
      (fderiv ℝ f p) p := by
  obtain ⟨h₂, hd₂⟩ := radial_on_sphere 2 hp
  obtain ⟨h₃, hd₃⟩ := radial_on_sphere 3 hp
  refine ⟨?_, ?_⟩
  · rw [h₂, h₃]
    rw [← sub_smul]
    norm_num
  · have h₂' := ((hf (radial 2 p)).hasFDerivAt.comp p hd₂).const_smul (3 : ℝ)
    have h₃' := ((hf (radial 3 p)).hasFDerivAt.comp p hd₃).const_smul (2 : ℝ)
    refine (h₂'.sub h₃').congr_fderiv ?_
    ext h
    simp only [h₂, h₃, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
    simp only [smul_sub, ← mul_smul]
    have hs : (3 : ℝ) * 2 = 2 * 3 := by norm_num
    rw [hs, sub_sub_sub_cancel_right, ← sub_smul]
    norm_num

private theorem closedBall_glue {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : E₃ → F) (hf : ContDiff ℝ 1 f)
    (hg : ∀ p ≠ 0, ContDiffAt ℝ 1 g p)
    (hmatch : ∀ p : E₃, ‖p‖ = 1 → f p = g p ∧ HasFDerivAt g (fderiv ℝ f p) p) :
    ContDiff ℝ 1 ((Metric.closedBall (0 : E₃) 1).piecewise f g) := by
  classical
  let S := Metric.closedBall (0 : E₃) 1
  let v := S.piecewise f g
  have hu : Differentiable ℝ f := hf.differentiable (by simp)
  have hfront : ∀ p ∈ frontier S, ‖p‖ = 1 := by
    intro p hp
    simpa [Metric.mem_sphere, dist_zero_right] using
      (Metric.frontier_closedBall_subset_sphere hp)
  have hclosed : closure Sᶜ ⊆ {p : E₃ | 1 ≤ ‖p‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro p hp
    have hp' : ¬ ‖p‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hp
    exact (lt_of_not_ge hp').le
  have hD : ∀ p : E₃, HasFDerivAt v
      (S.piecewise (fderiv ℝ f) (fderiv ℝ g) p) p := by
    intro p
    rcases lt_trichotomy ‖p‖ (1 : ℝ) with hp | hp | hp
    · have hpB : p ∈ Metric.ball (0 : E₃) 1 := by simpa [Metric.mem_ball, dist_zero_right]
      have hpS : p ∈ S := Metric.ball_subset_closedBall hpB
      rw [Set.piecewise_eq_of_mem S _ _ hpS]
      apply (hu p).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [Metric.isOpen_ball.mem_nhds hpB] with q hq
      exact Set.piecewise_eq_of_mem S _ _ (Metric.ball_subset_closedBall hq)
    · have hpS : p ∈ S := by simp [S, Metric.mem_closedBall, dist_zero_right, hp]
      rw [Set.piecewise_eq_of_mem S _ _ hpS]
      have hi : HasFDerivWithinAt v (fderiv ℝ f p) S p :=
        (hu p).hasFDerivAt.hasFDerivWithinAt.congr' (fun q hq =>
          Set.piecewise_eq_of_mem S _ _ hq) hpS
      have ho : HasFDerivWithinAt v (fderiv ℝ f p) Sᶜ p :=
        (hmatch p hp).2.hasFDerivWithinAt.congr
          (fun q hq => Set.piecewise_eq_of_notMem S _ _ hq)
          ((Set.piecewise_eq_of_mem S _ _ hpS).trans (hmatch p hp).1)
      exact (by simpa only [union_compl_self] using hi.union ho :
        HasFDerivWithinAt v (fderiv ℝ f p) univ p).hasFDerivAt_of_univ
    · have hpS : p ∈ Sᶜ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hp
      have hp₀ : p ≠ 0 := by
        intro he
        norm_num [he] at hp
      rw [Set.piecewise_eq_of_notMem S _ _ hpS]
      apply ((hg p hp₀).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hpS] with q hq
      exact Set.piecewise_eq_of_notMem S _ _ hq
  have hformula : fderiv ℝ v = S.piecewise (fderiv ℝ f) (fderiv ℝ g) :=
    funext fun p => (hD p).fderiv
  refine contDiff_one_iff_fderiv.mpr ⟨fun p => (hD p).differentiableAt, ?_⟩
  rw [hformula]
  apply continuous_piecewise
  · intro p hp
    exact ((hmatch p (hfront p hp)).2.fderiv).symm
  · exact (hf.continuous_fderiv (by simp)).continuousOn
  · intro p hp
    have hb : 1 ≤ ‖p‖ := hclosed hp
    have hp₀ : p ≠ 0 := by
      intro he
      norm_num [he] at hb
    exact ((hg p hp₀).continuousAt_fderiv (by simp)).continuousWithinAt

private theorem cutoff_sample_bound {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : E₃ → ℝ} {f : E₃ → F} {p : E₃} {s K : ℝ}
    (hb : DifferentiableAt ℝ b p) (hf : DifferentiableAt ℝ f (radial s p))
    (hp : p ≠ 0) (hK : 1 ≤ K)
    (hb₀ : ‖b p‖ ≤ K) (hb₁ : ‖fderiv ℝ b p‖ ≤ K)
    (hr : ‖fderiv ℝ (radial s) p‖ ≤ K) :
    ‖fderiv ℝ (fun q => b q • f (radial s q)) p‖ ≤
      K ^ 2 * (‖f (radial s p)‖ + ‖fderiv ℝ f (radial s p)‖) := by
  let L := fderiv ℝ f (radial s p)
  let R := fderiv ℝ (radial s) p
  have hd := (hf.hasFDerivAt.comp p
    ((radial_contDiffAt s hp).differentiableAt (by simp)).hasFDerivAt)
  have he : fderiv ℝ (fun q => b q • f (radial s q)) p =
      b p • L.comp R + (fderiv ℝ b p).smulRight (f (radial s p)) :=
    (hb.hasFDerivAt.smul hd).fderiv
  have hK₀ : 0 ≤ K := by linarith
  have hK₂ : K ≤ K^2 := by nlinarith
  rw [he]
  calc
    ‖b p • L.comp R + (fderiv ℝ b p).smulRight (f (radial s p))‖ ≤
        ‖b p • L.comp R‖ + ‖(fderiv ℝ b p).smulRight (f (radial s p))‖ := norm_add_le _ _
    _ ≤ (K * K) * ‖L‖ + K ^ 2 * ‖f (radial s p)‖ := by
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      have hcomp := ContinuousLinearMap.opNorm_comp_le L R
      have hL : ‖L.comp R‖ ≤ ‖L‖ * K :=
        hcomp.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
      have ha := mul_le_mul hb₀ hL (norm_nonneg _) hK₀
      have hb' := mul_le_mul_of_nonneg_right (hb₁.trans hK₂) (norm_nonneg (f (radial s p)))
      nlinarith only [ha, hb']
    _ = _ := by change _ = K^2 * (‖f (radial s p)‖ + ‖L‖); ring


theorem the_two_radial_samples_match_the_sphere_first_derivative_and_give_a_compact_controlled_extension :
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    let E := EuclideanSpace ℝ (Fin 3)
    let A := {p : E | 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8}
    let ρ := fun (s : ℝ) (p : E) => (1+s-s*‖p‖) • p
    let J := fun (u : E → F) (p : E) => ‖u p‖ ^ 2 + ‖fderiv ℝ u p‖ ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → F, ContDiff ℝ 1 u →
      ∃ w : E → F, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        EqOn w u (Metric.closedBall (0 : E) 1) ∧
        (∀ p : E, 9/8 < ‖p‖ → w p = 0) ∧
        (∀ p ∈ A, ‖fderiv ℝ w p‖ ^ 2 ≤ C * (J u (ρ 2 p) + J u (ρ 3 p))) := by
  intro F _ _ _
  dsimp only
  change ∃ C : ℝ, 0 < C ∧ ∀ f : E₃ → F, ContDiff ℝ 1 f →
    ∃ w : E₃ → F, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      EqOn w f (Metric.closedBall (0 : E₃) 1) ∧
      (∀ p : E₃, 9/8 < ‖p‖ → w p = 0) ∧
      (∀ p : E₃, (1 < ‖p‖ ∧ ‖p‖ ≤ 9/8) →
        ‖fderiv ℝ w p‖ ^ 2 ≤ C *
          ((‖f (radial 2 p)‖ ^ 2 + ‖fderiv ℝ f (radial 2 p)‖ ^ 2) +
           (‖f (radial 3 p)‖ ^ 2 + ‖fderiv ℝ f (radial 3 p)‖ ^ 2)))
  classical
  let β : ContDiffBump (0 : E₃) := ⟨17/16, 9/8, by norm_num, by norm_num⟩
  let b : E₃ → ℝ := β
  let S := Metric.closedBall (0 : E₃) 1
  let A₀ := {p : E₃ | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 9/8}
  have hA : IsCompact A₀ := by
    have he : A₀ = Metric.closedBall (0 : E₃) (9/8) ∩ {p : E₃ | 1 ≤ ‖p‖} := by
      ext p
      simp [A₀, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hA₀ : ∀ p ∈ A₀, p ≠ 0 := by
    rintro p ⟨hp, _⟩ he
    norm_num [he] at hp
  have hb : ContDiff ℝ 1 b := β.contDiff
  let Q : E₃ → ℝ := fun p => ‖b p‖ + ‖fderiv ℝ b p‖ +
    ‖fderiv ℝ (radial 2) p‖ + ‖fderiv ℝ (radial 3) p‖
  have hrad (s : ℝ) : ContinuousOn (fun p => ‖fderiv ℝ (radial s) p‖) A₀ :=
    fun p hp => ((radial_contDiffAt s (hA₀ p hp)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  have hQ : ContinuousOn Q A₀ :=
    ((hb.continuous.norm.continuousOn.add
      (hb.continuous_fderiv (by simp)).norm.continuousOn).add (hrad 2)).add (hrad 3)
  obtain ⟨k, hk⟩ := hA.bddAbove_image hQ
  let K := max 1 k
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hbound (p : E₃) (hp : p ∈ A₀) : Q p ≤ K :=
    (hk ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  refine ⟨4 * (3 * K^2)^2, by positivity, ?_⟩
  intro f hf
  let g := fun p => (3 : ℝ) • f (radial 2 p) - (2 : ℝ) • f (radial 3 p)
  let v := S.piecewise f g
  let w : E₃ → F := fun p => b p • v p
  have hg (p : E₃) (hp : p ≠ 0) : ContDiffAt ℝ 1 g p :=
    (ContDiffAt.const_smul 3 (hf.contDiffAt.comp p (radial_contDiffAt 2 hp))).sub
      (ContDiffAt.const_smul 2 (hf.contDiffAt.comp p (radial_contDiffAt 3 hp)))
  have hv : ContDiff ℝ 1 v :=
    closedBall_glue f g hf hg (fun p hp => reflected_matches f (hf.differentiable (by simp)) hp)
  have hw : ContDiff ℝ 1 w := hb.smul hv
  have hzero (p : E₃) (hp : 9/8 < ‖p‖) : w p = 0 := by
    have hβ : b p = 0 := β.zero_of_le_dist (by simpa [β, dist_zero_right] using hp.le)
    simp [w, hβ]
  have hcompact : HasCompactSupport w := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E₃) (9/8))
    intro p hp
    exact hzero p (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)
  refine ⟨w, hw, hcompact, ?_, hzero, ?_⟩
  · intro p hp
    have hβ : b p = 1 := by
      apply β.one_of_mem_closedBall
      exact Metric.closedBall_subset_closedBall (by norm_num [β]) hp
    simp [w, hβ, v, S, Set.piecewise_eq_of_mem _ _ _ hp]
  · intro p hp
    have hpA : p ∈ A₀ := ⟨hp.1.le, hp.2⟩
    have hQp := hbound p hpA
    dsimp only [Q] at hQp
    have hb₀n := norm_nonneg (b p)
    have hb₁n := norm_nonneg (fderiv ℝ b p)
    have hr₂n := norm_nonneg (fderiv ℝ (radial 2) p)
    have hr₃n := norm_nonneg (fderiv ℝ (radial 3) p)
    have hb₀ : ‖b p‖ ≤ K := by linarith only [hQp, hb₁n, hr₂n, hr₃n]
    have hb₁ : ‖fderiv ℝ b p‖ ≤ K := by linarith only [hQp, hb₀n, hr₂n, hr₃n]
    have hr₂ : ‖fderiv ℝ (radial 2) p‖ ≤ K := by linarith only [hQp, hb₀n, hb₁n, hr₃n]
    have hr₃ : ‖fderiv ℝ (radial 3) p‖ ≤ K := by linarith only [hQp, hb₀n, hb₁n, hr₂n]
    let w₂ := fun q => b q • f (radial 2 q)
    let w₃ := fun q => b q • f (radial 3 q)
    have hloc : w =ᶠ[𝓝 p] fun q => (3 : ℝ) • w₂ q - (2 : ℝ) • w₃ q := by
      have hps : p ∈ Sᶜ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hp.1
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hps] with q hq
      change b q • S.piecewise f g q = _
      rw [Set.piecewise_eq_of_notMem S _ _ hq]
      dsimp only [g, w₂, w₃]
      rw [smul_sub, smul_comm (b q) (3 : ℝ), smul_comm (b q) (2 : ℝ)]
    have hbD := (hb.differentiable (by simp)) p
    have hfD := hf.differentiable (by simp)
    have hp₀ := hA₀ p hpA
    have hwD (s : ℝ) : DifferentiableAt ℝ (fun q => b q • f (radial s q)) p :=
      hbD.smul ((hfD (radial s p)).comp p ((radial_contDiffAt s hp₀).differentiableAt (by simp)))
    have hdw : fderiv ℝ w p = (3 : ℝ) • fderiv ℝ w₂ p - (2 : ℝ) • fderiv ℝ w₃ p :=
      (((hwD 2).hasFDerivAt.const_smul (3 : ℝ)).sub
        ((hwD 3).hasFDerivAt.const_smul (2 : ℝ))).congr_of_eventuallyEq hloc |>.fderiv
    have hd₂ := cutoff_sample_bound hbD (hfD (radial 2 p)) hp₀ hK hb₀ hb₁ hr₂
    have hd₃ := cutoff_sample_bound hbD (hfD (radial 3 p)) hp₀ hK hb₀ hb₁ hr₃
    change ‖fderiv ℝ w₂ p‖ ≤ _ at hd₂
    change ‖fderiv ℝ w₃ p‖ ≤ _ at hd₃
    let a := ‖f (radial 2 p)‖
    let d := ‖fderiv ℝ f (radial 2 p)‖
    let c := ‖f (radial 3 p)‖
    let e := ‖fderiv ℝ f (radial 3 p)‖
    have he : ‖fderiv ℝ w p‖ ≤ (3 * K^2) * (a + d + c + e) := by
      rw [hdw]
      calc
        _ ≤ ‖(3 : ℝ) • fderiv ℝ w₂ p‖ + ‖(2 : ℝ) • fderiv ℝ w₃ p‖ := norm_sub_le _ _
        _ ≤ 3 * (K^2 * (a + d)) + 3 * (K^2 * (c + e)) := by
          have hpos : 0 ≤ ‖fderiv ℝ w₃ p‖ := norm_nonneg _
          rw [norm_smul, norm_smul]
          norm_num
          change ‖fderiv ℝ w₂ p‖ ≤ K^2 * (a + d) at hd₂
          change ‖fderiv ℝ w₃ p‖ ≤ K^2 * (c + e) at hd₃
          linarith
        _ = _ := by ring
    have hsquare : (a + d + c + e)^2 ≤ 4 * ((a^2 + d^2) + (c^2 + e^2)) := by
      nlinarith only [sq_nonneg (a-d), sq_nonneg (a-c), sq_nonneg (a-e),
        sq_nonneg (d-c), sq_nonneg (d-e), sq_nonneg (c-e)]
    change ‖fderiv ℝ w p‖ ^ 2 ≤ 4 * (3 * K^2)^2 * ((a^2 + d^2) + (c^2 + e^2))
    calc
      _ ≤ ((3 * K^2) * (a + d + c + e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      _ = (3 * K^2)^2 * (a + d + c + e)^2 := by ring
      _ ≤ (3 * K^2)^2 * (4 * ((a^2 + d^2) + (c^2 + e^2))) :=
        mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
      _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall

