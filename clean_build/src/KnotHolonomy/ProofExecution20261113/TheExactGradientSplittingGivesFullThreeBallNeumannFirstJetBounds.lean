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

namespace KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)
private abbrev ball : Set Space := Metric.ball (0 : Space) 1

private def grad (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private def div (a : Space → Space) (p : Space) : ℝ :=
  ∑ i, ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ

private def jets (a : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ‖fderiv ℝ a p (axis i)‖ ^ 2

private def skew (a : Space → Space) (p : Space) (i j : Fin 3) : ℝ :=
  ⟪axis j, fderiv ℝ a p (axis i)⟫_ℝ - ⟪axis i, fderiv ℝ a p (axis j)⟫_ℝ

private def energy (a : Space → Space) (p : Space) : ℝ :=
  (div a p) ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (skew a p i j) ^ 2

private theorem grad_derivatives {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (grad f) ∧
      ∀ (p : Space) (i j : Fin 3),
        ⟪axis j, fderiv ℝ (grad f) p (axis i)⟫_ℝ =
          ⟪axis i, fderiv ℝ (grad f) p (axis j)⟫_ℝ := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  let D := fderiv ℝ f
  have hD : ContDiff ℝ 1 D := hf₂.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (grad f) := by
    apply (contDiff_piLp 2).2
    intro i
    exact hD.clm_apply contDiff_const
  refine ⟨hg, ?_⟩
  intro p i j
  let H := fderiv ℝ D p
  have hD' : HasFDerivAt D H p := (hD.differentiable one_ne_zero p).hasFDerivAt
  have hg' := (hg.differentiable one_ne_zero p).hasFDerivAt
  have hentry (i j : Fin 3) :
      ⟪axis j, fderiv ℝ (grad f) p (axis i)⟫_ℝ = H (axis i) (axis j) := by
    have hleft := (innerSL ℝ (axis j)).hasFDerivAt.comp p hg'
    have hright := (ContinuousLinearMap.apply ℝ ℝ (axis j)).hasFDerivAt.comp p hD'
    have heq : (fun x => ⟪axis j, grad f x⟫_ℝ) = fun x => D x (axis j) := by
      funext x
      simp [axis, EuclideanSpace.inner_single_left, grad, D]
    change HasFDerivAt (fun x => ⟪axis j, grad f x⟫_ℝ) _ p at hleft
    rw [heq] at hleft
    change HasFDerivAt (fun x => D x (axis j)) _ p at hright
    have hmaps := hleft.fderiv.symm.trans hright.fderiv
    exact congrArg (fun T : Space →L[ℝ] ℝ => T (axis i)) hmaps
  rw [hentry i j, hentry j i]
  exact (hf₂.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num) |>.eq _ _

private theorem skew_square_bound (b : Space → Space) (p : Space) :
    (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, (skew b p i j) ^ 2) ≤ 2 * jets b p := by
  let m (i j : Fin 3) := ⟪axis j, fderiv ℝ b p (axis i)⟫_ℝ
  have hrow (i : Fin 3) : (∑ j : Fin 3, m i j ^ 2) = ‖fderiv ℝ b p (axis i)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    simp [m, axis, EuclideanSpace.inner_single_left]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, m i j ^ 2) = jets b p := by
    exact Finset.sum_congr rfl (fun i _ => hrow i)
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3, m j i ^ 2) = jets b p := by
    rw [Finset.sum_comm]
    exact hsum
  have hpoint (i j : Fin 3) : (skew b p i j) ^ 2 ≤ 2 * m i j ^ 2 + 2 * m j i ^ 2 := by
    change (m i j - m j i) ^ 2 ≤ _
    nlinarith [sq_nonneg (m i j + m j i)]
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ => hpoint i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hswap] at hle
  linarith

private theorem integrable_ball {u : Space → ℝ} (hu : Continuous u) : IntegrableOn u ball :=
  (hu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

private theorem jet_integrable {u : Space → Space} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (jets u) ball := by
  apply integrable_ball
  exact continuous_finsetSum _ (fun i _ =>
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)

private theorem mass_split (b : Space → Space) (f : Space → ℝ)
    (hb : Continuous b) (hg : Continuous (grad f))
    (horth : (∫ p in ball, fderiv ℝ f p (b p - grad f p)) = 0) :
    (∫ p in ball, ‖b p‖ ^ 2) =
      (∫ p in ball, ‖b p - grad f p‖ ^ 2) + (∫ p in ball, ‖grad f p‖ ^ 2) := by
  let a := fun p => b p - grad f p
  have hinner (p x : Space) : ⟪grad f p, x⟫_ℝ = fderiv ℝ f p x := by
    have hrepr : (∑ i : Fin 3, x i • axis i) = x := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
    calc
      _ = ∑ i : Fin 3, x i * fderiv ℝ f p (axis i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, grad]
      _ = fderiv ℝ f p (∑ i : Fin 3, x i • axis i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
      _ = _ := congrArg _ hrepr
  have hmass : (fun p => ‖b p‖ ^ 2) =
      fun p => (‖grad f p‖ ^ 2 + ‖a p‖ ^ 2) + 2 * ⟪grad f p, a p⟫_ℝ := by
    funext p
    have hsum : grad f p + a p = b p := by simp [a, add_sub_cancel]
    rw [← hsum, norm_add_sq_real]
    ring
  have ha : Continuous a := hb.sub hg
  have hmassG : IntegrableOn (fun p => ‖grad f p‖ ^ 2) ball := integrable_ball (hg.norm.pow 2)
  have hmassA : IntegrableOn (fun p => ‖a p‖ ^ 2) ball := integrable_ball (ha.norm.pow 2)
  have hcross : IntegrableOn (fun p => 2 * ⟪grad f p, a p⟫_ℝ) ball :=
    integrable_ball (continuous_const.mul (hg.inner ha))
  change (∫ p in ball, ‖b p‖ ^ 2) = (∫ p in ball, ‖a p‖ ^ 2) + _
  rw [hmass]
  calc
    _ = (∫ p in ball, ‖grad f p‖ ^ 2 + ‖a p‖ ^ 2) +
        (∫ p in ball, 2 * ⟪grad f p, a p⟫_ℝ) := by
          simpa only [Pi.add_apply] using integral_add (hmassG.add hmassA) hcross
    _ = _ := by
      rw [integral_add hmassG hmassA, integral_const_mul]
      simp only [hinner]
      change (∫ p in ball, ‖grad f p‖ ^ 2) + (∫ p in ball, ‖a p‖ ^ 2) +
        2 * (∫ p in ball, fderiv ℝ f p (a p)) = _
      rw [horth, mul_zero, add_zero, add_comm]

theorem the_true_gradient_part_is_curl_free_and_the_neumann_splitting_controls_both_first_jets :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let jets := fun (a : E → E) (p : E) =>
      ∑ i, ‖fderiv ℝ a p (e i)‖ ^ 2
    let skew := fun (a : E → E) (p : E) (i j : Fin 3) =>
      ⟪e j, fderiv ℝ a p (e i)⟫_ℝ - ⟪e i, fderiv ℝ a p (e j)⟫_ℝ
    let energy := fun (a : E → E) (p : E) =>
      (div a p)^2 + (1 / 2 : ℝ) * ∑ i, ∑ j, (skew a p i j)^2
    let J := fun (b : E → E) => ∫ p in B, ‖b p‖^2 + jets b p
    ∀ (b : E → E) (f : E → ℝ), ContDiff ℝ 2 b → ContDiff ℝ ∞ f →
    let a := fun p => b p - grad f p
    (∀ p ∈ B, div a p = 0) →
    (∫ p in B, fderiv ℝ f p (a p)) = 0 →
    (∫ p in B, jets a p) ≤ (∫ p in B, energy a p) →
    (∀ p i j, skew a p i j = skew b p i j) ∧
      (∀ p ∈ B, energy a p ≤ 2 * jets b p) ∧
      (∫ p in B, ‖b p‖^2) = (∫ p in B, ‖a p‖^2) + (∫ p in B, ‖grad f p‖^2) ∧
      J a ≤ 2 * J b ∧ J (grad f) ≤ 6 * J b := by
  dsimp only
  intro b f hb hf hdiv horth hj
  let g := grad f
  let a := fun p => b p - g p
  let J := fun (v : Space → Space) => ∫ p in ball, ‖v p‖ ^ 2 + jets v p
  change (∀ p ∈ ball, div a p = 0) at hdiv
  change (∫ p in ball, jets a p) ≤ (∫ p in ball, energy a p) at hj
  change (∀ p i j, skew a p i j = skew b p i j) ∧
    (∀ p ∈ ball, energy a p ≤ 2 * jets b p) ∧
    ((∫ p in ball, ‖b p‖ ^ 2) =
      (∫ p in ball, ‖a p‖ ^ 2) + (∫ p in ball, ‖g p‖ ^ 2)) ∧
    J a ≤ 2 * J b ∧ J g ≤ 6 * J b
  obtain ⟨hg, hsym⟩ := grad_derivatives hf
  have hb₁ : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have ha : ContDiff ℝ 1 a := hb₁.sub hg
  have hDa (p : Space) : fderiv ℝ a p = fderiv ℝ b p - fderiv ℝ g p :=
    ((hb₁.differentiable one_ne_zero p).hasFDerivAt.sub
      (hg.differentiable one_ne_zero p).hasFDerivAt).fderiv
  have hskew (p : Space) (i j : Fin 3) : skew a p i j = skew b p i j := by
    simp only [skew, hDa, sub_apply, inner_sub_right]
    rw [show ⟪axis j, fderiv ℝ g p (axis i)⟫_ℝ = _ from hsym p i j]
    ring
  have henergy (p : Space) (hp : p ∈ ball) : energy a p ≤ 2 * jets b p := by
    simp only [energy, hdiv p hp, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, hskew]
    exact skew_square_bound b p
  have hmass : (∫ p in ball, ‖b p‖ ^ 2) =
      (∫ p in ball, ‖a p‖ ^ 2) + (∫ p in ball, ‖g p‖ ^ 2) :=
    mass_split b f hb.continuous hg.continuous horth
  refine ⟨hskew, henergy, hmass, ?_⟩
  have hderiv_cont (i : Fin 3) : Continuous (fun p => fderiv ℝ a p (axis i)) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hentry_cont (i j : Fin 3) :
      Continuous (fun p => ⟪axis j, fderiv ℝ a p (axis i)⟫_ℝ) :=
    continuous_const.inner (hderiv_cont i)
  have henergy_int : IntegrableOn (energy a) ball := by
    apply integrable_ball
    unfold energy div skew
    exact (continuous_finsetSum _ (fun i _ => hentry_cont i i)).pow 2 |>.add
      (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
        continuous_finsetSum _ (fun j _ => ((hentry_cont i j).sub (hentry_cont j i)).pow 2))))
  have hja : IntegrableOn (jets a) ball := jet_integrable ha
  have hjb : IntegrableOn (jets b) ball := jet_integrable hb₁
  have hjg : IntegrableOn (jets g) ball := jet_integrable hg
  have hma : IntegrableOn (fun p => ‖a p‖ ^ 2) ball := integrable_ball (ha.continuous.norm.pow 2)
  have hmb : IntegrableOn (fun p => ‖b p‖ ^ 2) ball := integrable_ball (hb.continuous.norm.pow 2)
  have hmg : IntegrableOn (fun p => ‖g p‖ ^ 2) ball := integrable_ball (hg.continuous.norm.pow 2)
  have hJ (u : Space → Space) (hm : IntegrableOn (fun p => ‖u p‖ ^ 2) ball volume)
      (hj : IntegrableOn (jets u) ball volume) : J u =
      (∫ p in ball, ‖u p‖ ^ 2) + (∫ p in ball, jets u p) := by
    simpa only [J, Pi.add_apply] using integral_add hm hj
  have hEa : (∫ p in ball, energy a p) ≤ 2 * (∫ p in ball, jets b p) := by
    rw [← integral_const_mul]
    exact integral_mono_ae henergy_int (hjb.const_mul 2)
      ((ae_restrict_mem measurableSet_ball).mono henergy)
  have hm₁ : 0 ≤ ∫ p in ball, ‖a p‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hm₂ : 0 ≤ ∫ p in ball, ‖g p‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  constructor
  · dsimp only [J]
    rw [integral_add hma hja, integral_add hmb hjb]
    linarith
  · have hpoint (p : Space) : jets g p ≤ 2 * jets b p + 2 * jets a p := by
      have hDg (i : Fin 3) :
          fderiv ℝ g p (axis i) = fderiv ℝ b p (axis i) - fderiv ℝ a p (axis i) := by
        rw [hDa, sub_apply, sub_sub_cancel]
      unfold jets
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [hDg]
      let x := fderiv ℝ b p (axis i)
      let y := fderiv ℝ a p (axis i)
      calc
        ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
        _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have hJg : (∫ p in ball, jets g p) ≤
        2 * (∫ p in ball, jets b p) + 2 * (∫ p in ball, jets a p) := by
      calc
        _ ≤ ∫ p in ball, 2 * jets b p + 2 * jets a p :=
          integral_mono hjg ((hjb.const_mul 2).add (hja.const_mul 2)) hpoint
        _ = (∫ p in ball, 2 * jets b p) + (∫ p in ball, 2 * jets a p) :=
          integral_add (hjb.const_mul 2) (hja.const_mul 2)
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    rw [hJ g hmg hjg, hJ b hmb hjb]
    linarith

end KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds
