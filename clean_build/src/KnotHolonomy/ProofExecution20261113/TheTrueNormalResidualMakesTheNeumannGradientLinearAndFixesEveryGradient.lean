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

namespace KnotHolonomy.ProofExecution20261113.TheTrueNormalResidualMakesTheNeumannGradientLinearAndFixesEveryGradient

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private abbrev ball : Set Space := Metric.ball 0 1
private abbrev divergence (a : Space → Space) (p : Space) : ℝ :=
  ∑ i, ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ
private abbrev gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private theorem differential_is_pairing (u : Space → ℝ) (p v : Space) :
    fderiv ℝ u p v = ⟪gradient u p, v⟫_ℝ := by
  have hExpand : ∑ i : Fin 3, v i • axis i = v := by
    simpa only [axis, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v
  calc
    fderiv ℝ u p v = ∑ i : Fin 3, v i * fderiv ℝ u p (axis i) := by
      conv_lhs => rw [← hExpand]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ⟪gradient u p, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [RCLike.inner_apply]

private theorem divergence_scalar_product {u : Space → ℝ} {a : Space → Space}
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (p : Space) :
    divergence (fun q => u q • a q) p =
      fderiv ℝ u p (a p) + u p * divergence a p := by
  have hu' := (hu.differentiable (by simp) p).hasFDerivAt
  have ha' := (ha.differentiable (by simp) p).hasFDerivAt
  have hCoordinate (i : Fin 3) :
      ⟪axis i, fderiv ℝ (fun q => u q • a q) p (axis i)⟫_ℝ =
        fderiv ℝ u p (axis i) * a p i + u p * ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ := by
    change ⟪axis i, fderiv ℝ (u • a) p (axis i)⟫_ℝ = _
    rw [(hu'.smul ha').fderiv]
    simp [ContinuousLinearMap.smulRight_apply, inner_add_right,
      EuclideanSpace.inner_single_left, axis, add_comm]
  calc
    divergence (fun q => u q • a q) p =
        ∑ i : Fin 3,
          (fderiv ℝ u p (axis i) * a p i + u p * ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ) :=
      Finset.sum_congr rfl (fun i _ => hCoordinate i)
    _ = fderiv ℝ u p (a p) + u p * divergence a p := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, differential_is_pairing u p (a p)]
      congr 1
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [RCLike.inner_apply, mul_comm]

private theorem normal_residual_orthogonal {a : Space → Space}
    (ha : ContDiff ℝ ∞ a)
    (haDiv : ∀ p ∈ Metric.closedBall (0 : Space) 1, divergence a p = 0)
    (haNormal : ∀ p : Space, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0)
    (hFlux : ∀ F : Space → Space, ContDiff ℝ 1 F →
      (∀ p, ‖p‖ = 1 → ⟪p, F p⟫_ℝ = 0) → (∫ p in ball, divergence F p) = 0)
    (u : Space → ℝ) (hu : ContDiff ℝ ∞ u) :
    (∫ p in ball, fderiv ℝ u p (a p)) = 0 := by
  let F := fun p => u p • a p
  have hF : ContDiff ℝ 1 F := (hu.smul ha).of_le (by simp)
  have hFNormal (p : Space) (hp : ‖p‖ = 1) : ⟪p, F p⟫_ℝ = 0 := by
    simp [F, real_inner_smul_right, haNormal p hp]
  calc
    (∫ p in ball, fderiv ℝ u p (a p)) = ∫ p in ball, divergence F p := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro p hp
      rw [show F = (fun q => u q • a q) from rfl, divergence_scalar_product hu ha,
        haDiv p (Metric.ball_subset_closedBall hp), mul_zero, add_zero]
    _ = 0 := hFlux F hF hFNormal

private theorem gradient_of_difference {f g h : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (t : ℝ) (p : Space) :
    gradient (fun q => f q - (g q + t • h q)) p =
      gradient f p - (gradient g p + t • gradient h p) := by
  have hf' := (hf.differentiable (by simp) p).hasFDerivAt
  have hg' := (hg.differentiable (by simp) p).hasFDerivAt
  have hh' := (hh.differentiable (by simp) p).hasFDerivAt
  apply PiLp.ext
  intro i
  change fderiv ℝ (f - (g + t • h)) p (axis i) =
    fderiv ℝ f p (axis i) - (fderiv ℝ g p (axis i) + t • fderiv ℝ h p (axis i))
  rw [(hf'.sub (hg'.add (hh'.const_smul t))).fderiv,
    sub_apply, add_apply, smul_apply]

private theorem zero_gradient_from_energy {u : Space → ℝ}
    (hCont : Continuous (gradient u))
    (hZero : (∫ p in ball, fderiv ℝ u p (gradient u p)) = 0) :
    ∀ p ∈ ball, gradient u p = 0 := by
  let energy := fun p : Space => ‖gradient u p‖ ^ 2
  have hEnergy : Continuous energy := hCont.norm.pow 2
  have hInt : IntegrableOn energy ball :=
    (hEnergy.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
      Metric.ball_subset_closedBall
  have hEq : (∫ p in ball, energy p) = 0 := by
    simpa only [energy, differential_is_pairing, real_inner_self_eq_norm_sq] using hZero
  have hAE : energy =ᵐ[(volume : Measure Space).restrict ball] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg ‖gradient u p‖) hInt).mp hEq
  have hOpen : IsOpen ball := Metric.isOpen_ball
  have hPointwise : EqOn energy (fun _ => (0 : ℝ)) ball :=
    Measure.eqOn_of_ae_eq hAE hEnergy.continuousOn continuous_const.continuousOn
      (by rw [hOpen.interior_eq]; exact subset_closure)
  intro p hp
  have hSq : ‖gradient u p‖ ^ 2 = 0 := hPointwise hp
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖gradient u p‖])


theorem the_normal_solenoidal_residual_tests_every_gradient_and_forces_linearity_and_reproduction :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
    ∀ T : ↥S → (E → ℝ),
      (∀ b : ↥S, let f := T b
        let a := fun p => b.val p - grad f p
        ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ (grad f) ∧ ContDiff ℝ ∞ a ∧
        (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
        (∀ p : E, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0)) →
      (∀ F : E → E, ContDiff ℝ 1 F →
        (∀ p, ‖p‖ = 1 → ⟪p, F p⟫_ℝ = 0) → (∫ p in B, div F p) = 0) →
      (∀ b : ↥S, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p in B, fderiv ℝ u p (b.val p - grad (T b) p)) = 0) ∧
      (∀ (b c d : ↥S) (t : ℝ), (∀ p ∈ B, d.val p = b.val p + t • c.val p) →
        ∀ p ∈ B, grad (T d) p = grad (T b) p + t • grad (T c) p) ∧
      ∀ (b : ↥S) (u : E → ℝ), ContDiff ℝ ∞ u →
        (∀ p ∈ B, b.val p = grad u p) → ∀ p ∈ B, grad (T b) p = b.val p := by
  dsimp only
  intro T hT hFlux
  let residual := fun b p => b.val p - gradient (T b) p
  have hResidual (b) : ContDiff ℝ ∞ (residual b) := (hT b).2.2.1
  have hTest (b) (u : Space → ℝ) (hu : ContDiff ℝ ∞ u) :
      (∫ p in ball, fderiv ℝ u p (residual b p)) = 0 :=
    normal_residual_orthogonal (hResidual b) (hT b).2.2.2.1 (hT b).2.2.2.2 hFlux u hu
  refine ⟨hTest, ?_, ?_⟩
  · intro b c d t hInput
    let w := fun p : Space => T d p - (T b p + t • T c p)
    have hSmooth : ContDiff ℝ ∞ w :=
      (hT d).1.sub ((hT b).1.add ((hT c).1.const_smul t))
    have hGrad (p : Space) :
        gradient w p = gradient (T d) p - (gradient (T b) p + t • gradient (T c) p) :=
      gradient_of_difference (hT d).1 (hT b).1 (hT c).1 t p
    have hGradCont : Continuous (gradient w) :=
      (continuous_congr hGrad).mpr <|
        (hT d).2.1.continuous.sub ((hT b).2.1.continuous.add ((hT c).2.1.continuous.const_smul t))
    have hVector (p : Space) (hp : p ∈ ball) :
        gradient w p = residual b p + t • residual c p - residual d p := by
      rw [hGrad]
      change _ = (b.val p - gradient (T b) p) + t • (c.val p - gradient (T c) p) -
        (d.val p - gradient (T d) p)
      rw [hInput p hp, smul_sub]
      abel
    let pairing := fun v p => fderiv ℝ w p (residual v p)
    have hIntegrable (v) : IntegrableOn (pairing v) ball := by
      have hPairCont : Continuous (pairing v) :=
        (hSmooth.continuous_fderiv (by simp)).clm_apply (hResidual v).continuous
      exact (hPairCont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
        Metric.ball_subset_closedBall
    have hScaled : IntegrableOn (fun p => t * pairing c p) ball :=
      (hIntegrable c).const_mul t
    have hSum : IntegrableOn (fun p => pairing b p + t * pairing c p) ball :=
      (hIntegrable b).add hScaled
    have hPairZero (v) : (∫ p in ball, pairing v p) = 0 := hTest v w hSmooth
    have hZero : (∫ p in ball, fderiv ℝ w p (gradient w p)) = 0 := by
      calc
        (∫ p in ball, fderiv ℝ w p (gradient w p)) =
            ∫ p in ball, (pairing b p + t * pairing c p) - pairing d p := by
          apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          intro p hp
          change fderiv ℝ w p (gradient w p) = pairing b p + t * pairing c p - pairing d p
          rw [hVector p hp, map_sub, map_add, map_smul]
          rfl
        _ = 0 := by
          rw [integral_sub hSum (hIntegrable d),
            integral_add (hIntegrable b) hScaled, integral_const_mul,
            hPairZero b, hPairZero c, hPairZero d]
          ring
    intro p hp
    exact sub_eq_zero.mp ((hGrad p).symm.trans (zero_gradient_from_energy hGradCont hZero p hp))
  · intro b u hu hInput
    let w := fun p : Space => u p - T b p
    have hSmooth : ContDiff ℝ ∞ w := hu.sub (hT b).1
    have hGrad (p : Space) : gradient w p = gradient u p - gradient (T b) p := by
      simpa using gradient_of_difference hu (hT b).1 (hT b).1 0 p
    have hGradCont : Continuous (gradient w) := by
      apply (continuous_congr hGrad).mpr
      have hDeriv : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
      have hGradient : Continuous (gradient u) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        apply continuous_pi
        intro i
        exact hDeriv.clm_apply continuous_const
      exact hGradient.sub (hT b).2.1.continuous
    have hZero : (∫ p in ball, fderiv ℝ w p (gradient w p)) = 0 := by
      calc
        (∫ p in ball, fderiv ℝ w p (gradient w p)) =
            ∫ p in ball, fderiv ℝ w p (residual b p) := by
          apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          intro p hp
          change fderiv ℝ w p (gradient w p) = fderiv ℝ w p (residual b p)
          have hAt : b.val p = gradient u p := hInput p hp
          rw [hGrad p, ← hAt]
        _ = 0 := hTest b w hSmooth
    intro p hp
    have hEq := sub_eq_zero.mp ((hGrad p).symm.trans (zero_gradient_from_energy hGradCont hZero p hp))
    exact hEq.symm.trans (hInput p hp).symm

end KnotHolonomy.ProofExecution20261113.TheTrueNormalResidualMakesTheNeumannGradientLinearAndFixesEveryGradient

