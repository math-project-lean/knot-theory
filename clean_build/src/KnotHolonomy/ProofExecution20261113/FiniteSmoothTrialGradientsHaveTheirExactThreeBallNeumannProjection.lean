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

namespace KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private abbrev ball : Set Space := Metric.ball (0 : Space) 1

private abbrev ballMeasure : Measure Space := volume.restrict ball

private abbrev BallL2 := Lp Space 2 ballMeasure

private def gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private theorem continuous_gradient {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradient f) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  exact continuous_pi fun i =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem gradient_inner (f : Space → ℝ) (p x : Space) :
    ⟪gradient f p, x⟫_ℝ = fderiv ℝ f p x := by
  have hCoordinates :
      (∑ i : Fin 3, x i • axis i) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  calc
    ⟪gradient f p, x⟫_ℝ = ∑ i : Fin 3, x i * fderiv ℝ f p (axis i) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, gradient]
    _ = fderiv ℝ f p (∑ i : Fin 3, x i • axis i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
    _ = fderiv ℝ f p x := congrArg _ hCoordinates

private theorem memLp_ball {F : Space → Space} (hF : Continuous F) :
    MemLp F 2 ballMeasure := by
  refine (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 ?_
  exact ((hF.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Space) 1)).mono_set Metric.ball_subset_closedBall

private theorem ball_inner {F G : Space → Space} (hF : MemLp F 2 ballMeasure)
    (hG : MemLp G 2 ballMeasure) :
    ⟪hF.toLp F, hG.toLp G⟫_ℝ = ∫ p in ball, ⟪F p, G p⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with p hp hq
  rw [hp, hq]

private theorem continuous_eq_on_closedBall {F G : Space → Space}
    (hF : Continuous F) (hG : Continuous G) (hEq : F =ᵐ[ballMeasure] G) :
    Set.EqOn F G (Metric.closedBall (0 : Space) 1) := by
  have hOpen : IsOpen ({p | F p ≠ G p} ∩ ball) :=
    (isOpen_ne_fun hF hG).inter Metric.isOpen_ball
  have hNull : volume ({p | F p ≠ G p} ∩ ball) = 0 := by
    have h := ae_iff.mp hEq
    rw [Measure.restrict_apply ((isOpen_ne_fun hF hG).measurableSet)] at h
    exact h
  have hOn : ball ⊆ {p | F p = G p} := by
    intro p hp
    by_contra hne
    exact (hOpen.measure_pos volume ⟨p, hne, hp⟩).ne' hNull
  have hClosure := closure_minimal hOn (isClosed_eq hF hG)
  rw [show closure ball = Metric.closedBall (0 : Space) 1 from
    closure_ball (0 : Space) (by norm_num)] at hClosure
  exact hClosure


theorem finite_smooth_gradient_spaces_have_the_actual_orthogonal_projection_and_unique_gradient_values :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    ∀ W : Submodule ℝ (E → ℝ), Submodule.FG W →
    (∀ f ∈ W, ContDiff ℝ ∞ f) →
    ∀ b : E → E, Continuous b →
    ∃ f ∈ W, let a := fun p => b p - grad f p
    (∀ v ∈ W, (∫ p in B, fderiv ℝ v p (a p)) = 0) ∧
    ((∫ p in B, ‖b p‖^2) =
      (∫ p in B, ‖a p‖^2) + (∫ p in B, ‖grad f p‖^2)) ∧
    (∀ v ∈ W, (∫ p in B, ‖b p - grad v p‖^2) =
      (∫ p in B, ‖a p‖^2) + (∫ p in B, ‖grad f p - grad v p‖^2)) ∧
    (∀ v ∈ W, (∀ w ∈ W, (∫ p in B, fderiv ℝ w p (b p - grad v p)) = 0) →
      ∀ p ∈ Metric.closedBall (0 : E) 1, grad v p = grad f p) := by
  dsimp only
  intro W hW hSmooth b hb
  let : Module.Finite ℝ W := Module.Finite.of_fg hW
  let hGrad (v : W) : MemLp (gradient v) 2 ballMeasure :=
    memLp_ball (continuous_gradient (hSmooth v v.property))
  let T : W →ₗ[ℝ] BallL2 :=
    { toFun := fun v => (hGrad v).toLp (gradient v)
      map_add' := by
        intro v w
        have hEq : gradient (↑(v + w) : Space → ℝ) = gradient v + gradient w := by
          funext p
          apply PiLp.ext
          intro i
          change fderiv ℝ ((↑v : Space → ℝ) + (↑w : Space → ℝ)) p (axis i) =
            fderiv ℝ (↑v : Space → ℝ) p (axis i) + fderiv ℝ (↑w : Space → ℝ) p (axis i)
          simp only [fderiv_add ((hSmooth v v.property).differentiable (by simp) p)
            ((hSmooth w w.property).differentiable (by simp) p), _root_.add_apply]
        rw [← MemLp.toLp_add (hGrad v) (hGrad w)]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hEq))
      map_smul' := by
        intro c v
        have hEq : gradient (↑(c • v) : Space → ℝ) = c • gradient v := by
          funext p
          apply PiLp.ext
          intro i
          change fderiv ℝ (c • (↑v : Space → ℝ)) p (axis i) =
            c • fderiv ℝ (↑v : Space → ℝ) p (axis i)
          simp only [fderiv_const_smul ((hSmooth v v.property).differentiable (by simp) p) c,
            _root_.smul_apply]
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hGrad v)]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hEq)) }
  have hClosed : IsClosed (T.range : Set BallL2) := T.range.closed_of_finiteDimensional
  let : CompleteSpace T.range := hClosed.completeSpace_coe
  let hB := memLp_ball hb
  let z : BallL2 := hB.toLp b
  obtain ⟨f, hf⟩ : ∃ f : W, T f = T.range.starProjection z :=
    T.range.starProjection_apply_mem z
  let r : BallL2 := z - T f
  have hr : r ∈ T.rangeᗮ := by
    change z - T f ∈ T.rangeᗮ
    rw [hf]
    exact T.range.sub_starProjection_mem_orthogonal z
  have hOrth (q : BallL2) (hq : q ∈ T.range) : ⟪q, r⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal T.range r).mp hr q hq
  have hTrial (v : W) : T v ∈ T.range := ⟨v, rfl⟩
  have hResidual (v : W) :
      (hB.sub (hGrad v)).toLp (fun p => b p - gradient v p) = z - T v :=
    MemLp.toLp_sub hB (hGrad v)
  have hPair (w v : W) :
      ⟪T w, z - T v⟫_ℝ =
        ∫ p in ball, fderiv ℝ (↑w : Space → ℝ) p (b p - gradient v p) := by
    rw [← hResidual v]
    exact (ball_inner (hGrad w) (hB.sub (hGrad v))).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun p =>
        gradient_inner w p (b p - gradient v p)))
  have hEnergy {G : Space → Space} (hg : MemLp G 2 ballMeasure) :
      ‖hg.toLp G‖ ^ 2 = ∫ p in ball, ‖G p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ball_inner hg hg]
    simp only [real_inner_self_eq_norm_sq]
  have hSqResidual (v : W) :
      ‖z - T v‖ ^ 2 = ∫ p in ball, ‖b p - gradient v p‖ ^ 2 :=
    (congrArg (fun q : BallL2 => ‖q‖ ^ 2) (hResidual v).symm).trans (hEnergy _)
  have hSqDifference (v : W) :
      ‖T f - T v‖ ^ 2 = ∫ p in ball, ‖gradient f p - gradient v p‖ ^ 2 := by
    change ‖(hGrad f).toLp (gradient f) - (hGrad v).toLp (gradient v)‖ ^ 2 = _
    rw [← MemLp.toLp_sub (hGrad f) (hGrad v)]
    exact hEnergy _
  refine ⟨f, f.property, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (hPair ⟨v, hv⟩ f).symm.trans (hOrth _ (hTrial ⟨v, hv⟩))
  · change (∫ p in ball, ‖b p‖ ^ 2) =
      (∫ p in ball, ‖b p - gradient f p‖ ^ 2) + (∫ p in ball, ‖gradient f p‖ ^ 2)
    rw [← hEnergy hB, ← hSqResidual f, ← hEnergy (hGrad f)]
    change ‖z‖ ^ 2 = ‖r‖ ^ 2 + ‖T f‖ ^ 2
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (hOrth _ (hTrial f))
    rw [show T f + r = z by dsimp [r]; abel] at h
    simpa only [pow_two, add_comm] using h
  · intro v hv
    let w : W := ⟨v, hv⟩
    change (∫ p in ball, ‖b p - gradient w p‖ ^ 2) =
      (∫ p in ball, ‖b p - gradient f p‖ ^ 2) +
      (∫ p in ball, ‖gradient f p - gradient w p‖ ^ 2)
    rw [← hSqResidual w, ← hSqResidual f, ← hSqDifference w]
    have hMem : T f - T w ∈ T.range := T.range.sub_mem (hTrial f) (hTrial w)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (hOrth _ hMem)
    rw [show T f - T w + r = z - T w by dsimp [r]; abel] at h
    simpa only [pow_two, add_comm] using h
  · intro v hv hZero
    let w : W := ⟨v, hv⟩
    let q : BallL2 := T w - T f
    have hq : q ∈ T.range := T.range.sub_mem (hTrial w) (hTrial f)
    have hwOrth : ⟪q, z - T w⟫_ℝ = 0 := by
      obtain ⟨u, hu⟩ := hq
      rw [← hu, hPair]
      exact hZero u u.property
    have hSelf : ⟪q, q⟫_ℝ = 0 := by
      have hDifference : q = r - (z - T w) := by
        dsimp [q, r]
        abel
      calc
        ⟪q, q⟫_ℝ = ⟪q, r - (z - T w)⟫_ℝ := congrArg (fun x => ⟪q, x⟫_ℝ) hDifference
        _ = 0 := by rw [inner_sub_right, hOrth q hq, hwOrth, sub_zero]
    have hTw : T w = T f := sub_eq_zero.mp (inner_self_eq_zero.mp hSelf)
    have hEq : gradient w =ᵐ[ballMeasure] gradient f :=
      ((hGrad w).coeFn_toLp.symm.trans
        (show (T w : Space → Space) =ᵐ[ballMeasure] (T f : Space → Space) from
          Filter.Eventually.of_forall (fun p => congrArg (fun y : BallL2 => y p) hTw))).trans
        (hGrad f).coeFn_toLp
    intro p hp
    exact continuous_eq_on_closedBall (continuous_gradient (hSmooth w w.property))
      (continuous_gradient (hSmooth f f.property)) hEq hp

end KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
