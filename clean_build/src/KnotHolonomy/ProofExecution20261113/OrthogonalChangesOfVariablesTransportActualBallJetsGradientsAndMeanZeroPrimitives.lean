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

namespace KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev ball : Set Space := Metric.ball 0 1
private abbrev closedBall : Set Space := Metric.closedBall 0 1
private abbrev ballMeasure : Measure Space := volume.restrict ball
private abbrev JetLp := Lp Jet 2 ballMeasure

private def axis (i : Fin 3) : Space :=
  EuclideanSpace.single i 1

private def firstJet (b : Space → Space) (p : Space) : Jet :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private def gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private def meanZero (f : Space → ℝ) (p : Space) : ℝ :=
  f p - (ballMeasure.real Set.univ)⁻¹ * ∫ y, f y ∂ballMeasure

private theorem preserves_ball_measure (O : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving O ballMeasure ballMeasure := by
  have hVolume : MeasurePreserving O volume volume := O.measurePreserving
  have hBall : (O : Space → Space) ⁻¹' ball = ball := by
    ext p
    simp [ball, Metric.mem_ball, dist_zero_right]
  refine ⟨hVolume.measurable, ?_⟩
  ext s hs
  change Measure.map O (volume.restrict ball) s = volume.restrict ball s
  rw [Measure.map_apply hVolume.measurable hs, Measure.restrict_apply (hVolume.measurable hs),
    Measure.restrict_apply hs]
  calc
    volume ((O : Space → Space) ⁻¹' s ∩ ball) =
        volume ((O : Space → Space) ⁻¹' (s ∩ ball)) := by
      rw [Set.preimage_inter, hBall]
    _ = Measure.map O volume (s ∩ ball) :=
      (Measure.map_apply hVolume.measurable (hs.inter measurableSet_ball)).symm
    _ = volume (s ∩ ball) := by rw [hVolume.map_eq]

private def pullJetLinear (O : Space ≃ₗᵢ[ℝ] Space) : Jet →ₗ[ℝ] Jet where
  toFun v := WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (O.symm (v 0)) (fun j => O.symm (∑ i : Fin 3, O (axis j) i • v i.succ)))
  map_add' v w := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · change O.symm (v 0 + w 0) = O.symm (v 0) + O.symm (w 0)
      exact map_add O.symm _ _
    · change O.symm (∑ i : Fin 3, O (axis j) i • (v i.succ + w i.succ)) =
        O.symm (∑ i : Fin 3, O (axis j) i • v i.succ) +
        O.symm (∑ i : Fin 3, O (axis j) i • w i.succ)
      simp only [smul_add, Finset.sum_add_distrib, map_add]
  map_smul' c v := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · change O.symm (c • v 0) = c • O.symm (v 0)
      exact map_smul O.symm _ _
    · change O.symm (∑ i : Fin 3, O (axis j) i • (c • v i.succ)) =
        c • O.symm (∑ i : Fin 3, O (axis j) i • v i.succ)
      rw [← map_smul O.symm, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => smul_comm (O (axis j) i) c (v i.succ))

private def pullJet (O : Space ≃ₗᵢ[ℝ] Space) : Jet →L[ℝ] Jet :=
  (pullJetLinear O).toContinuousLinearMap

private def pullBall (O : Space ≃ₗᵢ[ℝ] Space) : C(↥closedBall, ↥closedBall) :=
  ⟨fun p => ⟨O p.val, by
      have hp : dist p.val (0 : Space) ≤ 1 := Metric.mem_closedBall.mp p.property
      change O p.val ∈ Metric.closedBall (0 : Space) 1
      rw [Metric.mem_closedBall, dist_zero_right, O.norm_map]
      simpa only [dist_zero_right] using hp⟩,
    (O.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem apply_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Space →L[ℝ] F) (v : Space) :
    D v = ∑ i : Fin 3, v i • D (axis i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, axis]

private theorem pull_first_jet (O : Space ≃ₗᵢ[ℝ] Space) {b : Space → Space}
    (hb : ContDiff ℝ 1 b) (p : Space) :
    pullJet O (firstJet b (O p)) = firstJet (fun x => O.symm (b (O x))) p := by
  let A : Space →L[ℝ] Space := O.toLinearIsometry.toContinuousLinearMap
  let Ainv : Space →L[ℝ] Space := O.symm.toLinearIsometry.toContinuousLinearMap
  have hD := ((hb.differentiable one_ne_zero (O p)).hasFDerivAt.comp p A.hasFDerivAt)
  have hPull := (Ainv.hasFDerivAt.comp p hD).fderiv
  change fderiv ℝ (fun x => O.symm (b (O x))) p =
    Ainv.comp ((fderiv ℝ b (O p)).comp A) at hPull
  apply PiLp.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · change O.symm (∑ i : Fin 3, O (axis j) i • fderiv ℝ b (O p) (axis i)) =
      fderiv ℝ (fun x => O.symm (b (O x))) p (axis j)
    rw [hPull]
    change O.symm (∑ i : Fin 3, O (axis j) i • fderiv ℝ b (O p) (axis i)) =
      O.symm (fderiv ℝ b (O p) (O (axis j)))
    rw [apply_coordinates (fderiv ℝ b (O p)) (O (axis j))]

private theorem pull_gradient (O : Space ≃ₗᵢ[ℝ] Space) {f : Space → ℝ}
    (hf : ContDiff ℝ 2 f) (p : Space) :
    gradient (f ∘ O) p = O.symm (gradient f (O p)) := by
  let A : Space →L[ℝ] Space := O.toLinearIsometry.toContinuousLinearMap
  have hDerivative :=
    ((hf.differentiable (by norm_num) (O p)).hasFDerivAt.comp p A.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ O) p = (fderiv ℝ f (O p)).comp A at hDerivative
  have hInner (v : Space) :
      ⟪gradient f (O p), v⟫_ℝ = fderiv ℝ f (O p) v := by
    change (innerSL ℝ (gradient f (O p))) v = fderiv ℝ f (O p) v
    rw [apply_coordinates (innerSL ℝ (gradient f (O p))) v,
      apply_coordinates (fderiv ℝ f (O p)) v]
    apply Finset.sum_congr rfl
    intro i _
    change v i • ⟪gradient f (O p), axis i⟫_ℝ = _
    simp [axis, gradient, EuclideanSpace.inner_single_right]
  apply PiLp.ext
  intro j
  change fderiv ℝ (f ∘ O) p (axis j) = O.symm (gradient f (O p)) j
  calc
    fderiv ℝ (f ∘ O) p (axis j) = fderiv ℝ f (O p) (O (axis j)) := by
      rw [hDerivative]
      rfl
    _ = ⟪gradient f (O p), O (axis j)⟫_ℝ := (hInner _).symm
    _ = ⟪O.symm (gradient f (O p)), axis j⟫_ℝ := by
      rw [real_inner_comm, O.inner_map_eq_flip, real_inner_comm]
    _ = _ := by simp [axis, EuclideanSpace.inner_single_right]

theorem orthogonal_pullback_on_the_free_ball_has_the_full_covariant_first_jet_and_scalar_readback :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let X := C(↥K, ℝ)
    ∀ O : E ≃ₗᵢ[ℝ] E,
      ∃ (U : H →L[ℝ] H) (B₀ : X →L[ℝ] X), MeasurePreserving O μ μ ∧
        (∀ (f : X) (p q : ↥K), q.val = O p.val → B₀ f p = f q) ∧
        (∀ z, ∀ᵐ p ∂μ, U z p 0 = O.symm (z (O p) 0) ∧
          ∀ j : Fin 3, U z p j.succ =
            O.symm (∑ i : Fin 3, O (e j) i • z (O p) i.succ)) ∧
        (∀ b : E → E, ContDiff ℝ 1 b → ∀ z : H, (⇑z =ᵐ[μ] jet b) →
          ContDiff ℝ 1 (fun p => O.symm (b (O p))) ∧
          (⇑(U z) =ᵐ[μ] jet (fun p => O.symm (b (O p))))) ∧
        (∀ f : E → ℝ, ContDiff ℝ 2 f →
          ContDiff ℝ 2 (f ∘ O) ∧
          (∀ p, grad (f ∘ O) p = O.symm (grad f (O p))) ∧
          (∀ p, P (f ∘ O) p = P f (O p)) ∧
          ∀ z : H, (⇑z =ᵐ[μ] jet (grad f)) →
            (⇑(U z) =ᵐ[μ] jet (grad (f ∘ O)))) := by
  dsimp only
  intro O
  let hμ := preserves_ball_measure O
  let pre : JetLp →L[ℝ] JetLp :=
    (Lp.compMeasurePreservingₗᵢ ℝ O hμ).toContinuousLinearMap
  let U : JetLp →L[ℝ] JetLp := ((pullJet O).compLpL 2 ballMeasure).comp pre
  let B₀ : C(↥closedBall, ℝ) →L[ℝ] C(↥closedBall, ℝ) :=
    ContinuousMap.compCLM ℝ ℝ (pullBall O)
  have hU (z : JetLp) :
      (⇑(U z) : Space → Jet) =ᵐ[ballMeasure] fun p => pullJet O (z (O p)) := by
    have hpre : (⇑(pre z) : Space → Jet) =ᵐ[ballMeasure] fun p => z (O p) :=
      Lp.coeFn_compMeasurePreserving z hμ
    have hpost : (⇑(U z) : Space → Jet) =ᵐ[ballMeasure] fun p => pullJet O (pre z p) :=
      (pullJet O).coeFn_compLpL (pre z)
    filter_upwards [hpre, hpost] with p hp hq
    rw [hq, hp]
  have hO (n : ℕ∞) : ContDiff ℝ n (O : Space → Space) :=
    O.toLinearIsometry.toContinuousLinearMap.contDiff
  have hOinv (n : ℕ∞) : ContDiff ℝ n (O.symm : Space → Space) :=
    O.symm.toLinearIsometry.toContinuousLinearMap.contDiff
  have hVector (b : Space → Space) (hb : ContDiff ℝ 1 b) (z : JetLp)
      (hz : (⇑z : Space → Jet) =ᵐ[ballMeasure] firstJet b) :
      ContDiff ℝ 1 (fun p => O.symm (b (O p))) ∧
        ((⇑(U z) : Space → Jet) =ᵐ[ballMeasure] firstJet (fun p => O.symm (b (O p)))) := by
    refine ⟨(hOinv 1).comp (hb.comp (hO 1)), ?_⟩
    have hzO : ∀ᵐ p ∂ballMeasure, z (O p) = firstJet b (O p) :=
      hμ.quasiMeasurePreserving.ae hz
    filter_upwards [hU z, hzO] with p hUp hzp
    rw [hUp, hzp, pull_first_jet O hb p]
  refine ⟨U, B₀, hμ, ?_, ?_, hVector, ?_⟩
  · intro f p q hq
    change f (pullBall O p) = f q
    exact congrArg f (Subtype.ext hq.symm)
  · intro z
    filter_upwards [hU z] with p hp
    rw [hp]
    exact ⟨rfl, fun _ => rfl⟩
  · intro f hf
    have hGrad : ∀ p, gradient (f ∘ O) p = O.symm (gradient f (O p)) :=
      pull_gradient O hf
    have hSmooth : ContDiff ℝ 1 (gradient f) := by
      apply (contDiff_piLp 2).2
      intro j
      exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hIntegral : (∫ p, f (O p) ∂ballMeasure) = ∫ p, f p ∂ballMeasure :=
      hμ.integral_comp O.toMeasurableEquiv.measurableEmbedding f
    refine ⟨hf.comp (hO 2), hGrad, ?_, ?_⟩
    · intro p
      change meanZero (f ∘ O) p = meanZero f (O p)
      unfold meanZero
      change f (O p) - _ * (∫ y, f (O y) ∂ballMeasure) = _
      rw [hIntegral]
    · intro z hz
      have h := (hVector (gradient f) hSmooth z hz).2
      rw [show (fun p => O.symm (gradient f (O p))) = gradient (f ∘ O) from
        funext (fun p => (hGrad p).symm)] at h
      exact h

end KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives
