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

namespace KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev ballMeasure : Measure Space :=
  (volume : Measure Space).restrict (Metric.ball (0 : Space) 1)
private abbrev JetL2 := Lp Jet 2 ballMeasure
private abbrev Values := C(↥(Metric.closedBall (0 : Space) 1), ℝ)

private abbrev test (f : Space → ℝ) (z : JetL2) : ℝ :=
  ∫ p, fderiv ℝ f p (z p 0) ∂ballMeasure

/-- The direction in the value slot pairs with the Euclidean inner product. -/
private theorem coordinate_pairing (v w : Space) :
    (∑ i : Fin 3, v i * w i) = ⟪w, v⟫_ℝ := by
  symm
  change (innerSL ℝ w) v = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i _
  change v i • ⟪w, axis i⟫_ℝ = _
  simp [axis, EuclideanSpace.inner_single_right]

private theorem directional_slots (O : Space ≃ₗᵢ[ℝ] Space) (U : JetL2 →L[ℝ] JetL2)
    (hSlots : ∀ z : JetL2, ∀ᵐ p ∂ballMeasure,
      U z p 0 = O.symm (z (O p) 0) ∧
      ∀ j : Fin 3, U z p j.succ =
        O.symm (∑ i : Fin 3, O (axis j) i • z (O p) i.succ)) :
    ∀ z : JetL2, ∀ᵐ p ∂ballMeasure, ∀ v : Space,
      (∑ i : Fin 3, v i * U z p 0 i) = (∑ i : Fin 3, O v i * z (O p) 0 i) ∧
      (∑ i : Fin 3, v i • U z p i.succ) =
        O.symm (∑ i : Fin 3, O v i • z (O p) i.succ) := by
  intro z
  filter_upwards [hSlots z] with p hp
  rcases hp with ⟨hValue, hJet⟩
  intro v
  constructor
  · rw [hValue, coordinate_pairing, coordinate_pairing]
    calc
      ⟪O.symm (z (O p) 0), v⟫_ℝ = ⟪v, O.symm (z (O p) 0)⟫_ℝ := real_inner_comm _ _
      _ = ⟪O v, z (O p) 0⟫_ℝ := (O.inner_map_eq_flip v (z (O p) 0)).symm
      _ = ⟪z (O p) 0, O v⟫_ℝ := real_inner_comm _ _
  · have hRepr : O v = ∑ j : Fin 3, v j • O (axis j) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, axis]
    have hCoord (i : Fin 3) : O v i = ∑ j : Fin 3, v j * O (axis j) i := by
      let D : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
      calc
        O v i = D (O v) := rfl
        _ = D (∑ j : Fin 3, v j • O (axis j)) := congrArg D hRepr
        _ = ∑ j : Fin 3, v j * O (axis j) i := by
          simp only [map_sum, map_smul, smul_eq_mul]
          rfl
    calc
      (∑ j : Fin 3, v j • U z p j.succ) =
          O.symm (∑ j : Fin 3, ∑ i : Fin 3,
            (v j * O (axis j) i) • z (O p) i.succ) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hJet j, ← map_smul, Finset.smul_sum]
        simp only [smul_smul]
      _ = O.symm (∑ i : Fin 3, ∑ j : Fin 3,
          (v j * O (axis j) i) • z (O p) i.succ) := by
        congr 1
        exact Finset.sum_comm
      _ = O.symm (∑ i : Fin 3, O v i • z (O p) i.succ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hCoord i, Finset.sum_smul]

/-- Transport the derivative pairing through the same orthogonal map on the ball. -/
private theorem test_pullback (O : Space ≃ₗᵢ[ℝ] Space) (U : JetL2 →L[ℝ] JetL2)
    (hMeasure : MeasurePreserving O ballMeasure ballMeasure)
    (hValue : ∀ z : JetL2, ∀ᵐ p ∂ballMeasure, U z p 0 = O.symm (z (O p) 0))
    (z : JetL2) (f : Space → ℝ) (hf : ContDiff ℝ 1 f) :
    test f (U z) = test (f ∘ O.symm) z := by
  let A : Space →L[ℝ] Space := O.symm.toLinearIsometry.toContinuousLinearMap
  have hChain (p : Space) (w : Space) :
      fderiv ℝ (f ∘ O.symm) (O p) w = fderiv ℝ f p (O.symm w) := by
    have hComp :=
      ((hf.differentiable one_ne_zero (O.symm (O p))).hasFDerivAt.comp (O p)
        A.hasFDerivAt).fderiv
    change fderiv ℝ (f ∘ O.symm) (O p) =
      (fderiv ℝ f (O.symm (O p))).comp A at hComp
    rw [hComp, O.symm_apply_apply]
    rfl
  calc
    test f (U z) = ∫ p, fderiv ℝ f p (O.symm (z (O p) 0)) ∂ballMeasure := by
      apply integral_congr_ae
      filter_upwards [hValue z] with p hp
      rw [hp]
    _ = ∫ p, fderiv ℝ (f ∘ O.symm) (O p) (z (O p) 0) ∂ballMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => (hChain p (z (O p) 0)).symm
    _ = test (f ∘ O.symm) z :=
      hMeasure.integral_comp O.toMeasurableEquiv.measurableEmbedding
        (fun p => fderiv ℝ (f ∘ O.symm) p (z p 0))

/-- The difference in the weak formulation is the value slot of the L² difference. -/
private theorem test_sub (f : Space → ℝ) (z w : JetL2) :
    test f (z - w) = ∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂ballMeasure := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub z w] with p hp
  change fderiv ℝ f p ((z - w) p 0) = _
  have hp' : (z - w) p = z p - w p := hp
  rw [hp', PiLp.sub_apply]

private theorem projection_equivariant (Z : Submodule ℝ JetL2)
    (O : Space ≃ₗᵢ[ℝ] Space) (U R : JetL2 →L[ℝ] JetL2)
    (hTest : ∀ z f, ContDiff ℝ 1 f → test f (U z) = test (f ∘ O.symm) z)
    (hStable : ∀ z ∈ Z, U z ∈ Z) (hIdem : ∀ z, R (R z) = R z)
    (hFixed : ∀ z, R z = z → R (U z) = U z)
    (hWeak : ∀ z ∈ Z, ∀ w, R w = w →
      (R z = w ↔ ∀ f : Space → ℝ, ContDiff ℝ ∞ f →
        (∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂ballMeasure) = 0)) :
    ∀ z ∈ Z, R (U z) = U (R z) := by
  intro z hz
  have hFixedPull := hFixed (R z) (hIdem z)
  refine (hWeak (U z) (hStable z hz) (U (R z)) hFixedPull).mpr ?_
  intro f hf
  have hSmoothInverse : ContDiff ℝ ∞ (O.symm : Space → Space) :=
    O.symm.toLinearIsometry.toContinuousLinearMap.contDiff
  have hSource := (hWeak z hz (R z) (hIdem z)).mp rfl
    (f ∘ O.symm) (hf.comp hSmoothInverse)
  calc
    (∫ p, fderiv ℝ f p (U z p 0 - U (R z) p 0) ∂ballMeasure) =
        test f (U z - U (R z)) := (test_sub f (U z) (U (R z))).symm
    _ = test f (U (z - R z)) := by rw [map_sub]
    _ = test (f ∘ O.symm) (z - R z) := hTest _ _ (hf.of_le (by simp))
    _ = 0 := (test_sub (f ∘ O.symm) z (R z)).trans hSource

theorem whole_ball_testing_and_actual_directional_readings_determine_the_equivariant_neumann_splitting :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    ∀ (Z₀ : Submodule ℝ H) (R : H →L[ℝ] H) (L : H →L[ℝ] X)
      (O : E ≃ₗᵢ[ℝ] E) (U : H →L[ℝ] H) (B₀ : X →L[ℝ] X),
      MeasurePreserving O μ μ →
      (∀ z, ∀ᵐ p ∂μ, U z p 0 = O.symm (z (O p) 0) ∧
        ∀ j : Fin 3, U z p j.succ = O.symm (∑ i : Fin 3, O (e j) i • z (O p) i.succ)) →
      (∀ z ∈ Z₀, U z ∈ Z₀) → (∀ z, R (R z) = R z) →
      (∀ z, R z = z → R (U z) = U z ∧ L (U z) = B₀ (L z)) →
      (∀ z ∈ Z₀, ∀ w, R w = w → (R z = w ↔ ∀ f : E → ℝ, ContDiff ℝ ∞ f →
        (∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂μ) = 0)) →
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let der := fun (z : H) (p v : E) => ∑ i : Fin 3, v i • z p i.succ
      (∀ z, ∀ᵐ p ∂μ, ∀ v : E,
        dir (U z) p v = dir z (O p) (O v) ∧
        der (U z) p v = O.symm (der z (O p) (O v))) ∧
      (∀ z, ∀ f : E → ℝ, ContDiff ℝ 1 f →
        (∫ p, fderiv ℝ f p (U z p 0) ∂μ) =
          ∫ p, fderiv ℝ (f ∘ O.symm) p (z p 0) ∂μ) ∧
      (∀ z ∈ Z₀, R (U z) = U (R z) ∧
        U (z - R z) = U z - R (U z) ∧ L (R (U z)) = B₀ (L (R z))) ∧
      (∀ z ∈ Z₀, R z = 0 → R (U z) = 0) := by
  dsimp only
  intro Z R L O U B₀ hMeasure hSlots hStable hIdem hFixed hWeak
  have hValue (z : JetL2) : ∀ᵐ p ∂ballMeasure, U z p 0 = O.symm (z (O p) 0) :=
    (hSlots z).mono fun _ hp => hp.1
  have hTest := test_pullback O U hMeasure hValue
  have hComm := projection_equivariant Z O U R hTest hStable hIdem
    (fun w hw => (hFixed w hw).1) hWeak
  refine ⟨directional_slots O U hSlots, hTest, ?_, ?_⟩
  · intro z hz
    have h := hComm z hz
    refine ⟨h, ?_, ?_⟩
    · rw [h, map_sub]
    · rw [h]
      exact (hFixed (R z) (hIdem z)).2
  · intro z hz hz0
    rw [hComm z hz, hz0, map_zero]
end KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots
