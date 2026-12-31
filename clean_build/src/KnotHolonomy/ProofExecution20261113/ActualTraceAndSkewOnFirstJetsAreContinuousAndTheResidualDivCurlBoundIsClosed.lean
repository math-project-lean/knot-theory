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

namespace KnotHolonomy.ProofExecution20261113.ActualTraceAndSkewOnFirstJetsAreContinuousAndTheResidualDivCurlBoundIsClosed

universe u

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Jet" => PiLp 2 (fun _ : Fin 4 => Space)
local notation "Skew" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "BallMeasure" => (Measure.restrict (volume : Measure Space) (Metric.ball 0 1))
local notation "JetL2" => Lp Jet 2 BallMeasure

private theorem pointwiseOperators :
    ∃ (trace : Jet →L[ℝ] ℝ) (skew : Jet →L[ℝ] Skew),
      (∀ v, trace v = ∑ i : Fin 3, v i.succ i) ∧
      (∀ v, skew v = WithLp.toLp 2
        (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1)) := by
  let coord (i j : Fin 3) : Jet →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).comp
      (PiLp.proj 2 (fun _ : Fin 4 => Space) i.succ)
  let trace : Jet →L[ℝ] ℝ := ∑ i : Fin 3, coord i i
  let antisymm : Jet →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
    ContinuousLinearMap.pi (fun ij : Fin 3 × Fin 3 => coord ij.1 ij.2 - coord ij.2 ij.1)
  let skew : Jet →L[ℝ] Skew :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      antisymm
  refine ⟨trace, skew, ?_, ?_⟩
  · intro v
    simp only [trace, sum_apply]
    rfl
  · intro v
    apply PiLp.ext
    intro ij
    rfl

private theorem lpNormSq {F : Type*} [NormedAddCommGroup F]
    (z : Lp F 2 BallMeasure) :
    ‖z‖ ^ 2 = ∫ p, ‖z p‖ ^ 2 ∂BallMeasure := by
  let integralSq : ℝ := ∫ p, ‖z p‖ ^ 2 ∂BallMeasure
  have hI : 0 ≤ integralSq := integral_nonneg (fun p => sq_nonneg ‖z p‖)
  have hExponent : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hRpow : 0 ≤ ∫ p, ‖z p‖ ^ (2 : ℝ) ∂BallMeasure :=
    integral_nonneg (fun p => Real.rpow_nonneg (norm_nonneg (z p)) _)
  have hNorm : ‖z‖ = Real.sqrt integralSq := by
    rw [Lp.norm_def, (Lp.memLp z).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hExponent, ENNReal.toReal_ofReal (Real.rpow_nonneg hRpow _), Real.sqrt_eq_rpow,
      one_div]
    exact congrArg (fun s : ℝ => s ^ (2 : ℝ)⁻¹)
      (integral_congr_ae (Eventually.of_forall fun p => Real.rpow_two ‖z p‖))
  rw [hNorm, Real.sq_sqrt hI]

private theorem pointwiseSkewNormSq (v : Jet) :
    ‖(WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Skew)‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, (v i.succ j - v j.succ i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem extendResidual (W : Submodule ℝ JetL2)
    (R : JetL2 →L[ℝ] JetL2) (D : JetL2 →L[ℝ] Lp ℝ 2 BallMeasure)
    (C : JetL2 →L[ℝ] Lp Skew 2 BallMeasure)
    (hW : ∀ z ∈ W, D (z - R z) = 0 ∧
      ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) :
    (∀ z ∈ closure (W : Set JetL2), D (z - R z) = 0 ∧
      ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) ∧
    (∀ x ∈ closure (W : Set JetL2), ∀ y ∈ closure (W : Set JetL2), R x = R y →
      D x = D y ∧ ‖x - y‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2) := by
  let U : JetL2 →L[ℝ] JetL2 := ContinuousLinearMap.id ℝ JetL2 - R
  have hU (z : JetL2) : U z = z - R z := rfl
  let K : Set JetL2 := {z | D (U z) = 0 ∧
    ‖U z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (U z)‖ ^ 2}
  have hK : IsClosed K :=
    (isClosed_eq (D.continuous.comp U.continuous) continuous_const).inter
      (isClosed_le (U.continuous.norm.pow 2)
        (continuous_const.mul ((C.continuous.comp U.continuous).norm.pow 2)))
  have hWK : (W : Set JetL2) ⊆ K := by
    intro z hz
    simpa only [K, Set.mem_ofPred_eq, hU] using hW z hz
  have hClosure (z : JetL2) (hz : z ∈ closure (W : Set JetL2)) :
      D (z - R z) = 0 ∧ ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2 := by
    have h : z ∈ K := closure_minimal hWK hK hz
    simpa only [K, Set.mem_ofPred_eq, hU] using h
  refine ⟨hClosure, ?_⟩
  intro x hx y hy hR
  have hxy : x - y ∈ closure (W : Set JetL2) :=
    W.topologicalClosure.sub_mem (show x ∈ W.topologicalClosure from hx)
      (show y ∈ W.topologicalClosure from hy)
  have hRxy : R (x - y) = 0 := by rw [map_sub, hR, sub_self]
  have h := hClosure (x - y) hxy
  simp only [hRxy, sub_zero, map_sub] at h
  exact ⟨sub_eq_zero.mp h.1, h.2⟩

theorem trace_and_skew_act_continuously_on_the_entire_jet_and_the_exact_residual_estimate_is_closed :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let tr := fun (v : V) => ∑ i : Fin 3, v i.succ i
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    ∀ (W : Submodule ℝ H) (R : H →L[ℝ] H),
    ∃ (D : H →L[ℝ] Lp ℝ 2 μ) (C : H →L[ℝ] Lp Y 2 μ),
      (∀ z, (⇑(D z) =ᵐ[μ] fun p => tr (z p)) ∧ (⇑(C z) =ᵐ[μ] fun p => sk (z p)) ∧
        ‖D z‖ ^ 2 = (∫ p, (tr (z p)) ^ 2 ∂μ) ∧
        ‖C z‖ ^ 2 = (∫ p, ∑ i : Fin 3, ∑ j : Fin 3, (z p i.succ j - z p j.succ i)^2 ∂μ)) ∧
      ((∀ z ∈ W, D (z - R z) = 0 ∧
        ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      (∀ z ∈ closure (W : Set H), D (z - R z) = 0 ∧
        ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) ∧
      (∀ x ∈ closure (W : Set H), ∀ y ∈ closure (W : Set H), R x = R y →
        D x = D y ∧ ‖x - y‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2)) := by
  dsimp only
  intro W R
  obtain ⟨trace, skew, hTrace, hSkew⟩ := pointwiseOperators
  let D := trace.compLpL 2 BallMeasure
  let C := skew.compLpL 2 BallMeasure
  have hDAe (z : JetL2) :
      ⇑(D z) =ᵐ[BallMeasure] fun p => ∑ i : Fin 3, z p i.succ i := by
    filter_upwards [trace.coeFn_compLpL z] with p hp
    exact hp.trans (hTrace (z p))
  have hCAe (z : JetL2) :
      ⇑(C z) =ᵐ[BallMeasure] fun p => (WithLp.toLp 2
        (fun ij : Fin 3 × Fin 3 => z p ij.1.succ ij.2 - z p ij.2.succ ij.1) : Skew) := by
    filter_upwards [skew.coeFn_compLpL z] with p hp
    exact hp.trans (hSkew (z p))
  refine ⟨D, C, ?_, extendResidual W R D C⟩
  intro z
  refine ⟨hDAe z, hCAe z, ?_, ?_⟩
  · rw [lpNormSq]
    apply integral_congr_ae
    filter_upwards [hDAe z] with p hp
    change (D z) p = _ at hp
    rw [hp, Real.norm_eq_abs, sq_abs]
  · rw [lpNormSq]
    apply integral_congr_ae
    filter_upwards [hCAe z] with p hp
    change (C z) p = _ at hp
    rw [hp]
    exact pointwiseSkewNormSq (z p)

end KnotHolonomy.ProofExecution20261113.ActualTraceAndSkewOnFirstJetsAreContinuousAndTheResidualDivCurlBoundIsClosed
