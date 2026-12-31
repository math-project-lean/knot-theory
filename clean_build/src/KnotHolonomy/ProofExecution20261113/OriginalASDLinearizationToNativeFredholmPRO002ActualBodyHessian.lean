import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Compact
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherSigmaFinite

noncomputable section
open Set Function Filter MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualBodyHessian
universe u v

/-- The original moving-base Hessians on the contract's actual sourceIndex and
value map. The compact physical read and sigma-finiteness are derived from the
same Raw geometry; neither is added as a free input. -/
def SameOriginalMovingBodyHessianExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hGeom : S.GeometryConditions) (isR : Bool → Prop), S.EndWeightConditions isR →
    0 < ν →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IX : X ≃L[ℝ] SX)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (value : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ x : X, (fun p : P => value x p) =ᵐ[S.measure] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 =>
          ((IX x : ASDLinearization.SourceSpace S.measure 1) 0 p) (sourceIndex.symm j)) :
            EuclideanSpace ℝ (Fin 12))) →
    let F := EuclideanSpace ℝ (Fin 12);
    let H := Lp F 2 S.measure;
    ∀ (D0 : Measure ℝ) (Kbody Kinput : Set P)
      (move : ℕ → ℝ → P → P) (b : ℕ → ℝ → P → F →L[ℝ] F),
      MeasurableSet Kbody → MeasurableSet Kinput →
      IsCompact (closure ((fun p : P => p.val) '' Kinput)) → IsFiniteMeasure D0 →
    ∀ (wmin wmax : ℝ) (moveBound matrixBound : ℕ → ℝ),
      0 < wmin → 0 < wmax →
      (∀ p ∈ Kbody, wmin ≤ S.weight p) → (∀ p ∈ Kinput, S.weight p ≤ wmax) →
      (∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j) →
      Summable (fun j => moveBound j * matrixBound j) →
      (∀ j, Measurable (fun y : ℝ × P => move j y.1 y.2)) →
      (∀ j, AEStronglyMeasurable (fun y : ℝ × P => b j y.1 y.2) (D0.prod S.measure)) →
      (∀ j t, Measure.map (move j t) (S.measure.restrict Kbody) ≤
        ENNReal.ofReal ((moveBound j)^2) • S.measure.restrict Kinput) →
      (∀ j t p, p ∈ Kbody → move j t p ∈ Kinput ∧ ‖b j t p‖ ≤ matrixBound j) →
    let body (j : ℕ) (u : H) (p : P) : F := by
      classical
      exact if p ∈ Kbody then ∫ t : ℝ, if move j t p ∈ Kinput then
        (S.weight (move j t p) / S.weight p) • b j t p (u (move j t p)) else 0 ∂D0 else 0;
    ∃ Omega : ℕ → X →L[ℝ] H,
      (∀ j x, (fun p => Omega j x p) =ᵐ[S.measure] body j (value x)) ∧
      (∀ j, IsCompactOperator (Omega j : X → H)) ∧
      Summable (fun j => ‖Omega j‖) ∧
      IsCompactOperator ((∑' j, Omega j : X →L[ℝ] H) : X → H)

/-- The fixed original statement, proved without additional inputs. -/
theorem same_original_moving_body_hessians_are_compact_and_norm_summable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    SameOriginalMovingBodyHessianExpected.{u, v} S := by
  unfold SameOriginalMovingBodyHessianExpected
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom isR hWeights hν X _ _ SX hSX IX sourceIndex value hValue F H
  intro D0 Kbody Kinput move b hBody hInput hCompactInput hD0
  intro wmin wmax moveBound matrixBound hmin hmax hWeightMin hWeightMax
  intro hBounds hSum hMove hB hDom hInside
  letI : IsFiniteMeasure D0 := hD0
  letI : SigmaFinite S.measure :=
    OriginalASDLinearizationToNativeFredholm.pro002_same_original_measure_is_sigmaFinite S hGeom
  have hWeightMeas : Measurable S.weight := hWeights.1.1.continuous.measurable
  have hWeightPos : ∀ p : P, 0 < S.weight p := fun p => (hWeights.1.2.1 p).1
  let A := closure ((fun p : P => p.val) '' Kinput)
  obtain ⟨JK, hJK, hRead⟩ :=
    OriginalASDLinearizationToNativeFredholmPRO002ActualRellich.actual_source_index_value_has_the_same_compact_physical_read
      S hν hGeom X SX hSX IX sourceIndex value hValue A hCompactInput
  have hReadInput (x : X) : (fun p => JK x p) =ᵐ[S.measure.restrict Kinput] fun p => value x p := by
    filter_upwards [(hRead x).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hInput] with p hReadP hp
    have hpA : p ∈ (fun q : P => q.val) ⁻¹' A := subset_closure ⟨p, hp, rfl⟩
    exact hReadP.trans (Set.indicator_of_mem hpA (fun q : P => value x q))
  exact OriginalASDLinearizationToNativeFredholmPRO002Compact.moving_body_family
    P S.measure F X Kbody Kinput hBody hInput S.weight hWeightMeas hWeightPos
    wmin wmax hmin hmax hWeightMin hWeightMax D0 move b moveBound matrixBound
    hBounds hSum hMove hB hDom hInside value JK hJK hReadInput

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualBodyHessian
