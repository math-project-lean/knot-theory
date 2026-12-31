import KnotHolonomy.ProofExecution20261113.OriginalTheThirdOddChargeIsTheExactMetricFrameFluxWithOnlyOneWeightedRow
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open KnotHolonomy.ProofExecution20261113.OriginalTheThirdOddChargeIsTheExactMetricFrameFluxWithOnlyOneWeightedRow
open private physicalCutoff from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheExistingPhysicalCutoffErasesTheEntireThirdChargeFlux

universe u

theorem the_existing_physical_cutoff_erases_the_entire_third_charge_flux :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ∀ (Z U : Two) (j : ASDAdjoint.CovariantTensor E 0)
      (τ : ∀ p : P, Tan p →L[ℝ] ℝ),
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, U q ![X q,Y q] = dw τ X Y q • j q 0) →
    let φ := S.weight
    let e := CovariantSobolev.metricFrame g
    ∀ B : ℝ, 0 ≤ B → (∀ q : P, 0 < φ q) →
    (∀ (q : P) (i : Fin 4), |τ q (e q i)| ≤ B * φ q) →
    let f := fun q : P => ⟪read U q, read Z q⟫_ℝ
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    Integrable (fun q => φ q ^ 2) μ →
    (∀ K₀ : Set (Completion.Ambient disk), IsCompact K₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C) →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    Integrable f μ →
    (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        ∃ Dχ : Two,
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ q (Y q) * τ q (X q))) • j q 0) ∧
          Integrable (fun q => ⟪read Z q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read Z q, read Dχ q⟫_ℝ ∂μ) = 0) →
    (∫ q, f q ∂μ) = 0 := by
  intro K disk ν omega S hGeom W P μ E g Tan Two read dw TanMap fixedTan hfixed Z U j τ
    hj hU φ e B hB hφ hτ f hsmooth hφsq hcompact hZ hf htest
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ := originalFiberSmooth E
  let _ : MeasurableSpace P := borel P
  obtain ⟨y, hy, hrow⟩ :=
    the_third_odd_charge_is_the_exact_metric_frame_flux_with_only_one_weighted_row
      S Z U j τ hj hU B hB hφ hτ
  let H := fun q : P => 32 * B * ‖read Z q‖
  have hH : Integrable (fun q => H q ^ 2) μ := by
    have he : (fun q => H q ^ 2) =
        fun q => (32 * B) ^ 2 * ‖read Z q‖ ^ 2 := by
      funext q
      exact mul_pow (32 * B) ‖read Z q‖ 2
    rw [he]
    exact hZ.const_mul _
  have hpos (q : P) : 0 ≤ H q :=
    mul_nonneg (mul_nonneg (by norm_num) hB) (norm_nonneg _)
  apply physicalCutoff S hGeom hfixed hsmooth f H hf hH hφsq hpos hφ hcompact y hy
  intro χ hχ hc flux
  obtain ⟨Dχ, hD, hi, hz⟩ := htest χ hχ hc
  have he : (fun q => ⟪read Z q, read Dχ q⟫_ℝ) =
      fun q => χ q * f q + flux q := funext (hrow χ Dχ hD)
  rw [← he]
  exact ⟨hi, hz⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ∀ (Z U : Two) (j : ASDAdjoint.CovariantTensor E 0)
      (τ : ∀ p : P, Tan p →L[ℝ] ℝ),
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, U q ![X q,Y q] = dw τ X Y q • j q 0) →
    let φ := S.weight
    let e := CovariantSobolev.metricFrame g
    ∀ B : ℝ, 0 ≤ B → (∀ q : P, 0 < φ q) →
    (∀ (q : P) (i : Fin 4), |τ q (e q i)| ≤ B * φ q) →
    let f := fun q : P => ⟪read U q, read Z q⟫_ℝ
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    Integrable (fun q => φ q ^ 2) μ →
    (∀ K₀ : Set (Completion.Ambient disk), IsCompact K₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C) →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    Integrable f μ →
    (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        ∃ Dχ : Two,
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ q (Y q) * τ q (X q))) • j q 0) ∧
          Integrable (fun q => ⟪read Z q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read Z q, read Dχ q⟫_ℝ ∂μ) = 0) →
    (∫ q, f q ∂μ) = 0 := the_existing_physical_cutoff_erases_the_entire_third_charge_flux.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheExistingPhysicalCutoffErasesTheEntireThirdChargeFlux
