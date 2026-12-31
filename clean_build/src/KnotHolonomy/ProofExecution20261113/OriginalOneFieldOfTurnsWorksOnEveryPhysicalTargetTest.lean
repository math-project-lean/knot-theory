import KnotHolonomy.ProofExecution20261113.OriginalTheSamePointwiseTurnCarriesBothScalarAndHodgeRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open SU2HilbertTrace
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalTheSamePointwiseTurnCarriesBothScalarAndHodgeRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFieldOfTurnsWorksOnEveryPhysicalTargetTest

universe u

theorem one_field_of_turns_works_on_every_physical_target_test :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      letI : MeasurableSpace P := borel P
      ∀ (colors : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
        (axes : P → HilbertSU2),
        (∀ᵐ q ∂S.measure, toMatrix (axes q) * toMatrix (axes q) = -1) →
        ∃ turns : P → NativePointRows →ₗ[ℝ] NativePointRows,
        ∀ᵐ q ∂S.measure,
        let color := colors q
        let j := axes q
        let U := turns q
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual j) b
        let Q := fun b => -K (K b)
        let σ := fun b => b - Q b + K b
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
        let scalar := fun b : ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (WithLp.toLp 2 (fun idx => I (color b) idx.2), 0) : NativePointRows)
        let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
            ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
        let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W);
          (∀ b b', color b' = σ (color b) → U (scalar b) = scalar b') ∧
          (∀ F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
            r (sd F') = U (r (sd F))) ∧
          (∀ (b b' : ASDAdjoint.Fiber S.bundle q)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
            color b' = σ (color b) →
            (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
            scalar b' + r (sd F') = U (scalar b + r (sd F))) ∧
          (∀ a : ASDAdjoint.CovariantTensor S.bundle 0,
            scalar (a q 0) = (WithLp.toLp 2
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
                (p := 0) ad g q ASDDomains.coefficientBasis (a q), 0) : NativePointRows)) ∧
          (let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix j);
          let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix j)
          let C := fun (a b : HilbertSU2) => adjoint (toActual a) b
          ∀ (p z p' z' : TangentSpace (𝓡 4) q → HilbertSU2) (φ : ℝ)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
            (∀ x, toMatrix (p' x) = w * toMatrix (p x) * w') →
            (∀ x, toMatrix (z' x) = w * toMatrix (z x) * w') →
            (∀ x y, color (F ![x,y]) = φ • (C (p x) (z y) - C (p y) (z x))) →
            (∀ x y, color (F' ![x,y]) = φ • (C (p' x) (z' y) - C (p' y) (z' x))) →
            r (sd F') = U (r (sd F))) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro _g _ad
  let _ : MeasurableSpace P := borel P
  intro colors axes hj
  let H := fun q : P =>
    the_same_pointwise_turn_carries_both_scalar_and_hodge_rows S q (colors q) (axes q)
  refine ⟨fun q => Classical.choose (H q), ?_⟩
  filter_upwards [hj] with q hq
  obtain ⟨hs, hr, hsum, hzero, hp⟩ := Classical.choose_spec (H q)
  exact ⟨hs, hr, hsum, hzero, hp hq⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      letI : MeasurableSpace P := borel P
      ∀ (colors : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
        (axes : P → HilbertSU2),
        (∀ᵐ q ∂S.measure, toMatrix (axes q) * toMatrix (axes q) = -1) →
        ∃ turns : P → NativePointRows →ₗ[ℝ] NativePointRows,
        ∀ᵐ q ∂S.measure,
        let color := colors q
        let j := axes q
        let U := turns q
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual j) b
        let Q := fun b => -K (K b)
        let σ := fun b => b - Q b + K b
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
        let scalar := fun b : ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (WithLp.toLp 2 (fun idx => I (color b) idx.2), 0) : NativePointRows)
        let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
            ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
        let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W);
          (∀ b b', color b' = σ (color b) → U (scalar b) = scalar b') ∧
          (∀ F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
            r (sd F') = U (r (sd F))) ∧
          (∀ (b b' : ASDAdjoint.Fiber S.bundle q)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
            color b' = σ (color b) →
            (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
            scalar b' + r (sd F') = U (scalar b + r (sd F))) ∧
          (∀ a : ASDAdjoint.CovariantTensor S.bundle 0,
            scalar (a q 0) = (WithLp.toLp 2
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
                (p := 0) ad g q ASDDomains.coefficientBasis (a q), 0) : NativePointRows)) ∧
          (let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix j);
          let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix j)
          let C := fun (a b : HilbertSU2) => adjoint (toActual a) b
          ∀ (p z p' z' : TangentSpace (𝓡 4) q → HilbertSU2) (φ : ℝ)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
            (∀ x, toMatrix (p' x) = w * toMatrix (p x) * w') →
            (∀ x, toMatrix (z' x) = w * toMatrix (z x) * w') →
            (∀ x y, color (F ![x,y]) = φ • (C (p x) (z y) - C (p y) (z x))) →
            (∀ x y, color (F' ![x,y]) = φ • (C (p' x) (z' y) - C (p' y) (z' x))) →
            r (sd F') = U (r (sd F))) := one_field_of_turns_works_on_every_physical_target_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFieldOfTurnsWorksOnEveryPhysicalTargetTest
