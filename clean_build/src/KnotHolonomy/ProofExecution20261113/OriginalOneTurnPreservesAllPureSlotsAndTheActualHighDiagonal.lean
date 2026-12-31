import KnotHolonomy.ProofExecution20261113.OriginalOneFieldOfTurnsWorksOnEveryPhysicalTargetTest
import KnotHolonomy.ProofExecution20261113.OriginalTheActualColorTurnExtendsToTheSameNativeHodgeRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSingleQuaternionAxisTurnsEveryUnprojectedPhysicalProduct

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
open OriginalTheActualColorTurnExtendsToTheSameNativeHodgeRows
open OriginalTheSingleQuaternionAxisTurnsEveryUnprojectedPhysicalProduct
open OriginalOneFieldOfTurnsWorksOnEveryPhysicalTargetTest

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTurnPreservesAllPureSlotsAndTheActualHighDiagonal

universe u

private def row : NativePointRows →ₗ[ℝ] NativePointRows where
  toFun v := WithLp.toLp 2 (0, v.ofLp.2)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (zero_add (0 : NativeCoordinate 0)).symm
    · rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (0 : NativeCoordinate 0) = c • (0 : NativeCoordinate 0)
      rw [smul_zero]
    · rfl

private def splice (A B : NativePointRows →ₗ[ℝ] NativePointRows) :
    NativePointRows →ₗ[ℝ] NativePointRows :=
  A.comp ((LinearMap.id : NativePointRows →ₗ[ℝ] NativePointRows) - row) + B.comp row

private theorem splice_scalar (A B : NativePointRows →ₗ[ℝ] NativePointRows)
    (v : NativePointRows) (hv : row v = 0) : splice A B v = A v := by
  change A (v - row v) + B (row v) = A v
  rw [hv, sub_zero, map_zero, add_zero]

private theorem splice_row (A B : NativePointRows →ₗ[ℝ] NativePointRows)
    (v : NativePointRows) (hv : row v = v) : splice A B v = B v := by
  change A (v - row v) + B (row v) = B v
  rw [hv, sub_self, map_zero, zero_add]

theorem one_turn_preserves_all_pure_slots_and_the_actual_high_diagonal :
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
          (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
        let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
          (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows);
          (∀ D, U (pack D) = pack (fun s => σ (D s))) ∧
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
  obtain ⟨u₀, h₀⟩ :=
    one_field_of_turns_works_on_every_physical_target_test S colors axes hj
  let H := fun q : P =>
    the_actual_color_turn_extends_to_the_same_native_hodge_rows S q (colors q) (axes q)
  let u₂ := fun q => Classical.choose (H q)
  refine ⟨fun q => splice (u₀ q) (u₂ q), ?_⟩
  filter_upwards [hj, h₀] with q hq hbase
  intro color j U _K _Q σ _I scalar r sd pack
  obtain ⟨hs, _, _, hread, _⟩ := hbase
  obtain ⟨hpure, h₂⟩ := Classical.choose_spec (H q)
  have hscalar : ∀ b b', color b' = σ (color b) → U (scalar b) = scalar b' := by
    intro b b' hb
    exact (splice_scalar (u₀ q) (u₂ q) (scalar b) rfl).trans (hs b b' hb)
  have hrow : ∀ F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
      (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
        r (sd F') = U (r (sd F)) := by
    intro F F' hp
    exact (h₂ F F' hp).trans (splice_row (u₀ q) (u₂ q) (r (sd F)) rfl).symm
  refine ⟨?_, hscalar, hrow, ?_, hread, ?_⟩
  · intro D
    exact (splice_row (u₀ q) (u₂ q) (pack D) rfl).trans (hpure D)
  · intro b b' F F' hb hp
    rw [map_add, hscalar b b' hb, hrow F F' hp]
  · intro _w _w' _C p z p' z' φ F F' hp hz hF hF'
    apply hrow F F'
    intro x y
    rw [hF', hF]
    obtain ⟨haxis, _⟩ :=
      the_single_quaternion_axis_turns_every_unprojected_physical_product.{u}
    exact (haxis j hq).2.2.2 (TangentSpace (𝓡 4) q) p z p' z' φ hp hz x y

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
          (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
        let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
          (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows);
          (∀ D, U (pack D) = pack (fun s => σ (D s))) ∧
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
            r (sd F') = U (r (sd F))) := one_turn_preserves_all_pure_slots_and_the_actual_high_diagonal.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneTurnPreservesAllPureSlotsAndTheActualHighDiagonal
