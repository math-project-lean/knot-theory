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
open private turn from KnotHolonomy.ProofExecution20261113.OriginalTheActualColorTurnExtendsToTheSameNativeHodgeRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePointwiseTurnCarriesBothScalarAndHodgeRows

universe u

/-- Place the fiber coordinates in degree zero with the two-form row zero. -/
private def scalarSlot
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) :
    HilbertSU2 →ₗ[ℝ] NativePointRows where
  toFun b := WithLp.toLp 2 (WithLp.toLp 2 (fun idx => I b idx.2), 0)
  map_add' a b := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext idx
      change I (a + b) idx.2 = (I a + I b) idx.2
      rw [map_add]
    · exact (zero_add (0 : NativeCoordinate 2)).symm
  map_smul' c b := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext idx
      change I (c • b) idx.2 = (c • I b) idx.2
      rw [map_smul]
    · change (0 : NativeCoordinate 2) = c • (0 : NativeCoordinate 2)
      rw [smul_zero]

private theorem scalarSlot_injective
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
    (hI : Function.Injective I) : Function.Injective (scalarSlot I) := by
  intro b c h
  apply hI
  apply WithLp.ofLp_injective 2
  funext i
  exact congrArg (fun v : NativePointRows => v.ofLp.1.ofLp (0, i)) h

/-- Project before applying either extension. The two extensions are unrestricted
on the complement of their respective images. -/
private def scalarPart : NativePointRows →ₗ[ℝ] NativePointRows where
  toFun v := WithLp.toLp 2 (v.ofLp.1, 0)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · exact (zero_add (0 : NativeCoordinate 2)).symm
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · change (0 : NativeCoordinate 2) = c • (0 : NativeCoordinate 2)
      rw [smul_zero]

private theorem join_rows
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
    (hI : Function.Injective I) (j : HilbertSU2)
    (U₂ : NativePointRows →ₗ[ℝ] NativePointRows) :
    ∃ U : NativePointRows →ₗ[ℝ] NativePointRows,
      (∀ b, U (scalarSlot I b) = scalarSlot I (turn j b)) ∧
      ∀ v, scalarPart v = 0 → U v = U₂ v := by
  obtain ⟨L, hL⟩ := (scalarSlot I).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (scalarSlot_injective I hI))
  let D := ((scalarSlot I).comp (turn j)).comp L
  let R := (LinearMap.id : NativePointRows →ₗ[ℝ] NativePointRows) - scalarPart
  refine ⟨D.comp scalarPart + U₂.comp R, ?_, ?_⟩
  · intro b
    have hb : L (scalarSlot I b) = b :=
      congrArg (fun f : HilbertSU2 →ₗ[ℝ] HilbertSU2 => f b) hL
    have hs : scalarPart (scalarSlot I b) = scalarSlot I b := rfl
    change D (scalarPart (scalarSlot I b)) +
      U₂ (scalarSlot I b - scalarPart (scalarSlot I b)) = _
    rw [hs, sub_self, map_zero, add_zero]
    exact congrArg (fun c => scalarSlot I (turn j c)) hb
  · intro v hv
    change D (scalarPart v) + U₂ (v - scalarPart v) = _
    rw [hv, map_zero, zero_add, sub_zero]

/-- Degree zero has a unique frame argument, including at the actual base point. -/
private theorem read_scalar :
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
      ∀ (q : P) (color : ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2),
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
        let scalar := fun b : ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (WithLp.toLp 2 (fun idx => I (color b) idx.2), 0) : NativePointRows);
          (∀ a : ASDAdjoint.CovariantTensor S.bundle 0,
            scalar (a q 0) = (WithLp.toLp 2
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
                (p := 0) ad g q ASDDomains.coefficientBasis (a q), 0) : NativePointRows)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad q color _I _scalar a
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext idx
    let v : Fin 0 → TangentSpace (𝓡 4) q :=
      fun t => CovariantSobolev.metricFrame g q (idx.1 t)
    have hv : v = 0 := by
      funext t
      exact Fin.elim0 t
    change (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
      ad q ASDDomains.coefficientBasis) (color.symm (color (a q 0))) idx.2 =
      (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
      ad q ASDDomains.coefficientBasis) (a q v) idx.2
    rw [color.symm_apply_apply, hv]
  · rfl

theorem the_same_pointwise_turn_carries_both_scalar_and_hodge_rows :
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
      ∀ (q : P) (color : ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
        (j : HilbertSU2),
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
        ∃ U : NativePointRows →ₗ[ℝ] NativePointRows,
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
          (toMatrix j * toMatrix j = -1 →
          let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix j)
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
  intro g ad q color j _K _Q σ I scalar r sd
  have hI : Function.Injective I := by
    intro b c h
    apply color.symm.injective
    exact (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
      ad q ASDDomains.coefficientBasis).injective h
  obtain ⟨U₂, _, h₂⟩ :=
    the_actual_color_turn_extends_to_the_same_native_hodge_rows S q color j
  obtain ⟨U, h₀, hrest⟩ := join_rows I hI j U₂
  have hscalar : ∀ b b', color b' = σ (color b) → U (scalar b) = scalar b' := by
    intro b b' hb
    change U (scalarSlot I (color b)) = scalarSlot I (color b')
    exact (h₀ (color b)).trans (congrArg (scalarSlot I) hb.symm)
  have hrow : ∀ F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
      (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
        r (sd F') = U (r (sd F)) := by
    intro F F' hp
    have hz : scalarPart (r (sd F)) = 0 := rfl
    rw [hrest _ hz]
    exact h₂ F F' hp
  refine ⟨U, hscalar, hrow, ?_, read_scalar S q color, ?_⟩
  · intro b b' F F' hb hp
    rw [map_add, hscalar b b' hb, hrow F F' hp]
  · intro hj _w _w' _C p z p' z' φ F F' hp hz hF hF'
    apply hrow F F'
    intro x y
    rw [hF', hF]
    obtain ⟨haxis, _⟩ :=
      the_single_quaternion_axis_turns_every_unprojected_physical_product.{u}
    exact (haxis j hj).2.2.2 (TangentSpace (𝓡 4) q) p z p' z' φ hp hz x y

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
      ∀ (q : P) (color : ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
        (j : HilbertSU2),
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
        ∃ U : NativePointRows →ₗ[ℝ] NativePointRows,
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
          (toMatrix j * toMatrix j = -1 →
          let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix j)
          let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix j)
          let C := fun (a b : HilbertSU2) => adjoint (toActual a) b
          ∀ (p z p' z' : TangentSpace (𝓡 4) q → HilbertSU2) (φ : ℝ)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
            (∀ x, toMatrix (p' x) = w * toMatrix (p x) * w') →
            (∀ x, toMatrix (z' x) = w * toMatrix (z x) * w') →
            (∀ x y, color (F ![x,y]) = φ • (C (p x) (z y) - C (p y) (z x))) →
            (∀ x y, color (F' ![x,y]) = φ • (C (p' x) (z' y) - C (p' y) (z' x))) →
            r (sd F') = U (r (sd F))) := the_same_pointwise_turn_carries_both_scalar_and_hodge_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePointwiseTurnCarriesBothScalarAndHodgeRows
