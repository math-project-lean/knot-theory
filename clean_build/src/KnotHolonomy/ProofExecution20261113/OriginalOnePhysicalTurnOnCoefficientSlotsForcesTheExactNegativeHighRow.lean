import KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel
import KnotHolonomy.ProofExecution20261113.OriginalOneRawBilinearReadingDeterminesEveryRotatedHighRow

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
open OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel
open private k proj rotate square_rotate axis_data from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow

universe u

private def slots
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) :
    ((Fin 2 → Fin 4) → HilbertSU2) →ₗ[ℝ] NativePointRows where
  toFun A := WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2))
  map_add' A B := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (zero_add (0 : NativeCoordinate 0)).symm
    · apply WithLp.ofLp_injective 2
      funext idx
      change I (A idx.1 + B idx.1) idx.2 = (I (A idx.1) + I (B idx.1)) idx.2
      rw [map_add]
  map_smul' c A := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (0 : NativeCoordinate 0) = c • (0 : NativeCoordinate 0)
      rw [smul_zero]
    · apply WithLp.ofLp_injective 2
      funext idx
      change I (c • A idx.1) idx.2 = (c • I (A idx.1)) idx.2
      rw [map_smul]

private theorem turn_on_projection (j : HilbertSU2)
    (hj : toMatrix j * toMatrix j = -1) (b : HilbertSU2) :
    rotate j (proj j b) = k j b := by
  obtain ⟨_, _, hpp, hkp, _⟩ := axis_data j hj b
  change proj j b - proj j (proj j b) + k j (proj j b) = k j b
  rw [hpp, hkp, sub_self, zero_add]

private theorem projected_slots (j : HilbertSU2)
    (hj : toMatrix j * toMatrix j = -1)
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
    (U : NativePointRows →ₗ[ℝ] NativePointRows)
    (turn : ∀ A, U (slots I A) = slots I (fun s => rotate j (A s))) :
    let Q' := (1 / 2 : ℝ) • (LinearMap.id - U.comp U)
    let K' := U.comp Q'
    ∀ A, Q' (slots I A) = slots I (fun s => proj j (A s)) ∧
      K' (slots I A) = slots I (fun s => k j (A s)) ∧
      -K' (slots I A) = slots I (fun s => -k j (A s)) := by
  intro Q' K' A
  have hQ : Q' (slots I A) = slots I (fun s => proj j (A s)) := by
    change (1 / 2 : ℝ) • (slots I A - U (U (slots I A))) = _
    rw [turn A, turn, ← map_sub, ← map_smul]
    apply congrArg (slots I)
    funext s
    change (1 / 2 : ℝ) • (A s - rotate j (rotate j (A s))) = proj j (A s)
    rw [square_rotate j hj (A s), sub_sub_cancel, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hK : K' (slots I A) = slots I (fun s => k j (A s)) := by
    change U (Q' (slots I A)) = _
    rw [hQ, turn]
    apply congrArg (slots I)
    funext s
    exact turn_on_projection j hj (A s)
  refine ⟨hQ, hK, ?_⟩
  rw [hK]
  exact (map_neg (slots I) (fun s => k j (A s))).symm

theorem one_physical_turn_on_coefficient_slots_forces_the_exact_negative_high_row :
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
        (j : HilbertSU2), toMatrix j * toMatrix j = -1 →
        ∀ U : NativePointRows →ₗ[ℝ] NativePointRows,
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual j) b
        let Q := fun b => -K (K b)
        let σ := fun b => b - Q b + K b
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
        let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
          (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows)
        (∀ A, U (pack A) = pack (fun s => σ (A s))) →
        let Q' := (1 / 2 : ℝ) • (LinearMap.id - U.comp U)
        let K' := U.comp Q'
        let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
            ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
        ∀ F Y : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
          (∀ x w, color (Y ![x,w]) = -K (color (F ![x,w]))) →
          -K' (r F) = r Y := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad q color j hj U K _Q _σ I _pack hturn _Q' K' r F Y hY
  let frame := fun (s : Fin 2 → Fin 4) (i : Fin 2) =>
    CovariantSobolev.metricFrame g q (s i)
  let samples := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
    fun s : Fin 2 → Fin 4 => color (W (frame s))
  have hr : ∀ W, r W = slots I (samples W) := by
    intro W
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      funext idx
      change (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
        ad q ASDDomains.coefficientBasis) (W (frame idx.1)) idx.2 =
        (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
        ad q ASDDomains.coefficientBasis) (color.symm (color (W (frame idx.1)))) idx.2
      rw [color.symm_apply_apply]
  have hs : (fun s => -k j (samples F s)) = samples Y := by
    funext s
    have hv : frame s = ![frame s 0, frame s 1] := by
      funext i
      fin_cases i <;> rfl
    change -K (color (F (frame s))) = color (Y (frame s))
    rw [hv]
    exact (hY _ _).symm
  calc
    -K' (r F) = -K' (slots I (samples F)) := by rw [hr F]
    _ = slots I (fun s => -k j (samples F s)) :=
      (projected_slots j hj I U hturn (samples F)).2.2
    _ = slots I (samples Y) := by rw [hs]
    _ = r Y := (hr Y).symm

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
        (j : HilbertSU2), toMatrix j * toMatrix j = -1 →
        ∀ U : NativePointRows →ₗ[ℝ] NativePointRows,
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual j) b
        let Q := fun b => -K (K b)
        let σ := fun b => b - Q b + K b
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
        let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
          (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows)
        (∀ A, U (pack A) = pack (fun s => σ (A s))) →
        let Q' := (1 / 2 : ℝ) • (LinearMap.id - U.comp U)
        let K' := U.comp Q'
        let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
            ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
        ∀ F Y : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
          (∀ x w, color (Y ![x,w]) = -K (color (F ![x,w]))) →
          -K' (r F) = r Y := one_physical_turn_on_coefficient_slots_forces_the_exact_negative_high_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow
