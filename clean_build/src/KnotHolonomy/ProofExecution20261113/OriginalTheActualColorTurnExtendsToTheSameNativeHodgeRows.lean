import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow
import KnotHolonomy.ProofExecution20261113.OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad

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
open OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow
open OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad
open private slots from
  KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow
open private rows project project_rows from
  KnotHolonomy.ProofExecution20261113.OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualColorTurnExtendsToTheSameNativeHodgeRows

universe u

private def turn (j : HilbertSU2) : HilbertSU2 →ₗ[ℝ] HilbertSU2 :=
  let K := (1 / 2 : ℝ) • (adjoint (toActual j)).toLinearMap
  LinearMap.id - (-(K.comp K)) + K

private def turnSlots (j : HilbertSU2) :
    ((Fin 2 → Fin 4) → HilbertSU2) →ₗ[ℝ] ((Fin 2 → Fin 4) → HilbertSU2) where
  toFun A s := turn j (A s)
  map_add' A B := by
    funext s
    exact map_add (turn j) (A s) (B s)
  map_smul' c A := by
    funext s
    exact map_smul (turn j) c (A s)

/-- Recover a color by reading all coefficient indices for one frame pair. -/
private theorem slots_injective
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
    (hI : Function.Injective I) : Function.Injective (slots I) := by
  intro A B h
  funext s
  apply hI
  apply WithLp.ofLp_injective 2
  funext i
  exact congrArg (fun z : NativePointRows => z.ofLp.2.ofLp (s, i)) h

/-- The left inverse only constrains the extension on the actual slots. -/
private theorem extend_turn
    (I : HilbertSU2 →ₗ[ℝ] EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
    (hI : Function.Injective I) (j : HilbertSU2) :
    ∃ U : NativePointRows →ₗ[ℝ] NativePointRows,
      ∀ A, U (slots I A) = slots I (fun s => turn j (A s)) := by
  obtain ⟨L, hL⟩ := (slots I).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (slots_injective I hI))
  refine ⟨((slots I).comp (turnSlots j)).comp L, ?_⟩
  intro A
  have hA : L (slots I A) = A :=
    congrArg (fun f : ((Fin 2 → Fin 4) → HilbertSU2) →ₗ[ℝ]
      ((Fin 2 → Fin 4) → HilbertSU2) => f A) hL
  change slots I (turnSlots j (L (slots I A))) = _
  exact congrArg (fun B => slots I (turnSlots j B)) hA

/-- Use the same metric projection for both coefficient maps. -/
private theorem transport_pairs
    {Knot : Representative} {disk : ImmersedDisk Knot} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L D : W →ₗ[ℝ] HilbertSU2)
    (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hp : ∀ x w, L (F' ![x,w]) = D (F ![x,w])) :
    let sd := fun A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W =>
      (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A)
    ∀ v : Fin 2 → TangentSpace (𝓡 4) q, L (sd F' v) = D (sd F v) := by
  intro sd v
  have he : rows L F' = rows D F := by
    funext x w
    exact hp x w
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change rows L (sd F') (v 0) (v 1) = rows D (sd F) (v 0) (v 1)
  exact (project_rows G g q L F' (v 0) (v 1)).symm.trans
    ((congrArg (project G g q (v 0) (v 1)) he).trans
      (project_rows G g q D F (v 0) (v 1)))

theorem the_actual_color_turn_extends_to_the_same_native_hodge_rows :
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
        let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
          (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows)
        let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
            ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
        let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
        ∃ U : NativePointRows →ₗ[ℝ] NativePointRows,
          (∀ A, U (pack A) = pack (fun s => σ (A s))) ∧
          ∀ F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
            r (sd F') = U (r (sd F)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad q color j _K _Q _σ I _pack r sd
  have hI : Function.Injective I := by
    intro b c h
    apply color.symm.injective
    exact (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
      ad q ASDDomains.coefficientBasis).injective h
  obtain ⟨U, hU⟩ := extend_turn I hI j
  refine ⟨U, hU, ?_⟩
  intro F F' hp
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
  have ht : samples (sd F') = fun s => turn j (samples (sd F) s) := by
    funext s
    exact transport_pairs G g q color.toLinearMap ((turn j).comp color.toLinearMap)
      F F' hp (frame s)
  rw [hr (sd F'), hr (sd F), ht, hU]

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
        let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
          (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows)
        let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
            ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
        let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
          (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
        ∃ U : NativePointRows →ₗ[ℝ] NativePointRows,
          (∀ A, U (pack A) = pack (fun s => σ (A s))) ∧
          ∀ F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            (∀ x w, color (F' ![x,w]) = σ (color (F ![x,w]))) →
            r (sd F') = U (r (sd F)) := the_actual_color_turn_extends_to_the_same_native_hodge_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualColorTurnExtendsToTheSameNativeHodgeRows
