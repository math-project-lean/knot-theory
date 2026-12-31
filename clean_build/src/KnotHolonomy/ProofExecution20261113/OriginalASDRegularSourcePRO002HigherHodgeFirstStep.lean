import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherDerivativeAtSections
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeSlotCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFrameConnection

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFirstStep

open OriginalASDRegularSourcePRO002HigherDerivativeAtSections
open OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
open OriginalASDRegularSourcePRO002HigherHodgeSlotCorrection
open OriginalASDRegularSourcePRO002HigherFirstTensorFrame
open OriginalASDRegularSourcePRO002HigherFrameConnection

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The actual connection respects the same finite signed projection whenever
the actual differentiable section germs have that relation. -/
theorem same_native_derivative_respects_projected_section_germs
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : ℝ) (R U : Fin 4 → Fin 4 → differentiableSectionsAt S q),
      (∀ᶠ x in 𝓝 q, ∀ i j,
        (U i j).val x = projectedLinear s (fun k l => (R k l).val x) i j) →
      ∀ (v : TangentSpace (𝓡 4) q) (i j : Fin 4),
        S.nativeAdjoint.val (U i j).val q v =
          projectedLinear s (fun k l => S.nativeAdjoint.val (R k l).val q v) i j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s R U hRows v i j
  let ev (x : ASDGeometry.Complement S.completion) :
      differentiableSectionsAt S q →ₗ[ℝ] ASDAdjoint.Fiber S.bundle x := {
    toFun := fun σ => σ.val x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hEq : ∀ᶠ x in 𝓝 q,
      (U i j).val x = (projectedLinear s R i j).val x := by
    filter_upwards [hRows] with x hx
    exact (hx i j).trans
      (real_linear_coefficient_action_commutes_with_projected_rows (ev x) s R i j).symm
  have hD := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (U i j).property (projectedLinear s R i j).property Filter.univ_mem hEq
  let L : differentiableSectionsAt S q →ₗ[ℝ] ASDAdjoint.Fiber S.bundle q := {
    toFun := fun σ => nativeDerivativeAtLinear S q σ v
    map_add' := by intro σ τ; rw [map_add]; rfl
    map_smul' := by intro c σ; rw [map_smul]; rfl }
  calc
    S.nativeAdjoint.val (U i j).val q v = L (projectedLinear s R i j) := by
      exact congrArg (fun f => f v) hD
    _ = projectedLinear s (fun k l => S.nativeAdjoint.val (R k l).val q v) i j :=
      real_linear_coefficient_action_commutes_with_projected_rows L s R i j

/-- Evaluation of an original smooth tensor on a fixed anchored metric frame
is an actual differentiable adjoint section at every point in that chart. -/
def same_anchored_tensor_component :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (extChartAt (𝓡 4) a).source) (γ : Fin p → Fin 4),
      differentiableSectionsAt S q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT a q hq γ
  let e := LocalMetricFrame.frameField S.metricData.metric a
  refine ⟨fun x => T x (fun k => e (γ k) x), ?_⟩
  have h := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn S.bundle S.adjoint
    T hT (extChartAt (𝓡 4) a).source (isOpen_extChartAt_source a)
    (fun k => e (γ k)) (fun k => LocalMetricFrame.frameField_contMDiffOn S.metricData.metric a (γ k))
  exact (h.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hq)).mdifferentiableAt (by simp)

/-- The original first covariant tensor, with its two final slots separated
from the unchanged derivative prefix, has exactly the finite slot correction. -/
theorem same_original_first_tensor_has_all_slot_correction :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle (p + 2))
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (extChartAt (𝓡 4) a).source)
      (d i j : Fin 4) (β : Fin p → Fin 4),
    let g := S.metricData.metric
    let e := LocalMetricFrame.frameField g a
    let R := fun (γ : Fin p → Fin 4) (k l : Fin 4) =>
      T q (fun t => e (Fin.append γ ![k,l] t) q)
    AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint g S.nativeAdjoint.val T hT q
        (fun t => e (Fin.append (Fin.cons d β) ![i,j] t) q) =
      S.nativeAdjoint.val (fun x => T x (fun t => e (Fin.append β ![i,j] t) x)) q (e d q) -
        allSlotCorrection p (fun k l => LocalMetricFrame.correctionCoefficient g a d k l q) R β i j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT a q hq d i j β g e R
  classical
  have h := same_original_first_tensor_in_anchored_frame S (p + 2) T hT a q hq d
    (Fin.append β ![i,j])
  rw [same_new_derivative_prefix_keeps_the_two_final_slots] at h
  have hupdate (γ : Fin (p + 2) → Fin 4) (r : Fin (p + 2)) (l : Fin 4) :
      Function.update (fun k => e (γ k) q) r (e l q) =
        (fun k => e (Function.update γ r l k) q) := by
    funext k
    by_cases hk : k = r
    · subst k; simp
    · simp [Function.update_of_ne hk]
  dsimp only [g, e] at hupdate
  simp only [hupdate] at h
  have hsplit := same_full_slot_correction_splits_at_the_last_two_slots p
    (fun k l => LocalMetricFrame.correctionCoefficient S.metricData.metric a d k l q)
    (fun γ => T q (fun t => LocalMetricFrame.frameField S.metricData.metric a (γ t) q))
    β i j
  rw [hsplit] at h
  simpa only [allSlotCorrection, Finset.sum_apply, Pi.add_apply, Pi.smul_apply] using h

/-- One actual covariant derivative preserves the same last-two-slot signed
projection. The row relation is the induction hypothesis, and the sign is
only required to be locally constant at the point where the derivative is taken. -/
theorem same_original_first_tensor_preserves_projected_last_slots :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle (p + 2))
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U)
      (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (extChartAt (𝓡 4) a).source)
      (s : ASDGeometry.Complement S.completion → ℝ)
      (hs : ∀ᶠ x in 𝓝 q, s x = s q)
      (hRows : ∀ x ∈ (extChartAt (𝓡 4) a).source,
        ∀ (β : Fin p → Fin 4) (i j : Fin 4),
          U x (fun t => LocalMetricFrame.frameField S.metricData.metric a
            (Fin.append β ![i,j] t) x) =
          projectedLinear (s x) (fun k l => T x
            (fun t => LocalMetricFrame.frameField S.metricData.metric a
              (Fin.append β ![k,l] t) x)) i j),
      ∀ (β : Fin p → Fin 4) (d i j : Fin 4),
        AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
          S.nativeAdjoint.val U hU q
          (fun t => LocalMetricFrame.frameField S.metricData.metric a
            (Fin.append (Fin.cons d β) ![i,j] t) q) =
        projectedLinear (s q) (fun k l =>
          AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
            S.nativeAdjoint.val T hT q
            (fun t => LocalMetricFrame.frameField S.metricData.metric a
              (Fin.append (Fin.cons d β) ![k,l] t) q)) i j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T U hT hU a q hq s hs hRows β d i j
  classical
  let g := S.metricData.metric
  let e := LocalMetricFrame.frameField g a
  let R := fun (γ : Fin p → Fin 4) (k l : Fin 4) =>
    T q (fun t => e (Fin.append γ ![k,l] t) q)
  let RU := fun (γ : Fin p → Fin 4) (k l : Fin 4) =>
    U q (fun t => e (Fin.append γ ![k,l] t) q)
  let DR := fun k l => S.nativeAdjoint.val
    (fun x => T x (fun t => e (Fin.append β ![k,l] t) x)) q (e d q)
  let DU := fun k l => S.nativeAdjoint.val
    (fun x => U x (fun t => e (Fin.append β ![k,l] t) x)) q (e d q)
  let w := fun k l => LocalMetricFrame.correctionCoefficient g a d k l q
  have hRU : RU = fun γ => projectedLinear (s q) (R γ) := by
    funext γ k l
    exact hRows q hq γ k l
  have hDU : DU = projectedLinear (s q) DR := by
    funext k l
    let RT := fun k l => same_anchored_tensor_component S (p + 2) T hT a q hq
      (Fin.append β ![k,l])
    let UT := fun k l => same_anchored_tensor_component S (p + 2) U hU a q hq
      (Fin.append β ![k,l])
    apply same_native_derivative_respects_projected_section_germs S q (s q) RT UT
      (v := e d q) (i := k) (j := l)
    filter_upwards [hs, (isOpen_extChartAt_source a).mem_nhds hq] with x hsx hx
    intro b c
    change U x (fun t => e (Fin.append β ![b,c] t) x) =
      projectedLinear (s q) (fun k l => T x
        (fun t => e (Fin.append β ![k,l] t) x)) b c
    simpa only [hsx, e, g] using hRows x hx β b c
  have hw : ∀ k l, w k l = -w l k :=
    actual_anchored_frame_connection_coefficients_are_skew g a q hq d
  have hc := projected_last_slots_commute_with_all_covariant_slot_corrections
    p (s q) w hw R β
  rw [← hRU] at hc
  rw [same_original_first_tensor_has_all_slot_correction S p U hU a q hq d i j β]
  have hTrows :
      (fun k l => AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint g
        S.nativeAdjoint.val T hT q (fun t => e (Fin.append (Fin.cons d β) ![k,l] t) q)) =
      DR - allSlotCorrection p w R β := by
    funext k l
    exact same_original_first_tensor_has_all_slot_correction S p T hT a q hq d k l β
  rw [hTrows, map_sub]
  change DU i j - allSlotCorrection p w RU β i j =
    projectedLinear (s q) DR i j - projectedLinear (s q) (allSlotCorrection p w R β) i j
  rw [hDU, hc]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFirstStep
