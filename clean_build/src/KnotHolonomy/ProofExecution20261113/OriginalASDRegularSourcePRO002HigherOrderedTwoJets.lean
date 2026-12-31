import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFirstStep
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeSlotReindex
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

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
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTwoJets

open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002HigherHodgeFrame
open OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
open OriginalASDRegularSourcePRO002HigherHodgeAlgebra
open OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open private castSlots castSlots_eval castSlots_preserves castSlots_successor from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets
open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- Only the equality of the original tensor-rank indices is transported;
the tensor, connection, and the order of all derivative slots stay unchanged. -/
def sameOrderedTwoJet :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      ASDAdjoint.CovariantTensor S.bundle (j + 2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT j
  exact castSlots (A := ASDAdjoint.CovariantTensor S.bundle) (same_native_tensor_rank 2 j)
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j)

theorem sameOrderedTwoJet_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (sameOrderedTwoJet S T hT j) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT j
  unfold sameOrderedTwoJet
  exact castSlots_preserves (A := ASDAdjoint.CovariantTensor S.bundle)
    (fun _ => CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel)
    (same_native_tensor_rank 2 j)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j)

theorem sameOrderedTwoJet_zero :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      sameOrderedTwoJet S T hT 0 = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT
  simpa only [sameOrderedTwoJet, castSlots] using
    AdjointHigherCovariantJets.smoothJetTensor_zero S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT

theorem sameOrderedTwoJet_succ :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      sameOrderedTwoJet S T hT (j + 1) =
        AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
          S.nativeAdjoint.val (sameOrderedTwoJet S T hT j) (sameOrderedTwoJet_smooth S T hT j) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT j
  unfold sameOrderedTwoJet
  rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
  exact castSlots_successor (A := ASDAdjoint.CovariantTensor S.bundle)
    (fun _ => CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel)
    (fun _ A hA => AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint
      S.metricData.metric S.nativeAdjoint.val A hA)
    (same_native_tensor_rank 2 j)
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j)

theorem sameOrderedTwoJet_value :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ)
      (q : ASDGeometry.Complement S.completion)
      (v : Fin (j + 2) → TangentSpace (𝓡 4) q),
      sameOrderedTwoJet S T hT j q v =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T j q (fun i => v (Fin.cast (same_native_tensor_rank 2 j) i)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT j q v
  let J := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j
  calc
    sameOrderedTwoJet S T hT j q v =
        J q (fun i => v (Fin.cast (same_native_tensor_rank 2 j) i)) := by
      exact castSlots_eval (A := ASDAdjoint.CovariantTensor S.bundle)
        (fun _ A x w => A x w) (same_native_tensor_rank 2 j) J q v
    _ = _ := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j q) _

/-- The physical self-dual antisymmetrization is exactly the existing
selfDualPart of the existing alternating part, with no substitute operator. -/
def samePhysicalSelfdualAntisym (T : ASDAdjoint.CovariantTensor S.bundle 2) :
    ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
  (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun x => antisymmetricPart (T x)) q).toContinuousMultilinearMap

theorem samePhysicalSelfdualAntisym_smooth
    (hGeom : S.GeometryConditions) (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (hT : OriginalASDLinearizationToNativeFredholm.actualOriginalNativeSmoothPredicate S 2 T) :
    OriginalASDLinearizationToNativeFredholm.actualOriginalNativeSmoothPredicate S 2
      (samePhysicalSelfdualAntisym S T) :=
  (same_smooth_tensor_has_smooth_trace_and_selfdual_exterior S hGeom T hT).2

/-- The actual physical zero-order projection has the exact signed rows
used in the covariant-derivative induction. -/
theorem samePhysicalSelfdualAntisym_anchored_value :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (extChartAt (𝓡 4) a).source) (i j : Fin 4),
      let e := fun k => LocalMetricFrame.frameField S.metricData.metric a k q
      samePhysicalSelfdualAntisym S T q ![e i,e j] =
        projectedLinear (if 0 < ASDGeometry.orientationForm S.completion q e then 1 else -1)
          (fun k l => T q ![e k,e l]) i j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro T a q hq i j e
  have hs := same_physical_hodge_on_anchored_frame_all_slots
    S.completion S.metricData.metric a q hq (antisymmetricPart (T q)) i j
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun x => antisymmetricPart (T x)) q) ![e i,e j] = _
  dsimp only at hs
  simp only [ASDClosedGraph.selfDualPart, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply]
  rw [hs, projectedLinear_value]
  simp only [antisymmetricPart_read, antisymmetricRow]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTwoJets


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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAllJets

open OriginalASDRegularSourcePRO002HigherOrderedTwoJets
open OriginalASDRegularSourcePRO002HigherHodgeFirstStep
open OriginalASDRegularSourcePRO002HigherHodgeFrame
open OriginalASDRegularSourcePRO002HigherHodgeConnectionAction

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- Every original covariant jet of the actual physical self-dual exterior
projection is the same signed last-two-slot projection of the original jet.
The chart anchor is fixed while differentiating and no measurable frame
assumption is introduced. -/
theorem same_physical_selfdual_antisym_has_all_original_anchored_jet_rows
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      let U := samePhysicalSelfdualAntisym S T
      let hU := samePhysicalSelfdualAntisym_smooth S hGeom T hT
      ∀ (n : ℕ) (a q : ASDGeometry.Complement S.completion)
        (hq : q ∈ (extChartAt (𝓡 4) a).source)
        (β : Fin n → Fin 4) (i j : Fin 4),
        let e := LocalMetricFrame.frameField S.metricData.metric a
        sameOrderedTwoJet S U hU n q (fun t => e (Fin.append β ![i,j] t) q) =
          projectedLinear (if 0 < ASDGeometry.orientationForm S.completion q
            (fun k => e k q) then 1 else -1)
            (fun k l => sameOrderedTwoJet S T hT n q
              (fun t => e (Fin.append β ![k,l] t) q)) i j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT U hU n
  induction n with
  | zero =>
    intro a q hq β i j e
    simp only [sameOrderedTwoJet_zero]
    have hslots (k l : Fin 4) :
        (fun t => e (Fin.append β ![k,l] t) q) = ![e k q,e l q] := by
      funext t
      fin_cases t <;> rfl
    simp only [hslots]
    exact samePhysicalSelfdualAntisym_anchored_value S T a q hq i j
  | succ n ih =>
    intro a q hq β i j e
    let γ : Fin n → Fin 4 := Fin.tail β
    have hβ : β = Fin.cons (β 0) γ := (Fin.cons_self_tail β).symm
    rw [hβ]
    simp only [sameOrderedTwoJet_succ]
    exact same_original_first_tensor_preserves_projected_last_slots S n
      (sameOrderedTwoJet S T hT n) (sameOrderedTwoJet S U hU n)
      (sameOrderedTwoJet_smooth S T hT n) (sameOrderedTwoJet_smooth S U hU n)
      a q hq
      (fun x => if 0 < ASDGeometry.orientationForm S.completion x
        (fun k => e k x) then 1 else -1)
      (same_anchored_orientation_sign_locally_constant S.completion S.metricData.metric a q hq)
      (fun x hx δ k l => ih a x hx δ k l) γ (β 0) i j

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAllJets
