import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTwoJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeTensorTransport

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets

open OriginalASDRegularSourcePRO002HigherOrderedTwoJets
open OriginalASDRegularSourcePRO002HigherHodgeAllJets
open OriginalASDRegularSourcePRO002HigherHodgeTensorTransport
open OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002HigherHodgeAlgebra
open private lastSlots lastSlots_apply evaluate_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The literal original covariant jets of the physical self-dual
antisymmetrization have the same signed rows in the original preferred CFC
readout. The proof transports an actual tensor equality between the two
different frames, so it needs no measurable frame assumption. -/
theorem same_physical_selfdual_antisym_has_all_original_weighted_jet_rows
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (j : ℕ) (q : ASDGeometry.Complement S.completion),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
        (samePhysicalSelfdualAntisym S T) j q =
      sameNativeSelfdualAlternatingRows j (preferredOrientationSign S.completion q)
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT j q
  let U := samePhysicalSelfdualAntisym S T
  have hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U :=
    samePhysicalSelfdualAntisym_smooth S hGeom T hT
  let TJ := sameOrderedTwoJet S T hT j q
  let UJ := sameOrderedTwoJet S U hU j q
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let s := preferredOrientationSign S.completion q
  have hTensor : ∀ x : Fin j → TangentSpace (𝓡 4) q,
      lastSlots UJ x =
        samePhysicalLastProjection S.completion S.metricData.metric q (lastSlots TJ x) := by
    apply same_anchored_rows_determine_original_physical_last_slots
      S.completion S.metricData.metric q q (mem_extChartAt_source q) j TJ UJ
    intro β i k
    exact same_physical_selfdual_antisym_has_all_original_anchored_jet_rows
      S hGeom T hT j q q (mem_extChartAt_source q) β i k
  have hRows (β : Fin j → Fin 4) (i k : Fin 4) :
      UJ (fun t => e (Fin.append β ![i,k] t)) =
        projectedLinear s
          (fun a b => TJ (fun t => e (Fin.append β ![a,b] t))) i k := by
    let x := fun r => e (β r)
    have happ (a b : Fin 4) : (fun t => e (Fin.append β ![a,b] t)) =
        Fin.append x ![e a,e b] := by
      rw [evaluate_append]
      congr 1
      funext t
      fin_cases t <;> rfl
    have h := congrArg (fun A : TangentSpace (𝓡 4) q [×2]→L[ℝ]
        ASDAdjoint.Fiber S.bundle q => A ![e i,e k]) (hTensor x)
    rw [samePhysicalLastProjection_original_CFC_value] at h
    simpa only [lastSlots_apply, happ] using h
  apply (sameNativeTwoJetReindex j).injective
  ext idx
  rcases idx with ⟨⟨β,c⟩,i,k⟩
  simp only [sameNativeTwoJetReindex_value, sameNativeSelfdualAlternatingRows_value]
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  let L : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ := {
    toFun := fun z => I z c
    map_add' := by intro z w; rw [map_add]; rfl
    map_smul' := by intro a z; rw [map_smul]; rfl }
  have hRead (B : ASDAdjoint.CovariantTensor S.bundle 2)
      (hB : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel B) (a b : Fin 4) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) B j q
          (fun t => Fin.append β ![a,b] (Fin.cast (same_native_tensor_rank 2 j) t),c) =
        L (sameOrderedTwoJet S B hB j q (fun t => e (Fin.append β ![a,b] t))) := by
    calc
      _ = L (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val B j q
          (fun t => e (Fin.append β ![a,b] (Fin.cast (same_native_tensor_rank 2 j) t)))) := by
        change (1 : ℝ) * _ = _
        exact one_mul _
      _ = _ := congrArg L
        (sameOrderedTwoJet_value S B hB j q (fun t => e (Fin.append β ![a,b] t))).symm

  have hScalar := (congrArg L (hRows β i k)).trans
    (real_linear_coefficient_action_commutes_with_projected_rows L s
      (fun a b => TJ (fun t => e (Fin.append β ![a,b] t))) i k)
  calc
    _ = L (UJ (fun t => e (Fin.append β ![i,k] t))) := hRead U hU i k
    _ = projectedLinear s
        (fun a b => L (TJ (fun t => e (Fin.append β ![a,b] t)))) i k := hScalar
    _ = projectedLinear s
        (fun a b => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q
            (fun t => Fin.append β ![a,b] (Fin.cast (same_native_tensor_rank 2 j) t),c)) i k := by
      apply congrArg (fun R : Fin 4 → Fin 4 → ℝ => projectedLinear s R i k)
      funext a b
      exact (hRead T hT a b).symm
    _ = _ := by
      rw [projectedLinear_value]
      rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets
