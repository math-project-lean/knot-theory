import KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
import KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Set Function Bundle Manifold Matrix
open scoped Manifold BigOperators InnerProductSpace

namespace Knot036.Bands

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.ASDDomains (nativeTensorCoefficient)

private theorem diagonal_slot_contraction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : (Fin 2 → Fin 4) → V) :
    (∑ i : Fin 2 → Fin 4, ∑ k : Fin 2 → Fin 4,
      (∏ j : Fin 2, (1 : Matrix (Fin 4) (Fin 4) ℝ) (i j) (k j)) *
        inner ℝ (f i) (f k)) =
      ∑ i : Fin 2 → Fin 4, ‖f i‖ ^ 2 := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply, real_inner_self_eq_norm_sq]
  · intro k _ hk
    obtain ⟨j,hj⟩ := not_forall.mp (fun h : ∀ j : Fin 2, i j = k j => hk (funext h).symm)
    have hProd : (∏ j : Fin 2, (1 : Matrix (Fin 4) (Fin 4) ℝ) (i j) (k j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj, Ne.symm hj])
    rw [hProd,zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem sum_ordered_slots (f : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 2 → Fin 4, f (i 0) (i 1)) = ∑ i : Fin 4, ∑ j : Fin 4, f i j := by
  have h := (piFinTwoEquiv (fun _ : Fin 2 => Fin 4)).sum_comp
    (fun z : Fin 4 × Fin 4 => f z.1 z.2)
  simpa only [piFinTwoEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type] using h

universe u

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem end_frame_norm (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (F : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap side p ∉ Set.range (Completion.surfaceMap d)) (ht : 1 < p.2.val) :
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => (F q).toContinuousMultilinearMap) (endPoint S.completion side p hp)‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖F (endPoint S.completion side p hp)
          ![actualProductEndFrame S.completion nu z0 side p hp i,
            actualProductEndFrame S.completion nu z0 side p hp j]‖ ^ 2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := endPoint S.completion side p hp
  let T : CovariantTensor S.bundle 2 := fun r => (F r).toContinuousMultilinearMap
  let b := actualProductEndTangentBasis S.completion nu z0 side p hp S.metricData hS.metric ht
  let v := actualProductEndFrame S.completion nu z0 side p hp
  let A := fun i : Fin 2 → Fin 4 => T q (fun j => b (i j))
  let B := fun i j : Fin 4 => ‖F q ![v i,v j]‖ ^ 2
  have hGram : LinearMap.BilinForm.toMatrix b
      (actualMetricBilinear S.metricData.metric q) = (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    actualProductEndTangentBasis_gram S.completion nu z0 side p hp S.metricData hS.metric ht
  have hNorm := actualWeightedTensor_norm_sq_in_basis AdjointModel S.metricData.metric
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis T q b
  rw [hGram,inv_one] at hNorm
  have hDiag := diagonal_slot_contraction A
  have hFrame (i : Fin 4) : b i = v i :=
    actualProductEndTangentBasis_apply S.completion nu z0 side p hp S.metricData hS.metric ht i
  have hSlots (i : Fin 2 → Fin 4) :
      (fun j : Fin 2 => b (i j)) = ![v (i 0),v (i 1)] := by
    funext j
    fin_cases j
    · exact hFrame (i 0)
    · exact hFrame (i 1)
  have hVals : (∑ i : Fin 2 → Fin 4, ‖A i‖ ^ 2) =
      ∑ i : Fin 2 → Fin 4, B (i 0) (i 1) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w : Fin 2 → TangentSpace (𝓡 4) q => ‖F q w‖ ^ 2) (hSlots i)
  exact hNorm.trans (hDiag.trans (hVals.trans (sum_ordered_slots B)))

#print axioms end_frame_norm

end Knot036.Bands
end
