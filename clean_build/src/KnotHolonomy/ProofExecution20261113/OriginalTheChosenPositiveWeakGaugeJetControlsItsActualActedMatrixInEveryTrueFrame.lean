import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest


set_option maxHeartbeats 1080000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 6500000
set_option synthInstance.maxSize 7900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open scoped Matrix Matrix.Norms.Elementwise Classical
open private first_metric_read_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
open private matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame

universe u

private theorem cancel_frame
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (Y d c : Matrix2) (x y r : ASDAdjoint.AdjointModel)
    (hs : Surjective (op Y))
    (he : d + matrixRead r * Y - Y * matrixRead r + matrixRead y * Y = Y * matrixRead x)
    (hc : d + c * Y = Y * matrixRead (x + r)) :
    matrixRead (y + r) = c := by
  have hadd := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  have h : matrixRead (y + r) * Y = c * Y := by
    apply add_left_cancel (a := d)
    rw [hc, hadd x r, mul_add, ← he, hadd y r, add_mul]
    abel
  have hh := congrArg op h
  rw [map_mul, map_mul] at hh
  apply op.injective
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨z, rfl⟩ := hs t
  exact congrArg (fun f : SU2Model →L[ℂ] SU2Model => f z) hh

theorem the_same_first_weak_jet_and_every_actual_physical_input_determine_the_acted_matrix_in_all_frames :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let V := ASDAdjoint.AdjointModel
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) a A
    ∀ (a b : S.Configuration) (u : S.Gauge) (T : ASDWeightedGauge.WeakJets E S.order),
      weakArrow S u a b →
      ASDWeightedGauge.WeakJetRealization E H g μ A₀ S.nativeEnd S.order u.val.1 u.val.2 T →
      (∃ B, Phys b B) ∧
      ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b B →
        ∀ (hm : 0 < S.order), ∀ᵐ p ∂μ,
        ∀ (v : TangentSpace (𝓡 4) p) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
          (Y d c : Matrix2) (x y r : V),
          (∀ s, op Y (F s) = F (u.val.1.map p s)) →
          (∀ s, op (matrixRead x) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
            (A p (fun _ => v)) s)) →
          (∀ s, op (matrixRead y) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
            (B p (fun _ => v)) s)) →
          (∀ s, op (d + matrixRead r * Y - Y * matrixRead r) (F s) =
            F (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ p (fun _ => v)) s)) →
          d + c * Y = Y * matrixRead (x+r) → matrixRead (y+r) = c := by
  intro Knot disk ν omega S G P E J μ g A₀ D₀ k H V op Phys
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel _
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro a b u T hab hT
  obtain ⟨A', B', T', hA', hB', hT', _, he⟩ := hab
  refine ⟨⟨B', hB'⟩, ?_⟩
  intro A B hA hB hm
  let coord (C : ASDAdjoint.CovariantTensor E 1) :=
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) C
  have same {a : S.Configuration} {C C' : ASDAdjoint.CovariantTensor E 1}
      (h : Phys a C) (h' : Phys a C') : ∀ᵐ p ∂μ, C p = C' p := by
    have hc : coord C =ᵐ[μ] coord C' := h.trans h'.symm
    filter_upwards [hc] with p hp
    apply first_metric_read_injective g ASDDomains.coefficientBasis p
    simpa only [coord, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hp
  let i : Fin S.order := ⟨0, hm⟩
  have sameT : ∀ᵐ p ∂μ, T i.succ p = T' i.succ p := by
    filter_upwards [hT.2.2 i, hT'.2.2 i] with p hp hp'
    let read := CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel
      (V := ASDWeightedGauge.EndFiber E) (p := 1) g
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
    have ht : read (T i.succ) p = read (T' i.succ) p := hp.trans hp'.symm
    apply first_metric_read_injective g ASDWeightedGauge.endCoefficientBasis p
    simpa only [read, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using ht
  filter_upwards [same hA hA', same hB hB', sameT, he hm] with p ha hb ht hp
  intro v F Y d c x y r hY hx hy hd hc
  refine cancel_frame op Y d c x y r ?_ ?_ hc
  · intro t
    obtain ⟨s, rfl⟩ := F.surjective t
    obtain ⟨z, rfl⟩ := (u.val.1.map p).surjective s
    exact ⟨F z, hY z⟩
  · apply op.injective
    apply ContinuousLinearMap.ext
    intro t
    obtain ⟨s, rfl⟩ := F.surjective t
    rw [map_add op.toRingEquiv, map_mul op.toRingEquiv (matrixRead y), map_mul op.toRingEquiv Y]
    change op (d + matrixRead r * Y - Y * matrixRead r) (F s) +
      op (matrixRead y) (op Y (F s)) = op Y (op (matrixRead x) (F s))
    rw [hd, hY, hy, hx, hY, ← map_add F, ha, hb]
    have hjet : T ⟨1, by omega⟩ p = T' ⟨1, by omega⟩ p := ht
    rw [hjet, hp v s]

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame
