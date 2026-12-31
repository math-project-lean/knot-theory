import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

open OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open private matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueOrdinaryAndCoverTangentsRepresentAllOneFormsInTheSameActingFrame

universe u

theorem the_real_lifted_point_and_its_actual_tangent_simultaneously_read_every_native_one_form_in_every_frame :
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
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let H := ASDAdjoint.CovariantTensor E 1
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : X) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    S.GeometryConditions →
    ∀ (i : I) (R : ℝ) (L : X ≃L[ℝ] X) (O : Set X),
      let c := ctr i
      let α := fun z => c + L z
      let W := Metric.closedBall (0 : X) 1
      0 < R → Metric.closedBall c R ⊆ valid i →
      (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
      α '' W ⊆ Metric.ball c R → O ⊆ W →
      ∀ Q : P → Prop, (∀ᵐ p ∂μ, Q p) →
        ∀ᵐ z ∂(volume : Measure X).restrict O,
          ∃ p : P, proj i (α z) = p.val ∧ Q p ∧
            ∀ w : X, ∃ v : Tan p,
              (∀ R₀ : ∀ a : P, Tan a → Prop, Via i (α z) w R₀ → R₀ p v) ∧
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ (h : H) (s : E.Fiber p),
                op (matrixRead (read i h (α z) (fun _ => w))) (F s) =
                  F (ASDAdjoint.AdjointFiber.toEnd _ (h p (fun _ => v)) s) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel _
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro μ V X I C χ ctr valid H read op Tr proj obs Frame Tan Via hg
  have act (i : I) (y : X) (p : P) (w : X) (v : Tan p)
      (hr : ∀ (h : H) (γ : ASDAdjoint.Section E), γ p = h p (fun _ => v) →
        read i h y (fun _ => w) = obs i γ y)
      (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (hf : Frame i y p F) (h : H) (s : E.Fiber p) :
      op (matrixRead (read i h y (fun _ => w))) (F s) =
        F (ASDAdjoint.AdjointFiber.toEnd _ (h p (fun _ => v)) s) := by
    let γ : ASDAdjoint.Section E := Function.update (fun q : P => (0 : ASDAdjoint.Fiber E q))
      p (h p (fun _ => v))
    have hγ : γ p = h p (fun _ => v) := Function.update_self _ _ _
    have he : op (matrixRead (obs i γ y)) = ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) :=
      matrixOperator_read _
    rw [hr h γ hγ, he, hf γ s, hγ]
  intro i
  cases i with
  | inl a =>
    intro R L O c α W hR ht hn hi ho Q hQ
    have ht' : Metric.closedBall (χ a a) R ⊆ (χ a).target := fun z hz => (ht hz).1
    have hbase := (every_actual_physical_full_measure_property_holds_on_both_normalized_lifts_with_the_literal_full_cover_points
      S hg Q hQ).1 a R L O ht' hi ho
    filter_upwards [hbase] with z hz
    let p := (χ a).symm (α z)
    refine ⟨p, rfl, hz, ?_⟩
    intro w
    let v := (trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ p w
    refine ⟨v, fun _ hv => hv, act (.inl a) (α z) p w v ?_⟩
    intro h γ hγ
    change (Tr a).continuousLinearMapAt ℝ p (h p (fun _ => v)) =
      (Tr a).continuousLinearMapAt ℝ p (γ p)
    rw [hγ]
  | inr t =>
    intro R L O c α W hR ht hn hi ho Q hQ
    have hbase := (every_actual_physical_full_measure_property_holds_on_both_normalized_lifts_with_the_literal_full_cover_points
      S hg Q hQ).2 t c R L O (hn t rfl) hR ht hi ho
    filter_upwards [hbase] with z hz
    obtain ⟨hy, hq⟩ := hz
    let u : ASDAdjoint.OffAxisSource (G := G) ν (C t).chart := ⟨α z,hy⟩
    let p := ASDAdjoint.coverPoint ν (C t).chart u
    refine ⟨p, rfl, hq, ?_⟩
    intro w
    let v := ASDAdjoint.coverTangent ν (C t).chart u w
    refine ⟨v, fun _ hv => hv hy, act (.inr t) (α z) p w v ?_⟩
    intro h γ hγ
    calc
      _ = (C t).fiberIsometry u (h p (fun _ => v)) :=
        original_actual_off_axis_cover_tensor_full_value E J (C t) 1 h u (fun _ => w)
      _ = (C t).fiberIsometry u (γ p) := by rw [hγ]
      _ = obs (.inr t) γ (α z) := by
        change _ = if h : α z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C t).chart then
          (C t).fiberIsometry ⟨α z,h⟩ (γ (ASDAdjoint.coverPoint ν (C t).chart ⟨α z,h⟩)) else 0
        rw [dite_eq_left hy]

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueOrdinaryAndCoverTangentsRepresentAllOneFormsInTheSameActingFrame
