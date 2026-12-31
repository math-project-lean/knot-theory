import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueOrdinaryAndCoverTangentsRepresentAllOneFormsInTheSameActingFrame
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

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
open scoped Matrix Matrix.Norms.Elementwise
open OriginalTheTrueOrdinaryAndCoverTangentsRepresentAllOneFormsInTheSameActingFrame OriginalOrdinaryLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate OriginalFullAxisLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwiseGaugeDerivativeAndTheTrueLiftActionGiveEveryNativePhysicalCompactEstimate

universe u

theorem the_literal_first_gauge_derivative_and_one_matrix_action_suffice_for_all_physical_slots_on_both_kinds_of_compact_patch :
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
    let M := Completion.Ambient disk
    let k := S.order - 1
    let e := S4StereographicMetric.basis
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) x h
    S.GeometryConditions → 0 < ν →
      ∀ (γ : ℕ → ASDWeightedGauge.ContinuousGauge E) (T : ℕ → ASDWeightedGauge.WeakJets E S.order)
        (u : ℕ → S.Configuration) (B : ℕ → H)
        (a : ℕ → S.Configuration) (hm : 0 < S.order),
        (∀ n, Phys (u n) (B n)) →
        (∀ n (A : H), Phys (a n) A →
          ∀ᵐ p ∂μ,
        ∀ (v : TangentSpace (𝓡 4) p) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
          (Y d c : Matrix2) (x y r : V),
          (∀ s, op Y (F s) = F ((γ n).map p s)) →
          (∀ s, op (matrixRead x) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
            (A p (fun _ => v)) s)) →
          (∀ s, op (matrixRead y) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
            (B n p (fun _ => v)) s)) →
          (∀ s, op (d + matrixRead r * Y - Y * matrixRead r) (F s) =
            F (ASDAdjoint.FrobeniusEnd.toEnd _ (T n ⟨1,by omega⟩ p (fun _ => v)) s)) →
          d + c * Y = Y * matrixRead (x+r) → matrixRead (y+r) = c) →
        ∀ (i : I) (R : ℝ) (α : X ≃ₜ X) (L : X ≃L[ℝ] X)
          (Z : Set M) (O : Set X),
          let b₀ := ctr i
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          let U := (Subtype.val : P → M) ⁻¹' Z
          0 < R → Metric.closedBall b₀ R ⊆ valid i →
          (∀ s, i = .inr s → ASDGeometry.normalProjection b₀ = 0) →
          IsCompact Z → IsCompact Y₀ → (proj i ∘ α) '' Y₀ = Z → Y₀ ⊆ O →
          IsOpen O → O ⊆ Metric.ball (0 : X) (1/4) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R →
          (∀ z, α z = b₀ + L z) →
          ∀ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2)
            (r : Fin 4 → X → V) (f : ℕ → Fin 4 → X → V),
            (∀ n, ∃ h : H, Phys (a n) h ∧ ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
              f n j z = read i h (α z) (fun _ => L (e j)) + r j z) →
            (∀ z ∈ O, ∀ j, StrongReadAt k z (c j)) → (∀ j, ContDiffOn ℝ ∞ (r j) O) →
            (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (e j) + c j n z * Y n z =
              Y n z * matrixRead (f n j z)) →
            (∀ᵐ z ∂(volume : Measure X).restrict O,
              ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) →
            (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, op (Y n z) (F s) = F ((γ n).map p s)) →
            (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
              Via i (α z) (L (e j)) (fun p v =>
                ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ s,
                  op (fderiv ℝ (Y n) z (e j) + matrixRead (r j z) * Y n z -
                    Y n z * matrixRead (r j z)) (F s) =
                      F (ASDAdjoint.FrobeniusEnd.toEnd _ (T n ⟨1,by omega⟩ p (fun _ => v)) s))) →
            ∀ j : Fin (k+1),
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
                eLpNorm (fun p => (u m).val j p - (u n).val j p) 2 (μ.restrict U) < ENNReal.ofReal ε := by
  intro Knot disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ V X I C χ ctr valid H read op Tr proj obs Frame Tan Via M k e valid₀ Phys
    hg hν γ T u B a hm hu hact i R α L Z O b₀ Y₀ U hR hvalid hnormal hZ hY himage
    hsub hopen hsmall hball hα Y c r f hf hc hr heq hframe hmap hder
  have hone : O ⊆ Metric.ball (0 : X) 1 :=
    hsmall.trans (Metric.ball_subset_ball (by norm_num))
  have hclosed : O ⊆ Metric.closedBall (0 : X) 1 :=
    hone.trans Metric.ball_subset_closedBall
  have him : α '' O ⊆ Metric.ball b₀ R := (Set.image_mono hclosed).trans hball
  have ha : (fun z : X => ctr i + L z) = (α : X → X) :=
    funext fun z => (hα z).symm
  have hball' : (fun z : X => ctr i + L z) '' Metric.closedBall (0 : X) 1 ⊆
      Metric.ball b₀ R := by
    rw [ha]
    exact hball
  have hmatrix : ∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
      matrixRead (read i (B n) (α z) (fun _ => L (EuclideanSpace.single j (1 : ℝ))) +
        r j z) = c j n z := by
    intro n
    obtain ⟨h, hh, hread⟩ := hf n
    have hlift :=
      the_real_lifted_point_and_its_actual_tangent_simultaneously_read_every_native_one_form_in_every_frame
        S hg i R L O hR hvalid hnormal hball' hclosed _ (hact n h hh)
    filter_upwards [hlift, hframe, hder n, hread, ae_restrict_mem hopen.measurableSet]
      with z hz hF hd hx hzO
    obtain ⟨p, hp, hQ, ht⟩ := hz
    rw [← hα z] at hp ht
    obtain ⟨q, hq, F, hFq⟩ := hF
    have hqp : q = p := Subtype.ext (hq.symm.trans hp)
    subst q
    intro j
    have hej : e j = EuclideanSpace.single j (1 : ℝ) :=
      rfl
    rw [← hej]
    obtain ⟨v, hv, hrep⟩ := ht (L (e j))
    have hdv := hv (fun p' v' =>
        ∀ F' : E.Fiber p' ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p' F' → ∀ s,
          op (fderiv ℝ (Y n) z (e j) + matrixRead (r j z) * Y n z -
            Y n z * matrixRead (r j z)) (F' s) =
              F' (ASDAdjoint.FrobeniusEnd.toEnd _ (T n ⟨1,by omega⟩ p' (fun _ => v')) s))
      (hd j) F hFq
    refine hQ v F (Y n z) (fderiv ℝ (Y n) z (e j)) (c j n z)
      (read i h (α z) (fun _ => L (e j))) (read i (B n) (α z) (fun _ => L (e j))) (r j z)
      (hmap n z hzO p hp F hFq) (hrep F hFq h) (hrep F hFq (B n)) hdv ?_
    rw [← hx j]
    exact heq n z hzO j
  cases i with
  | inl p =>
    exact the_actual_ordinary_acted_connection_has_all_unweighted_native_slots_cauchy_over_the_same_compact_patch
      S hg p R α L Z O hvalid hZ hY himage hsub hopen hone him hα u B c r hu hc hr hmatrix
  | inr s =>
    exact the_actual_branched_acted_connection_has_all_unweighted_native_slots_cauchy_over_the_same_compact_patch
      S hg hν s b₀ R α L Z O (hnormal s rfl) hR hvalid hZ hY himage hsub hopen hone him hα
      u B c r hu hc hr hmatrix

end KnotHolonomy.ProofExecution20261113.OriginalPointwiseGaugeDerivativeAndTheTrueLiftActionGiveEveryNativePhysicalCompactEstimate
