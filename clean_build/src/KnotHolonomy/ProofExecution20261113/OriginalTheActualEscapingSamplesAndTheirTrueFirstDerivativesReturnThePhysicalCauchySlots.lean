import KnotHolonomy.ProofExecution20261113.OriginalPointwiseGaugeDerivativeAndTheTrueLiftActionGiveEveryNativePhysicalCompactEstimate
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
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
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalPointwiseGaugeDerivativeAndTheTrueLiftActionGiveEveryNativePhysicalCompactEstimate OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots

universe u

theorem the_actual_samples_in_one_extracted_lift_need_only_the_literal_covariant_first_row_for_every_native_slot :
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
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    S.GeometryConditions → 0 < ν → S.order = 4 →
      ∀ (γ : ℕ → ASDWeightedGauge.ContinuousGauge E) (T : ℕ → ASDWeightedGauge.WeakJets E S.order)
        (u : ℕ → S.Configuration) (B : ℕ → H)
        (x : ℕ → S.Configuration) (ψ : ℕ → ℕ) (hm : 0 < S.order),
        (∀ n, Phys (u n) (B n)) →
        (∀ n (A : H), Phys (x (ψ n)) A →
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
        ∀ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
          (Z : Set M) (O : Set X),
          let b₀ := ctr i
          let W := Metric.ball b₀ R
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          let U := (Subtype.val : P → M) ⁻¹' Z
          SameOriginalChartRows S x i R A →
          (∀ s, i = .inr s → ASDGeometry.normalProjection b₀ = 0) →
          IsCompact Z → IsCompact Y₀ → (proj i ∘ α) '' Y₀ = Z → Y₀ ⊆ O →
          IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
          0 < t → (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ W →
          ∀ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
            (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
              f n j z = t • ∑ l : Fin 4, (L₀ (e j)).ofLp l • A (ψ n) l (α z)) →
            (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) →
            (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (e j) + c j n z * Y n z =
              Y n z * matrixRead (f n j z)) →
            (∀ᵐ z ∂(volume : Measure X).restrict O,
              ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) →
            (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, op (Y n z) (F s) = F ((γ n).map p s)) →
            (∀ r₁ : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r₁ j) W) →
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r₁ j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection b₀ = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r₁ j z) = Y z (e j)) i →
              let r := fun (j : Fin 4) (z : X) =>
                ∑ l : Fin 4, (t • L₀ (e j)).ofLp l • r₁ l (α z)
            ∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
              Via i (α z) (t • L₀ (e j)) (fun p v =>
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
  intro μ V X I C χ ctr valid H op Tr proj obs Frame Tan Via M k e valid₀ Phys b A₀ D₀
    hg hν horder γ T u B x ψ hm hu hact i R A L₀ t α Z O b₀ W Y₀ U
    hrows hnormal hZ hY himage hsub hopen hsmall ht hα hball Y c f hf hc heq hframe hmap hder
  obtain ⟨hR, hvalid, r₁, hr₁, hlaw, hnormalize⟩ :=
    the_same_normalization_supplies_actual_fixed_reference_rows_and_every_physical_affine_input_including_the_axis
      S hg x i R A hrows
  obtain ⟨M₁, hM, ha, hr, hinput⟩ := hnormalize L₀ t α ht hα hball
  let r := fun (j : Fin 4) (z : X) =>
    ∑ l : Fin 4, (M₁ (e j)).ofLp l • r₁ l (α z)
  have hquarter : O ⊆ Metric.ball (0 : X) (1/4) :=
    hsmall.trans (Metric.ball_subset_ball (by norm_num))
  have hclosed : O ⊆ Metric.closedBall (0 : X) (1/4) :=
    hquarter.trans Metric.ball_subset_closedBall
  have hhalf : O ⊆ Metric.ball (0 : X) (1/2) :=
    hquarter.trans (Metric.ball_subset_ball (by norm_num))
  have hk : k = 3 := by
    change S.order - 1 = 3
    rw [horder]
  have hstrong : ∀ z ∈ O, ∀ j, StrongReadAt k z (c j) := by
    rw [hk]
    exact hc
  refine the_literal_first_gauge_derivative_and_one_matrix_action_suffice_for_all_physical_slots_on_both_kinds_of_compact_patch
    S hg hν γ T u B (x ∘ ψ) hm hu hact i R α M₁ Z O hR hvalid hnormal hZ hY himage
    hsub hopen hquarter hball ha Y c r f ?_ hstrong (fun j => (hr j).mono hhalf) heq
    hframe hmap ?_
  · intro n
    obtain ⟨h, hh, hread⟩ := hinput (ψ n)
    exact ⟨h, hh, ae_mono (Measure.restrict_mono hclosed le_rfl) (hread (f n) (hf n))⟩
  · intro n
    filter_upwards [hder r₁ hr₁ hlaw n] with z hz
    intro j
    have hrj : r j z = ∑ l : Fin 4, (t • L₀ (e j)).ofLp l • r₁ l (α z) := by
      unfold r
      rw [hM]
    rw [hrj, hM]
    exact hz j

end KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots
