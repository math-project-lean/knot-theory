import KnotHolonomy.ProofExecution20261113.OriginalOneActualRawReferenceDeterminesEveryChosenPhysicalOneFormOnEachOrdinaryOrBranchedWindow
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues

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
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open private pulled_reference_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
open OriginalOneActualRawReferenceDeterminesEveryChosenPhysicalOneFormOnEachOrdinaryOrBranchedWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings

universe u

theorem the_same_normalization_supplies_actual_fixed_reference_rows_and_every_physical_affine_input_including_the_axis :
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
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
      ∀ (L : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X),
        let K₀ := Metric.closedBall (0 : X) (1/4)
        let Ω := Metric.ball (0 : X) (1/2)
        let B := Metric.closedBall (0 : X) 1
        let G₀ := fun (n : ℕ) (j : Fin 4) (z : X) =>
          t • ∑ l : Fin 4, (L (e j)).ofLp l • A n l (α z)
        0 < t → (∀ z, α z = L (L.symm c + t • z)) → α '' B ⊆ W →
        ∃ M : X ≃L[ℝ] X,
          (∀ z, M z = t • L z) ∧ (∀ z, α z = c + M z) ∧
          let r₀ := fun (j : Fin 4) (z : X) => ∑ l : Fin 4, (M (e j)).ofLp l • r l (α z)
          (∀ j, ContDiffOn ℝ ∞ (r₀ j) Ω) ∧
          ∀ n, ∃ h : H, Phys (x n) h ∧
          ∀ f : Fin 4 → X → V,
            (∀ᵐ z ∂(volume : Measure X).restrict K₀, ∀ j, f j z = G₀ n j z) →
            ∀ᵐ z ∂(volume : Measure X).restrict K₀, ∀ j,
              f j z = read i h (α z) (fun _ => M (e j)) + r₀ j z := by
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
  intro μ g b A₀ D₀ k V X I C χ ctr valid e H Phys read hG x i R A c W hrows
  obtain ⟨hR, hU, r, hr, hlaw, hphysical⟩ :=
    the_same_original_chart_rows_have_one_fixed_smooth_reference_with_its_connection_law_and_all_physical_values
      S hG x i R A hrows
  refine ⟨hR, hU, r, hr, hlaw, ?_⟩
  intro L t α K₀ Ω B G₀ ht hα hs
  let D : X ≃L[ℝ] X :=
    (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv
  let M := L.trans D
  have hM (z : X) : M z = t • L z := rfl
  have hθ (z : X) : α z = c + M z := by
    rw [hα z, map_add, L.apply_symm_apply, map_smul, hM]
  have hΩ : Ω ⊆ B :=
    (Metric.ball_subset_ball (by norm_num : (1 : ℝ)/2 ≤ 1)).trans
      Metric.ball_subset_closedBall
  have hmap : MapsTo (fun z => c + M z) Ω W := by
    intro z hz
    change c + M z ∈ W
    rw [← hθ z]
    exact hs ⟨z, hΩ hz, rfl⟩
  refine ⟨M, hM, hθ, ?_⟩
  intro r₀
  constructor
  · intro j
    have heq : r₀ j = fun z => ∑ l : Fin 4, (M (e j)).ofLp l • r l (c + M z) := by
      funext z
      dsimp only [r₀]
      rw [hθ z]
    rw [heq]
    exact pulled_reference_smooth c R M r hr hmap j
  have hsum (U : X [×1]→L[ℝ] V) (w : X) :
      (∑ l : Fin 4, w.ofLp l • U (fun _ => e l)) = U (fun _ => w) := by
    have hw : (∑ l : Fin 4, w.ofLp l • e l) = w := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        e, S4StereographicMetric.basis] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
    let F := continuousMultilinearCurryFin1 ℝ X V U
    change (∑ l : Fin 4, w.ofLp l • F (e l)) = F w
    have hf := congrArg F hw
    rw [map_sum] at hf
    simpa only [map_smul] using hf
  have hK : K₀ ⊆ B := Metric.closedBall_subset_closedBall (by norm_num)
  intro n
  obtain ⟨h, hH, hA⟩ := hphysical n
  refine ⟨h, hH, ?_⟩
  intro f hf
  filter_upwards [hf, ae_restrict_mem (μ := (volume : Measure X)) measurableSet_closedBall] with z hz hzK
  have hzW : α z ∈ W := hs ⟨z, hK hzK, rfl⟩
  intro j
  have hG₀ : G₀ n j z = ∑ l : Fin 4, (M (e j)).ofLp l • A n l (α z) := by
    dsimp only [G₀]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hl : (M (e j)).ofLp l = t * (L (e j)).ofLp l := by
      rw [hM]
      rfl
    rw [hl, mul_smul]
  rw [hz j, hG₀]
  simp only [hA (α z) hzW, smul_add, Finset.sum_add_distrib]
  rw [hsum (read i h (α z)) (M (e j))]
  exact add_comm _ _

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
