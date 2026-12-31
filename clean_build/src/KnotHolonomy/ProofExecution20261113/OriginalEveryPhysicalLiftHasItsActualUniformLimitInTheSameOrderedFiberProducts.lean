import KnotHolonomy.ProofExecution20261113.OriginalOrderedFiberProductsReadAllMatrixRecursionsOnTheSameOpenCore
import KnotHolonomy.ProofExecution20261113.OriginalSummableGaugeDefectsProduceUniformlyConvergentActualConnectionRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
set_option maxHeartbeats 57000000
set_option synthInstance.maxHeartbeats 1500000

open OriginalOrderedFiberProductsReadAllMatrixRecursionsOnTheSameOpenCore OriginalSummableGaugeDefectsProduceUniformlyConvergentActualConnectionRows
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxHeartbeats 83000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLiftHasItsActualUniformLimitInTheSameOrderedFiberProducts

universe u

theorem one_sequence_of_actual_fiber_actions_realizes_the_uniformly_aligned_rows_on_every_prescribed_lift :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let X := ASDWeightedGauge.OriginalTotal E
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      let Z := (fun z : X => z.proj) ⁻¹' U
      (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
      (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
      ContinuousOn (fun z : X => (⟨z.proj,g z.proj z.snd⟩ : X)) Z ∧
      ContinuousOn (fun z : X => (⟨z.proj,(g z.proj).symm z.snd⟩ : X)) Z
    let e := S4StereographicMetric.basis
    let row := fun (U : E4 → Matrix2) (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      (U z * matrixRead (F j z) - fderiv ℝ U z (e j)) * star (U z)
    ∀ (U : Set P) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      {ι : Type} (D : ι → Set E4) (A : ι → ℕ → Fin 4 → E4 → V)
      (Y : ι → ℕ → E4 → Matrix2) (δ : ℕ → ℝ)
      (R : ι → E4 → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
      (∀ n, Good U (g n)) → Summable δ → (∀ n, 0 ≤ δ n) →
      (∀ i, IsOpen (D i)) → (∀ i n j, ContinuousOn (A i n j) (D i)) →
      (∀ i n, ContDiffOn ℝ 1 (Y i n) (D i) ∧
        ∀ z ∈ D i, Y i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          (∀ j, ‖fderiv ℝ (Y i n) z (e j) + matrixRead (A i n j z) * Y i n z -
            Y i n z * matrixRead (A i (n+1) j z)‖ ≤ δ n) ∧
          ∀ p B, R i z p B → ∀ v, op (Y i n z) (B v) = B (g n p v)) →
      ∃ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
        (Q : ι → ℕ → E4 → Matrix2) (L : ι → Fin 4 → E4 → Matrix2),
        (∀ p v, f 0 p v = v) ∧ (∀ n p v, f (n+1) p v = f n p (g n p v)) ∧
        (∀ n, Good U (f n)) ∧
        ∀ i, (∀ z, Q i 0 z = 1) ∧ (∀ n z, Q i (n+1) z = Q i n z * Y i n z) ∧
          (∀ n, ContDiffOn ℝ 1 (Q i n) (D i) ∧
            ∀ z ∈ D i, Q i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
              ∀ p B, R i z p B → ∀ v, op (Q i n z) (B v) = B (f n p v)) ∧
          (∀ n j z, z ∈ D i →
            ‖row (Q i n) (A i n) j z - row (Q i (n+1)) (A i (n+1)) j z‖ ≤ 4 * δ n) ∧
          ∀ j, ContinuousOn (L i j) (D i) ∧
            TendstoUniformlyOn (fun n => row (Q i n) (A i n) j) (L i j) atTop (D i) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P X op Good e row U g ι D A Y δ R hg hsum hδ hopen hA hY
  obtain ⟨f, hzero, hstep, hgood, hread⟩ :=
    one_ordered_sequence_of_continuous_fiber_actions_agrees_with_every_compatible_recursion_of_matrix_values
      S U g hg
  have aligned (i : ι) :
      ∃ (Q : ℕ → E4 → Matrix2) (L : Fin 4 → E4 → Matrix2),
        (∀ z, Q 0 z = 1) ∧
        (∀ n z, Q (n+1) z = Q n z * Y i n z) ∧
        (∀ n, ContDiffOn ℝ 1 (Q n) (D i) ∧
          ∀ z ∈ D i, Q n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ n j z, z ∈ D i →
          ‖row (Q n) (A i n) j z - row (Q (n+1)) (A i (n+1)) j z‖ ≤ 4 * δ n) ∧
        ∀ j, ContinuousOn (L j) (D i) ∧
          TendstoUniformlyOn (fun n => row (Q n) (A i n) j) (L j) atTop (D i) := by
    refine the_ordered_products_of_the_same_successive_gauge_comparisons_align_every_connection_row_uniformly
      (D i) (A i) (Y i) δ (hopen i) hsum hδ (hA i) ?_
    intro n
    refine ⟨(hY i n).1, ?_⟩
    intro z hz
    obtain ⟨hsu, herr, _⟩ := (hY i n).2 z hz
    exact ⟨hsu, herr⟩
  choose Q L hQL using aligned
  refine ⟨f, Q, L, hzero, hstep, hgood, ?_⟩
  intro i
  obtain ⟨hQzero, hQstep, hQ, hdiff, hlimit⟩ := hQL i
  refine ⟨hQzero, hQstep, ?_, hdiff, hlimit⟩
  intro n
  refine ⟨(hQ n).1, ?_⟩
  intro z hz
  refine ⟨(hQ n).2 z hz, ?_⟩
  intro p B hR
  exact hread p B (fun k => Y i k z) (fun k => Q i k z)
    (hQzero z) (fun k => hQstep k z)
    (fun k => ((hY i k).2 z hz).2.2 p B hR) n

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLiftHasItsActualUniformLimitInTheSameOrderedFiberProducts
