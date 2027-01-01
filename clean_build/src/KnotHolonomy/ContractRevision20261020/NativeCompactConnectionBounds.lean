import KnotHolonomy.ContractRevision20261020.NativeConnectionCoefficientSmoothness
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness

/-! Uniform compact bounds for every coefficient of the SAME native
connection and the SAME metric Christoffel formula. Constants are selected
before any tensor argument and before any coordinate index. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

theorem nativeCompactFiniteFamily_abs_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (U C : Set (Model n)) (hC : IsCompact C) (hsub : C ⊆ U)
    (f : ι → Model n → ℝ) (hf : ∀ i, ContinuousOn (f i) U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ i, |f i z| ≤ B := by
  classical
  let total : Model n → ℝ := fun z => ∑ i : ι, |f i z|
  have htotal : ContinuousOn total C := by
    apply continuousOn_finsetSum
    intro i hi
    exact ((hf i).abs).mono hsub
  have hnonneg (z : Model n) : 0 ≤ total z :=
    Finset.sum_nonneg (fun i hi => abs_nonneg _)
  have hentry (z : Model n) (i : ι) : |f i z| ≤ total z :=
    Finset.single_le_sum (fun j hj => abs_nonneg (f j z)) (Finset.mem_univ i)
  by_cases hn : C.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hC.exists_isMaxOn hn htotal
    exact ⟨total z₀, hnonneg z₀, fun z hz i => (hentry z i).trans (hmax hz)⟩
  · exact ⟨0, le_rfl, fun z hz => (hn ⟨z, hz⟩).elim⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem nativeConnectionCoefficient_uniformCompact_bound
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (q : M) (C : Set (Model n)) (hC : IsCompact C)
    (hsub : C ⊆ chartDomain (n := n) F (V := V) q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ (i : Fin n) (out input : Fin r),
      |connectionCoefficient F A b q i out input z| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := nativeCompactFiniteFamily_abs_bound
    (chartDomain (n := n) F (V := V) q) C hC hsub
    (fun entry : Fin n × Fin r × Fin r =>
      connectionCoefficient F A b q entry.1 entry.2.1 entry.2.2)
    (fun entry => (nativeConnectionCoefficient_contDiffOn F A b hA q
      entry.1 entry.2.1 entry.2.2).continuousOn)
  exact ⟨B, hB, fun z hz i out input => hbound z hz (i, out, input)⟩

theorem nativeChristoffel_uniformCompact_bound
    (g : SmoothMetric (n := n) M) (q : M) (C : Set (Model n)) (hC : IsCompact C)
    (hsub : C ⊆ (extChartAt (𝓡 n) q).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ (out i j : Fin n),
      |christoffel g q z out i j| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := nativeCompactFiniteFamily_abs_bound
    (extChartAt (𝓡 n) q).target C hC hsub
    (fun entry : Fin n × Fin n × Fin n => fun z =>
      christoffel g q z entry.1 entry.2.1 entry.2.2)
    (fun entry => (nativeChristoffel_contDiffOn g q entry.1 entry.2.1 entry.2.2).continuousOn)
  exact ⟨B, hB, fun z hz out i j => hbound z hz (out, i, j)⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
