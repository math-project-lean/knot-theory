import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart
import KnotHolonomy.ContractRevision20261020.NativeFiniteCovariantBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightFixedChartBounds

/-! The local coordinate derivative estimate on the SAME actual tensor
and its actual native covariant tensor. Separating this generic bundle
calculation keeps the finite algebra independent of elaboration of the
concrete adjoint-fiber subtype. The adjoint wrapper discharges the exact
chart isometry premise using the original unitary frames. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (A : CovariantDerivative (𝓡 n) F V)

theorem nativeTensor_partial_uniformCompact_bound
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (q : M) (p : ℕ) (C : Set (Model n)) (hC : IsCompact C)
    (hsub : C ⊆ chartDomain (n := n) F (V := V) q)
    (hIso : ∀ z (hz : z ∈ chartDomain (n := n) F (V := V) q)
      (v : V ((extChartAt (𝓡 n) q).symm z)),
      ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2 v‖ = ‖v‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Tensor (n := n) (V := V) p)
      (ha : SmoothTensor F a) (i : Fin n) (index : Fin p → Fin n)
      (out : Fin r) (z : Model n), z ∈ C →
      |fderiv ℝ (tensorCoefficient F b a q index out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤
      B * (‖weightedTensor F g b (fun _ => 1) a ((extChartAt (𝓡 n) q).symm z)‖ +
        ‖weightedTensor F g b (fun _ => 1) (nativeCovariantTensor F g A a ha)
          ((extChartAt (𝓡 n) q).symm z)‖) := by
  letI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  obtain ⟨B0, hB0, hcoef0⟩ := NativeMetricCoordinates.actualTensorCoefficient_compact_bound
    g b q p C hC hsub hIso
  obtain ⟨B1, hB1, hcoef1⟩ := NativeMetricCoordinates.actualTensorCoefficient_compact_bound
    g b q (p + 1) C hC hsub hIso
  obtain ⟨Bc, hBc, hconn⟩ := nativeConnectionCoefficient_uniformCompact_bound
    F A b hA q C hC hsub
  obtain ⟨Bg, hBg, hchrist⟩ := nativeChristoffel_uniformCompact_bound g q C hC
    (fun z hz => (hsub hz).1)
  let B : ℝ := B1 + (r : ℝ) * Bc * B0 + (p : ℝ) * (n : ℝ) * Bg * B0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro a ha i index out z hz
  let x : M := (extChartAt (𝓡 n) q).symm z
  let da : Tensor (n := n) (V := V) (p + 1) := nativeCovariantTensor F g A a ha
  let N0 : ℝ := ‖weightedTensor F g b (fun _ => 1) a x‖
  let N1 : ℝ := ‖weightedTensor F g b (fun _ => 1) da x‖
  have hformula :
      fderiv ℝ (tensorCoefficient F b a q index out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      tensorCoefficient F b da q (Fin.cases i index) out z -
        (∑ input : Fin r, connectionCoefficient F A b q i out input z *
          tensorCoefficient F b a q index input z) +
        ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
          tensorCoefficient F b a q (Function.update index slot j) out z := by
    simpa only [weakPartialCoefficient] using
      (nativeCovariantTensor_weakPartial_formula F b g A a ha q i index out z (hsub hz)).symm
  generalize hfull : (Fin.cases i index : Fin (p + 1) → Fin n) = fullIndex at hformula
  have houtput : |tensorCoefficient F b da q fullIndex out z| ≤ B1 * N1 :=
    hcoef1 z hz da fullIndex out
  have hconnection : ∀ input : Fin r, |connectionCoefficient F A b q i out input z| ≤ Bc :=
    fun input => hconn z hz i out input
  have hcoefficient : ∀ input : Fin r, |tensorCoefficient F b a q index input z| ≤ B0 * N0 :=
    fun input => hcoef0 z hz a index input
  have hchristoffel : ∀ (slot : Fin p) (j : Fin n), |christoffel g q z j i (index slot)| ≤ Bg :=
    fun slot j => hchrist z hz j i (index slot)
  have hupdated : ∀ (slot : Fin p) (j : Fin n),
      |tensorCoefficient F b a q (Function.update index slot j) out z| ≤ B0 * N0 :=
    fun slot j => hcoef0 z hz a (Function.update index slot j) out
  exact nativeFiniteCovariantBound (p := p) (n := n) (r := r) B0 B1 Bc Bg N0 N1
    hB0 hB1 hBc hBg (norm_nonneg _) (norm_nonneg _)
    (fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i))
    (tensorCoefficient F b da q fullIndex out z)
    (fun input => connectionCoefficient F A b q i out input z)
    (fun input => tensorCoefficient F b a q index input z)
    (fun slot j => christoffel g q z j i (index slot))
    (fun slot j => tensorCoefficient F b a q (Function.update index slot j) out z)
    hformula houtput hconnection hcoefficient hchristoffel hupdated

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
