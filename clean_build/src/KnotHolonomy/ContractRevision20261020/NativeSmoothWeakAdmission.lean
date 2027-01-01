import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests
import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity
import KnotHolonomy.ContractRevision20261020.NativeChristoffelRegularity

/-! The exact native chart formula supplies the ORIGINAL weak derivative
relation. Output local L² is derived from the same input tensor's smooth
coefficients and the actual connection/metric coefficients. This bridge does
not assert that the native chart formula has been proved for arbitrary jets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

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
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The actual derivative-coordinate formula forces local L² of the
actual output tensor, with no output regularity assumption. -/
theorem nativeOutputCoefficient_continuousOn_of_chart_formula {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hformula : ∀ (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
      (z : Model n), z ∈ chartDomain (n := n) F (V := V) q →
        weakPartialCoefficient F g A b a da q i index out z =
          fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i))
    (q : M) (fullIndex : Fin (p + 1) → Fin n) (out : Fin r) :
    ContinuousOn (tensorCoefficient F b da q fullIndex out)
      (chartDomain (n := n) F (V := V) q) := by
  classical
  let index : Fin p → Fin n := fun j => fullIndex j.succ
  let i : Fin n := fullIndex 0
  have hcase : Fin.cases i index = fullIndex := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have hpartial : ContinuousOn
      (fun z => fderiv ℝ (tensorCoefficient F b a q index out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i))
      (chartDomain (n := n) F (V := V) q) :=
    ((nativeSmoothTensorCoefficient_contDiffOn F b a ha q index out).continuousOn_fderiv_of_isOpen
      (nativeWeakChartDomain_isOpen (n := n) F (V := V) q) (by simp)).clm_apply continuousOn_const
  have hconnection : ContinuousOn
      (fun z => ∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z)
      (chartDomain (n := n) F (V := V) q) := by
    apply continuousOn_finsetSum
    intro input hinput
    exact (nativeConnectionCoefficient_continuousOn F A b hA q i out input).mul
      (nativeSmoothTensorCoefficient_contDiffOn F b a ha q index input).continuousOn
  have hchristoffel : ContinuousOn
      (fun z => ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z)
      (chartDomain (n := n) F (V := V) q) := by
    apply continuousOn_finsetSum
    intro slot hslot
    apply continuousOn_finsetSum
    intro j hj
    exact ((nativeChristoffel_continuousOn g q j i (index slot)).mono inter_subset_left).mul
      (nativeSmoothTensorCoefficient_contDiffOn F b a ha q (Function.update index slot j) out).continuousOn
  apply ((hpartial.add hconnection).sub hchristoffel).congr
  intro z hz
  have h := hformula q i index out z hz
  simp only [weakPartialCoefficient, hcase] at h
  change tensorCoefficient F b da q fullIndex out z -
      (∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z) +
      (∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z) =
    fderiv ℝ (tensorCoefficient F b a q index out) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) at h
  change tensorCoefficient F b da q fullIndex out z =
    fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i) +
      (∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z) -
      ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z
  linarith

/-- The literal chart identity gives the literal original weak derivative
relation. Both local integrability fields and the test identity are proved,
with the same actual a, da, native A and metric Christoffel coefficients. -/
theorem nativeWeakDerivative_of_actual_chart_formula {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hformula : ∀ (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
      (z : Model n), z ∈ chartDomain (n := n) F (V := V) q →
        weakPartialCoefficient F g A b a da q i index out z =
          fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i)) :
    WeakCovariantDerivative (n := n) F (V := V) g A b (p := p) a da := by
  refine ⟨nativeSmoothTensorCoefficient_locallyL2 F b a ha, ?_, ?_⟩
  · intro q index out C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _
      ((nativeOutputCoefficient_continuousOn_of_chart_formula F b g A hA a ha da hformula
        q index out).mono hCU)
  · intro q i index out test htest hsupp hsub
    calc
      _ = ∫ z, fderiv ℝ (tensorCoefficient F b a q index out) z
          (EuclideanSpace.basisFun (Fin n) ℝ i) * test z := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        change weakPartialCoefficient F g A b a da q i index out z * test z =
          fderiv ℝ (tensorCoefficient F b a q index out) z
            (EuclideanSpace.basisFun (Fin n) ℝ i) * test z
        by_cases hz : z ∈ chartDomain (n := n) F (V := V) q
        · rw [hformula q i index out z hz]
        · have hnot : z ∉ tsupport test := fun h => hz (hsub h)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
      _ = _ := nativeSmoothTensorCoefficient_test_identity F b a ha q i index out
        test htest hsupp hsub

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
