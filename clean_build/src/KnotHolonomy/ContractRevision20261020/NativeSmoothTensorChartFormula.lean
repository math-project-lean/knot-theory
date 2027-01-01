import KnotHolonomy.ContractRevision20261020.NativeConnectionCoefficientSmoothness
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests

/-! The exact native chart derivative formula propagates actual original
tensor smoothness. Output tensor regularity is proved by its genuine scalar
coefficients and reconstructed in the same original bundle frame. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold Filter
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
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The scalar coefficients of the SAME original tensor characterize its
original SmoothTensor predicate, by the actual finite frame expansion. -/
theorem nativeSmoothTensor_iff_scalarCoefficients {p : ℕ}
    (a : Tensor (n := n) (V := V) p) :
    SmoothTensor F a ↔ ∀ (q : M) (index : Fin p → Fin n) (out : Fin r),
      ContDiffOn ℝ ∞ (tensorCoefficient F b a q index out)
        (chartDomain (n := n) F (V := V) q) := by
  constructor
  · exact fun ha => nativeSmoothTensorCoefficient_contDiffOn F b a ha
  · intro ha q index
    have h : ContDiffOn ℝ ∞
        (fun z => ∑ out : Fin r, tensorCoefficient F b a q index out z • b out)
        (chartDomain (n := n) F (V := V) q) := by
      apply ContDiffOn.sum
      intro out hout
      exact (ha q index out).smul contDiffOn_const
    apply h.congr
    intro z hz
    exact (b.sum_repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm z,
        a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j))⟩).2).symm

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The actual chart derivative identity forces C∞ regularity of the
same actual output tensor. No output smoothness or local-L² premise is used. -/
theorem nativeSmoothTensor_of_actual_chart_formula {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hformula : ∀ (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
      (z : Model n), z ∈ chartDomain (n := n) F (V := V) q →
        weakPartialCoefficient F g A b a da q i index out z =
          fderiv ℝ (tensorCoefficient F b a q index out) z
            (EuclideanSpace.basisFun (Fin n) ℝ i)) :
    SmoothTensor F da := by
  classical
  apply (nativeSmoothTensor_iff_scalarCoefficients F b da).mpr
  intro q fullIndex out
  let index : Fin p → Fin n := fun j => fullIndex j.succ
  let i : Fin n := fullIndex 0
  have hcase : Fin.cases i index = fullIndex := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have hpartial : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (tensorCoefficient F b a q index out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i))
      (chartDomain (n := n) F (V := V) q) :=
    ((nativeSmoothTensorCoefficient_contDiffOn F b a ha q index out).fderiv_of_isOpen
      (nativeWeakChartDomain_isOpen (n := n) F (V := V) q) (by simp)).clm_apply contDiffOn_const
  have hconnection : ContDiffOn ℝ ∞
      (fun z => ∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z)
      (chartDomain (n := n) F (V := V) q) := by
    apply ContDiffOn.sum
    intro input hinput
    exact (nativeConnectionCoefficient_contDiffOn F A b hA q i out input).mul
      (nativeSmoothTensorCoefficient_contDiffOn F b a ha q index input)
  have hchristoffel : ContDiffOn ℝ ∞
      (fun z => ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z)
      (chartDomain (n := n) F (V := V) q) := by
    apply ContDiffOn.sum
    intro slot hslot
    apply ContDiffOn.sum
    intro j hj
    exact ((nativeChristoffel_contDiffOn g q j i (index slot)).mono inter_subset_left).mul
      (nativeSmoothTensorCoefficient_contDiffOn F b a ha q (Function.update index slot j) out)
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

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
