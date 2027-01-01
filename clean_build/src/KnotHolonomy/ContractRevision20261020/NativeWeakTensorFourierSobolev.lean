import KnotHolonomy.ContractRevision20261020.NativeLocalFourierDerivativeGain
import KnotHolonomy.ContractRevision20261020.NativeConnectionCoefficientSmoothness
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness

/-! Actual original weak covariant derivatives supply local Fourier
Sobolev regularity. The ordinary partial is expanded using the literal
connection coefficients, literal Christoffel symbols and SAME a/da. No
scalar derivative or new tensor representative is supplied independently. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

/-- The literal ordinary corrected partial retains the indicated local
Fourier order whenever all entries of the SAME two native tensors have it. -/
theorem nativeWeakPartial_localFourierSobolev {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (da : Tensor (n := n) (V := V) (p+1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (fullIndex : Fin (p+1) → Fin n) (hfull : fullIndex = Fin.cases i index)
    (s : ℝ)
    (ha : ∀ (idx : Fin p → Fin n) (l : Fin r),
      nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b a q idx l) s)
    (hda : ∀ (idx : Fin (p+1) → Fin n) (l : Fin r),
      nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b da q idx l) s) :
    nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
      (weakPartialCoefficient F g A b a da q i index out) s := by
  let U := chartDomain (n := n) F (V := V) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := n) F (V := V) q
  have hconn (l : Fin r) : nativeLocalFourierSobolev U
      (fun z => connectionCoefficient F A b q i out l z*tensorCoefficient F b a q index l z) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU (ha index l)
      (nativeConnectionCoefficient_contDiffOn F A b hA q i out l)
  have hchrist (slot : Fin p) (j : Fin n) : nativeLocalFourierSobolev U
      (fun z => christoffel g q z j i (index slot)*
        tensorCoefficient F b a q (Function.update index slot j) out z) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU (ha (Function.update index slot j) out)
      ((nativeChristoffel_contDiffOn g q j i (index slot)).mono inter_subset_left)
  have hsumconn := nativeLocalFourierSobolev_finsetSum Finset.univ U s
    (fun l z => connectionCoefficient F A b q i out l z*tensorCoefficient F b a q index l z) hconn
  have hsumchrist := nativeLocalFourierSobolev_finsetSum Finset.univ U s
    (fun slot z => ∑ j : Fin n, christoffel g q z j i (index slot)*
      tensorCoefficient F b a q (Function.update index slot j) out z)
    (fun slot => nativeLocalFourierSobolev_finsetSum Finset.univ U s
      (fun j z => christoffel g q z j i (index slot)*
        tensorCoefficient F b a q (Function.update index slot j) out z) (hchrist slot))
  have hexact : weakPartialCoefficient F g A b a da q i index out =
      ((tensorCoefficient F b da q fullIndex out) -
        (fun z => ∑ l : Fin r, connectionCoefficient F A b q i out l z*
          tensorCoefficient F b a q index l z)) +
        (fun z => ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot)*
          tensorCoefficient F b a q (Function.update index slot j) out z) := by
    funext z
    simp only [weakPartialCoefficient,Pi.add_apply,Pi.sub_apply]
    rw [← hfull]
  rw [hexact]
  exact nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hda fullIndex out) hsumconn) hsumchrist

/-- A genuine original weak covariant derivative gains one full local
Fourier order for a from the same-order coefficients of a and da. -/
theorem nativeWeakTensor_localFourier_gain {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (da : Tensor (n := n) (V := V) (p+1))
    (hweak : WeakCovariantDerivative F g A b a da)
    (q : M) (s : ℝ)
    (ha : ∀ (idx : Fin p → Fin n) (l : Fin r),
      nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b a q idx l) s)
    (hda : ∀ (idx : Fin (p+1) → Fin n) (l : Fin r),
      nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b da q idx l) s) :
    ∀ (idx : Fin p → Fin n) (l : Fin r),
      nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b a q idx l) (s+1) := by
  intro idx l
  apply nativeLocalFourierSobolev_gain_of_weakPartials
    (chartDomain (n := n) F (V := V) q) (tensorCoefficient F b a q idx l)
    (fun i => weakPartialCoefficient F g A b a da q i idx l) s (ha idx l)
  · intro i
    exact nativeWeakPartial_localFourierSobolev F b g A hA a da q i idx l
      (Fin.cases i idx) rfl s ha hda
  · intro i
    exact hweak.2.2 q i idx l

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
