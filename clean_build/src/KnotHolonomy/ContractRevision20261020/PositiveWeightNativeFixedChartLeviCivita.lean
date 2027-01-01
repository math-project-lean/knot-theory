import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeviCivitaRegularity
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFixedChartBracket
import KnotHolonomy.ContractRevision20261020.NativeScalarChartDifferential

/-!
The original varying-chart Levi-Civita formula, evaluated on the SAME actual
fixed-chart coordinate fields, has exactly the original Christoffel
coefficients of that fixed chart. This is derived through intrinsic Koszul,
actual chart differentiation and the original inverse metric, and is the
coordinate identity required by the literal weak covariant derivative.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : SmoothMetric (n := n) M)

/-- Differentiating the actual metric pairing of the fixed chart fields
is exactly the corresponding derivative of the original metric coefficient. -/
theorem nativeMetricPair_fixedChartFields_directional (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j k : Fin n) :
    mvfderiv (𝓡 n)
      (fun x => g.tensor x (nativeFixedChartField a j x) (nativeFixedChartField a k x))
      ((extChartAt (𝓡 n) a).symm z)
      (nativeFixedChartField a i ((extChartAt (𝓡 n) a).symm z)) =
    fderiv ℝ (fun w => chartMetric g a w j k) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let q := (extChartAt (𝓡 n) a).symm z
  let f : M → ℝ := fun x =>
    g.tensor x (nativeFixedChartField a j x) (nativeFixedChartField a k x)
  have hq : q ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet := by
    simpa only [q, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  have hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f q :=
    (nativeMetricPair_contMDiffAt g (nativeFixedChartField a j) (nativeFixedChartField a k)
      q (nativeFixedChartField_contMDiffAt a j q hq)
      (nativeFixedChartField_contMDiffAt a k q hq)).mdifferentiableAt (by simp)
  have he : (fun w => f ((extChartAt (𝓡 n) a).symm w)) =ᶠ[𝓝 z]
      (fun w => chartMetric g a w j k) := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with w hw
    change g.tensor ((extChartAt (𝓡 n) a).symm w)
        (nativeFixedChartField a j ((extChartAt (𝓡 n) a).symm w))
        (nativeFixedChartField a k ((extChartAt (𝓡 n) a).symm w)) = _
    rw [nativeFixedChartField_on_chart a w hw j, nativeFixedChartField_on_chart a w hw k]
    rfl
  have hd := nativeScalarChartDerivative a z hz f hf i
  rw [he.fderiv_eq] at hd
  rw [nativeFixedChartField_on_chart a z hz i]
  exact hd.symm

/-- Koszul on the same fixed chart fields reduces to the three original
metric derivatives; the bracket terms vanish by actual chart naturality. -/
theorem nativeKoszul_fixedChartFields (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j k : Fin n) :
    nativeKoszulScalar g (nativeFixedChartField a i) (nativeFixedChartField a j)
      (nativeFixedChartField a k) ((extChartAt (𝓡 n) a).symm z) =
      fderiv ℝ (fun w => chartMetric g a w j k) z (EuclideanSpace.basisFun (Fin n) ℝ i) +
      fderiv ℝ (fun w => chartMetric g a w i k) z (EuclideanSpace.basisFun (Fin n) ℝ j) -
      fderiv ℝ (fun w => chartMetric g a w i j) z (EuclideanSpace.basisFun (Fin n) ℝ k) := by
  unfold nativeKoszulScalar
  rw [nativeMetricPair_fixedChartFields_directional g a z hz i j k,
    nativeMetricPair_fixedChartFields_directional g a z hz j i k,
    nativeMetricPair_fixedChartFields_directional g a z hz k i j,
    nativeFixedChartField_mlieBracket_on_chart a z hz i j,
    nativeFixedChartField_mlieBracket_on_chart a z hz j k,
    nativeFixedChartField_mlieBracket_on_chart a z hz k i]
  simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero, sub_zero]

/-- Exact coordinate equality with the original Christoffel formula. -/
theorem nativeLeviCivita_fixedChartFields_coordinate (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (out i j : Fin n) :
    chartVector a (leviCivitaFormula g (nativeFixedChartField a j) (nativeFixedChartField a i))
      z out = christoffel g a z out i j := by
  have hx : (extChartAt (𝓡 n) a).symm z ∈
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  rw [nativeLeviCivita_fixedChart_coordinate g a z hz
    (nativeFixedChartField a i) (nativeFixedChartField a j)
    (nativeFixedChartField_contMDiffAt a i _ hx)
    (nativeFixedChartField_contMDiffAt a j _ hx) out]
  simp_rw [nativeKoszul_fixedChartFields g a z hz i j]
  rw [christoffel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hs : (fun w => chartMetric g a w j l) = (fun w => chartMetric g a w l j) :=
    funext (fun w => chartMetric_symmetric g a w j l)
  rw [hs]
  ring

/-- The SAME actual tangent vector equals the actual fixed-chart basis
sum with the SAME original Christoffel coefficients. This is the identity
needed to cancel the literal weakPartialCoefficient correction terms. -/
theorem nativeLeviCivita_fixedChartFields (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j : Fin n) :
    leviCivitaFormula g (nativeFixedChartField a j) (nativeFixedChartField a i)
      ((extChartAt (𝓡 n) a).symm z) =
    ∑ out : Fin n, christoffel g a z out i j • chartFrame a z out := by
  rw [vector_eq_chartFrame_sum a
    (leviCivitaFormula g (nativeFixedChartField a j) (nativeFixedChartField a i)) z hz]
  apply Finset.sum_congr rfl
  intro out hout
  rw [nativeLeviCivita_fixedChartFields_coordinate g a z hz out i j]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
