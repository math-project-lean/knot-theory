import P026HodgeAlgebra
import P026TensorTransport
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry
universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def baseMatrix (b : Module.Basis (Fin 4) ℝ X) (f : X ≃L[ℝ] X) :=
  LinearMap.toMatrix b b f.toLinearMap

def metricGram (b : Module.Basis (Fin 4) ℝ X) (g : X →L[ℝ] X →L[ℝ] ℝ) :=
  LinearMap.BilinForm.toMatrix b g.toBilinForm

def tensorHodgeCoefficients (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (T : ContinuousAlternatingMap ℝ X V (Fin 2)) : Fin 6 → V :=
  inverseGramHodge (metricGram b g) (actualTwoFormFrameCoefficient T b)

theorem metricGram_covariant (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X)
    (hf : ∀ v w, h (f v) (f w) = g v w) :
    (baseMatrix b f).transpose * metricGram b h * baseMatrix b f = metricGram b g := by
  unfold baseMatrix metricGram
  rw [← LinearMap.BilinForm.toMatrix_comp b b]
  congr 1
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  exact hf v w

theorem baseMatrix_sum (b : Module.Basis (Fin 4) ℝ X)
    (f : X ≃L[ℝ] X) (j : Fin 4) :
    (∑ i : Fin 4, baseMatrix b f i j • b i) = f (b j) :=
  by simpa only [baseMatrix, LinearMap.toMatrix_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe] using b.sum_repr (f (b j))

theorem actualCoefficients_covariant (b : Module.Basis (Fin 4) ℝ X)
    (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (T : ContinuousAlternatingMap ℝ X V (Fin 2))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 2))
    (hT : ∀ v w, T' ![f v, f w] = e (T ![v,w])) :
    actualTwoFormCoefficientPullback (baseMatrix b f) (actualTwoFormFrameCoefficient T' b) =
      fun k => e (actualTwoFormFrameCoefficient T b k) := by
  funext k
  rw [← actualTwoForm_matrix_frame_apply, baseMatrix_sum, baseMatrix_sum]
  exact hT _ _

/-- Actual alternating tensor covariance and the original metric/orientation
laws imply the inherited inverse-Gram Hodge covariance at the same point. -/
theorem tensorHodge_covariant (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (hdet : 0 < LinearMap.det f.toLinearMap)
    (hmetric : ∀ v w, h (f v) (f w) = g v w)
    (T : ContinuousAlternatingMap ℝ X V (Fin 2))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 2))
    (hT : ∀ v w, T' ![f v, f w] = e (T ![v,w])) :
    actualTwoFormCoefficientPullback (baseMatrix b f) (tensorHodgeCoefficients b h T') =
      fun k => e (tensorHodgeCoefficients b g T k) := by
  have hd : 0 < (baseMatrix b f).det := by
    simpa only [baseMatrix, LinearMap.det_toMatrix] using hdet
  unfold tensorHodgeCoefficients
  rw [inverseGramHodge_pullback _ _ _ hd (metricGram_covariant b g h f hmetric),
    actualCoefficients_covariant b f e T T' hT, inverseGramHodge_map]

section NativeAtlas
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (R : NativeAlternatingTensorData A F B 2)
  (b : Module.Basis (Fin 4) ℝ A.Model)
include L

/-- Actual GG34 boundary on every arrow, including full-axis points. The
basis is the literal native coordinate basis in the final P026 application. -/
theorem native_inverseGram_arrow (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension 2 (F (A.sourceChart a))) :
    actualTwoFormCoefficientPullback (baseMatrix b (A.derivative a x))
      (tensorHodgeCoefficients b (g.tensor (A.targetChart a) (A.arrow a x))
        (R.toNativeLinearTransport.overlap a x T)) =
      fun k => B.transition a x
        (tensorHodgeCoefficients b (g.tensor (A.sourceChart a) x) T k) := by
  apply tensorHodge_covariant b _ _ (A.derivative a x) (B.transition a x).toContinuousLinearMap
    (L.arrow_orientation a x hx) (g.arrow_covariant a x hx)
  intro v w
  have h := R.overlap_apply a x hx T ![A.derivative a x v, A.derivative a x w]
  have hv : (fun j : Fin 2 => (A.derivative a x).symm
      (![A.derivative a x v, A.derivative a x w] j)) = ![v,w] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h

theorem native_inverseGram_deck (i : A.Chart) (k : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension 2 (F i)) :
    actualTwoFormCoefficientPullback (baseMatrix b (A.deckDerivative i k x))
      (tensorHodgeCoefficients b (g.tensor i (A.deck i k x))
        (R.toNativeLinearTransport.deck i k x T)) =
      fun j => B.deck i k (tensorHodgeCoefficients b (g.tensor i x) T j) := by
  apply tensorHodge_covariant b _ _ (A.deckDerivative i k x) (B.deck i k).toContinuousLinearMap
    (L.deck_orientation i k x hx) (g.deck_covariant i k x hx)
  intro v w
  have h := R.deck_apply i k x hx T ![A.deckDerivative i k x v, A.deckDerivative i k x w]
  have hv : (fun j : Fin 2 => (A.deckDerivative i k x).symm
      (![A.deckDerivative i k x v, A.deckDerivative i k x w] j)) = ![v,w] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h
end NativeAtlas

#print axioms native_inverseGram_arrow
#print axioms native_inverseGram_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
