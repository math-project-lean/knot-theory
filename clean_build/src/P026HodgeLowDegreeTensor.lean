import P026HodgeLowDegreeAlgebra

/-! The zero/one Hodge receiver takes actual alternating tensors and
the true native tangent/fibre transport; no free coefficient array enters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def oneFormLinear (T : ContinuousAlternatingMap ℝ X V (Fin 1)) : X →L[ℝ] V :=
  continuousMultilinearCurryFin1 ℝ X V T.toContinuousMultilinearMap

theorem oneFormLinear_apply (T : ContinuousAlternatingMap ℝ X V (Fin 1)) (v : X) :
    oneFormLinear T v = T ![v] := by
  rw [oneFormLinear, continuousMultilinearCurryFin1_apply]
  change T (Fin.snoc 0 v) = T ![v]
  congr 1
  funext j
  fin_cases j
  rfl

def oneCoefficients (b : Module.Basis (Fin 4) ℝ X)
    (T : ContinuousAlternatingMap ℝ X V (Fin 1)) : Fin 4 → V :=
  fun i => T ![b i]

theorem oneCoefficients_covariant (b : Module.Basis (Fin 4) ℝ X)
    (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (T : ContinuousAlternatingMap ℝ X V (Fin 1))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 1))
    (hT : ∀ v, T' ![f v] = e (T ![v])) :
    oneFormPullback (baseMatrix b f) (oneCoefficients b T') =
      fun i => e (oneCoefficients b T i) := by
  funext j
  change (∑ i, baseMatrix b f i j • T' ![b i]) = e (T ![b j])
  calc
    (∑ i, baseMatrix b f i j • T' ![b i]) =
        oneFormLinear T' (∑ i, baseMatrix b f i j • b i) := by
      simp only [map_sum, map_smul, oneFormLinear_apply]
    _ = oneFormLinear T' (f (b j)) := congrArg (oneFormLinear T') (baseMatrix_sum b f j)
    _ = e (T ![b j]) := by rw [oneFormLinear_apply]; exact hT (b j)

def tensorZeroHodge (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (T : ContinuousAlternatingMap ℝ X V (Fin 0)) : V :=
  zeroHodge (metricGram b g) (T 0)

def tensorOneHodge (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (T : ContinuousAlternatingMap ℝ X V (Fin 1)) : Fin 4 → V :=
  oneHodge (metricGram b g) (oneCoefficients b T)

theorem tensorZeroHodge_covariant (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (hdet : 0 < LinearMap.det f.toLinearMap)
    (hmetric : ∀ v w, h (f v) (f w) = g v w)
    (T : ContinuousAlternatingMap ℝ X V (Fin 0))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 0)) (hT : T' 0 = e (T 0)) :
    (baseMatrix b f).det • tensorZeroHodge b h T' = e (tensorZeroHodge b g T) := by
  have hd : 0 < (baseMatrix b f).det := by
    simpa only [baseMatrix, LinearMap.det_toMatrix] using hdet
  unfold tensorZeroHodge
  rw [hT, zeroHodge_pullback _ _ _ hd (metricGram_covariant b g h f hmetric), zeroHodge_map]

theorem tensorOneHodge_covariant (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (hdet : 0 < LinearMap.det f.toLinearMap)
    (hmetric : ∀ v w, h (f v) (f w) = g v w)
    (T : ContinuousAlternatingMap ℝ X V (Fin 1))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 1))
    (hT : ∀ v, T' ![f v] = e (T ![v])) :
    threeFormPullback (baseMatrix b f) (tensorOneHodge b h T') =
      fun i => e (tensorOneHodge b g T i) := by
  have hd : 0 < (baseMatrix b f).det := by
    simpa only [baseMatrix, LinearMap.det_toMatrix] using hdet
  unfold tensorOneHodge
  rw [oneHodge_pullback _ _ _ hd (metricGram_covariant b g h f hmetric),
    oneCoefficients_covariant b f e T T' hT, oneHodge_map]

section NativeAtlas
variable {Y : Type u} [TopologicalSpace Y]
  (A : NativeAtlasData Y) (L : NativeAtlasLaws A) (g : NativeMetricData A)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F)
  (R0 : NativeAlternatingTensorData A F B 0) (R1 : NativeAlternatingTensorData A F B 1)
  (b : Module.Basis (Fin 4) ℝ A.Model)
include L

theorem native_zeroHodge_arrow (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension 0 (F (A.sourceChart a))) :
    (baseMatrix b (A.derivative a x)).det •
      tensorZeroHodge b (g.tensor (A.targetChart a) (A.arrow a x)) (R0.overlap a x T) =
      B.transition a x (tensorZeroHodge b (g.tensor (A.sourceChart a) x) T) := by
  apply tensorZeroHodge_covariant b _ _ (A.derivative a x) (B.transition a x).toContinuousLinearMap
    (L.arrow_orientation a x hx) (g.arrow_covariant a x hx)
  have h := R0.overlap_apply a x hx T (0 : Fin 0 → A.Model)
  exact h.trans (congrArg (fun v : Fin 0 → A.Model => B.transition a x (T v))
    (Subsingleton.elim _ _))

theorem native_zeroHodge_deck (i : A.Chart) (k : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension 0 (F i)) :
    (baseMatrix b (A.deckDerivative i k x)).det •
      tensorZeroHodge b (g.tensor i (A.deck i k x)) (R0.deck i k x T) =
      B.deck i k (tensorZeroHodge b (g.tensor i x) T) := by
  apply tensorZeroHodge_covariant b _ _ (A.deckDerivative i k x) (B.deck i k).toContinuousLinearMap
    (L.deck_orientation i k x hx) (g.deck_covariant i k x hx)
  have h := R0.deck_apply i k x hx T (0 : Fin 0 → A.Model)
  exact h.trans (congrArg (fun v : Fin 0 → A.Model => B.deck i k (T v))
    (Subsingleton.elim _ _))

theorem native_oneHodge_arrow (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension 1 (F (A.sourceChart a))) :
    threeFormPullback (baseMatrix b (A.derivative a x))
      (tensorOneHodge b (g.tensor (A.targetChart a) (A.arrow a x)) (R1.overlap a x T)) =
      fun j => B.transition a x (tensorOneHodge b (g.tensor (A.sourceChart a) x) T j) := by
  apply tensorOneHodge_covariant b _ _ (A.derivative a x) (B.transition a x).toContinuousLinearMap
    (L.arrow_orientation a x hx) (g.arrow_covariant a x hx)
  intro v
  have h := R1.overlap_apply a x hx T ![A.derivative a x v]
  have he : (fun j : Fin 1 => (A.derivative a x).symm (![A.derivative a x v] j)) = ![v] := by
    funext j
    fin_cases j
    simp
  rw [he] at h
  exact h

theorem native_oneHodge_deck (i : A.Chart) (k : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension 1 (F i)) :
    threeFormPullback (baseMatrix b (A.deckDerivative i k x))
      (tensorOneHodge b (g.tensor i (A.deck i k x)) (R1.deck i k x T)) =
      fun j => B.deck i k (tensorOneHodge b (g.tensor i x) T j) := by
  apply tensorOneHodge_covariant b _ _ (A.deckDerivative i k x) (B.deck i k).toContinuousLinearMap
    (L.deck_orientation i k x hx) (g.deck_covariant i k x hx)
  intro v
  have h := R1.deck_apply i k x hx T ![A.deckDerivative i k x v]
  have he : (fun j : Fin 1 => (A.deckDerivative i k x).symm (![A.deckDerivative i k x v] j)) = ![v] := by
    funext j
    fin_cases j
    simp
  rw [he] at h
  exact h
end NativeAtlas

#print axioms native_zeroHodge_arrow
#print axioms native_oneHodge_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
