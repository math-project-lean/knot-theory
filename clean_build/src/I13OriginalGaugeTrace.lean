import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13ProjectedCoreConjugation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02AllOrderedMetricArrow

/-! Intrinsic vector-valued contraction of the original ordered two tensor.
The trace is evaluated on the same native metric frame as chartGaugeCore.
Its smoothness is proved using the inverse Gram, without assuming smoothness
of the selected orthonormal frame. Its descent uses actual tensor transport
and native metric covariance, with no operator descent premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators ContDiff

namespace KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra

universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

def frameTrace (f : Fin A.dimension → A.Model)
    (T : NativeOrdered A.dimension 2 W) : W :=
  ∑ j, T (fun _ => f j)

theorem frameTrace_inverseGram (g : NativeMetricData A) (i : A.Chart)
    (x : A.Model) (f : Fin A.dimension → A.Model)
    (hf : ∀ a b, g.tensor i x (f a) (f b) = if a = b then 1 else 0)
    (T : NativeOrdered A.dimension 2 W) :
    frameTrace f T =
      ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
          (g.tensor i x))⁻¹ j k •
          T ![EuclideanSpace.basisFun (Fin A.dimension) ℝ j,
            EuclideanSpace.basisFun (Fin A.dimension) ℝ k] := by
  classical
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let P := b.toMatrix f
  have hv (s : Fin A.dimension) : f s = ∑ j, P j s • b j :=
    (b.sum_repr (f s)).symm
  have hP (j k : Fin A.dimension) :
      (∑ s, P j s * P k s) = (metricGram b (g.tensor i x))⁻¹ j k := by
    rw [orthonormalFrame_inverse_Gram g i x f hf]
    rfl
  calc
    frameTrace f T = ∑ s : Fin A.dimension, ∑ j : Fin A.dimension,
        ∑ k : Fin A.dimension, (P j s * P k s) • T ![b j, b k] := by
      apply Finset.sum_congr rfl
      intro s _
      have hvec : (fun _ : Fin 2 => f s) =
          ![∑ j, P j s • b j, ∑ j, P j s • b j] := by
        funext a
        fin_cases a <;> exact hv s
      rw [hvec]
      exact twoSlot_sum A.Model W T.toMultilinearMap
        (fun j => P j s) (fun j => P j s) b
    _ = ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (∑ s, P j s * P k s) • T ![b j, b k] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_smul]
    _ = _ := by simp [hP, b]

def metricTrace (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (T : NativeOrdered A.dimension 2 W) : W :=
  frameTrace (Geometry.GG37.nativeMetricFrame A g i x) T

theorem metricTrace_inverseGram (g : NativeMetricData A) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension 2 W) :
    metricTrace g i x T =
      ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
          (g.tensor i x))⁻¹ j k •
          T ![EuclideanSpace.basisFun (Fin A.dimension) ℝ j,
            EuclideanSpace.basisFun (Fin A.dimension) ℝ k] :=
  frameTrace_inverseGram g i x _
    (Geometry.GG37.nativeMetricFrame_orthonormal A g i x hx) T

theorem frameTrace_eq_metricTrace (g : NativeMetricData A) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) (f : Fin A.dimension → A.Model)
    (hf : ∀ a b, g.tensor i x (f a) (f b) = if a = b then 1 else 0)
    (T : NativeOrdered A.dimension 2 W) :
    frameTrace f T = metricTrace g i x T := by
  rw [frameTrace_inverseGram g i x f hf, metricTrace_inverseGram g i x hx]

theorem metricTrace_smooth (g : NativeMetricData A) (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension 2 W)
    (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => metricTrace g i x (T x)) (A.domain i) := by
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  have ht (a c : Fin A.dimension) :
      ContDiffOn ℝ ∞ (fun x => T x ![b a, b c]) (A.domain i) := by
    simpa only [Function.comp_def, orderedEvaluation_apply] using
      (orderedEvaluation (d := A.dimension) (q := 2) (V := W) ![b a, b c]).contDiff.comp_contDiffOn hT
  have hs : ContDiffOn ℝ ∞ (fun x =>
      ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (metricGram b (g.tensor i x))⁻¹ j k • T x ![b j, b k]) (A.domain i) := by
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.sum
    intro k _
    exact (Geometry.GG37.nativeInverseGramEntry_smooth A g i j k).smul (ht j k)
  apply hs.congr
  intro x hx
  exact metricTrace_inverseGram g i x hx (T x)

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

theorem metricTrace_overlap (g : NativeMetricData A)
    (R2 : NativeOrderedTensorData A V B 2) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (T : NativeOrdered A.dimension 2 (V (A.sourceChart a))) :
    metricTrace g (A.targetChart a) (A.arrow a x)
      (R2.toNativeLinearTransport.overlap a x T) =
        B.transition a x (metricTrace g (A.sourceChart a) x T) := by
  let F := Geometry.GG37.nativeMetricFrame A g (A.sourceChart a) x
  let J := fun j => A.derivative a x (F j)
  have hF := Geometry.GG37.nativeMetricFrame_orthonormal A g (A.sourceChart a) x
    (A.arrowDomain_subset a hx)
  have hJ (j k : Fin A.dimension) :
      g.tensor (A.targetChart a) (A.arrow a x) (J j) (J k) =
        if j = k then 1 else 0 := by
    rw [g.arrow_covariant a x hx]
    exact hF j k
  calc
    metricTrace g (A.targetChart a) (A.arrow a x)
        (R2.toNativeLinearTransport.overlap a x T) =
        frameTrace J (R2.toNativeLinearTransport.overlap a x T) :=
      (frameTrace_eq_metricTrace g (A.targetChart a) (A.arrow a x)
        (A.arrow_mem a x hx) J hJ _).symm
    _ = B.transition a x (frameTrace F T) := by
      simp only [frameTrace, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [R2.overlap_apply a x hx]
      simp only [J, ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := rfl

theorem metricTrace_deck (g : NativeMetricData A)
    (R2 : NativeOrderedTensorData A V B 2) (i : A.Chart) (d : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension 2 (V i)) :
    metricTrace g i (A.deck i d x) (R2.toNativeLinearTransport.deck i d x T) =
      B.deck i d (metricTrace g i x T) := by
  let F := Geometry.GG37.nativeMetricFrame A g i x
  let J := fun j => A.deckDerivative i d x (F j)
  have hF := Geometry.GG37.nativeMetricFrame_orthonormal A g i x hx
  have hJ (j k : Fin A.dimension) :
      g.tensor i (A.deck i d x) (J j) (J k) = if j = k then 1 else 0 := by
    rw [g.deck_covariant i d x hx]
    exact hF j k
  calc
    metricTrace g i (A.deck i d x) (R2.toNativeLinearTransport.deck i d x T) =
        frameTrace J (R2.toNativeLinearTransport.deck i d x T) :=
      (frameTrace_eq_metricTrace g i (A.deck i d x) (A.deck_mem i d x hx) J hJ _).symm
    _ = B.deck i d (frameTrace F T) := by
      simp only [frameTrace, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [R2.deck_apply i d x hx]
      simp only [J, ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := rfl

theorem gaugeTraceSD_fst (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (x : A.Model) (T : NativeOrdered A.dimension 2 (V i)) :
    (gaugeTraceSD g H i x T).1 = -metricTrace g i x T := rfl

#print axioms frameTrace_inverseGram
#print axioms metricTrace_smooth
#print axioms metricTrace_overlap
#print axioms metricTrace_deck
#print axioms gaugeTraceSD_fst
end KnotHolonomy.P007I13.GaugeTrace
