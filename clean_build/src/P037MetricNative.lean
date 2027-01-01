import P037MetricGluing
import P037DiffeomorphicNativeAtlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing

universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i : ι, p ∈ (C i).source)

/-- Coordinate tensors with the proved actual chart transformation law
give the metric of the literal diffeomorphic-cover atlas. Local deck
covariance is derived from its genuine order-one manifold charts. -/
def nativeOfCoordinateTensors
    (T : ι → NativeE m → NativeE m →L[ℝ] NativeE m →L[ℝ] ℝ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (T i) (C i).target)
    (symmetric : ∀ i z, z ∈ (C i).target → ∀ v w, T i z v w = T i z w v)
    (positive : ∀ i z, z ∈ (C i).target → ∀ v, v ≠ 0 → 0 < T i z v v)
    (covariant : ∀ i j z, z ∈ (P037NativeAtlas.overlap I C i j).source → ∀ v w,
      T j (P037NativeAtlas.overlap I C i j z)
        (fderiv ℝ (P037NativeAtlas.overlap I C i j) z v)
        (fderiv ℝ (P037NativeAtlas.overlap I C i j) z w) = T i z v w) :
    NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover I C covers) where
  tensor := T
  smooth := smooth
  symmetric := symmetric
  positive := positive
  deck_covariant _ _ _ _ _ _ := rfl
  arrow_covariant a z hz v w := by
    change T a.2 (P037NativeAtlas.overlap I C a.1 a.2 z)
      (P037NativeAtlas.overlapDerivative I C a.1 a.2 z v)
      (P037NativeAtlas.overlapDerivative I C a.1 a.2 z w) = T a.1 z v w
    have hd := P037NativeAtlas.overlapDerivative_eq I C a.1 a.2 z hz
    rw [fderivWithin_of_isOpen (P037NativeAtlas.overlap I C a.1 a.2).open_source hz] at hd
    change T a.2 _ ((P037NativeAtlas.overlapDerivative I C a.1 a.2 z).toContinuousLinearMap v)
      ((P037NativeAtlas.overlapDerivative I C a.1 a.2 z).toContinuousLinearMap w) = _
    rw [hd]
    exact covariant a.1 a.2 z hz v w

/-- A smooth original tangent metric induces the stored native metric.
All overlap laws are derived by the chain rule; none is a new input. -/
def nativeOfTangentMetric (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensor I g (C i)) (C i).target)
    (symmetric : ∀ p v w, g p v w = g p w v)
    (positive : ∀ p v, v ≠ 0 → 0 < g p v v) :
    NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover I C covers) :=
  nativeOfCoordinateTensors I C covers (fun i => chartTensor I g (C i))
    smooth (fun i z _ v w => chartTensor_symmetric I g symmetric (C i) z v w)
    (fun i z hz v hv => chartTensor_positive I g positive (C i) z hz v hv)
    (fun i j z hz v w => chartTensor_same I (C i) (C j) g z hz v w)

theorem nativeOfTangentMetric_tensor_exact (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensor I g (C i)) (C i).target)
    (symmetric : ∀ p v w, g p v w = g p w v)
    (positive : ∀ p v, v ≠ 0 → 0 < g p v v)
    (i : ι) (z v w : NativeE m) :
    (nativeOfTangentMetric I C covers g smooth symmetric positive).tensor i z v w =
      g ((C i).symm z) (mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z v)
        (mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z w) := rfl

#print axioms nativeOfCoordinateTensors
#print axioms nativeOfTangentMetric
#print axioms nativeOfTangentMetric_tensor_exact

section LiftedMetrics
open P037SmoothGluing
variable {M₁ M₂ X : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace X]
  {E₁ E₂ H₁ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₁] [TopologicalSpace H₂]
  [ChartedSpace H₁ M₁] [ChartedSpace H₂ M₂]
  (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
  {ι₁ ι₂ : Type u}

/-- Construct the metric on the actual two-piece smooth atlas from the
original piece metrics and their actual overlap isometry. The charts,
all derivatives, every covariance law and the positive metric are built
together; no global glued metric is an input. -/
def nativeOfLiftedMetrics
    (e : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (CM : ι₁ → PartialDiffeomorph I₁ 𝓘(ℝ,NativeE m) M₁ (NativeE m) ∞)
    (CN : ι₂ → PartialDiffeomorph I₂ 𝓘(ℝ,NativeE m) M₂ (NativeE m) ∞)
    (L : M₁ → X) (R : M₂ → X) (hL : Topology.IsOpenEmbedding L) (hR : Topology.IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b)
    (covers : ∀ p : X, ∃ i, p ∈ (liftedChartFamily I₁ I₂ CM CN L R hL hR i).source)
    (gM : M₁ → E₁ →L[ℝ] E₁ →L[ℝ] ℝ)
    (gN : M₂ → E₂ →L[ℝ] E₂ →L[ℝ] ℝ)
    (smoothM : ∀ i, ContDiffOn ℝ ∞ (chartTensor I₁ gM (CM i)) (CM i).target)
    (smoothN : ∀ j, ContDiffOn ℝ ∞ (chartTensor I₂ gN (CN j)) (CN j).target)
    (symmetricM : ∀ p v w, gM p v w = gM p w v)
    (symmetricN : ∀ p v w, gN p v w = gN p w v)
    (positiveM : ∀ p v, v ≠ 0 → 0 < gM p v v)
    (positiveN : ∀ p v, v ≠ 0 → 0 < gN p v v)
    (he : ∀ p ∈ e.source, ∀ u v,
      gN (e p) (mfderiv I₁ I₂ e p u) (mfderiv I₁ I₂ e p v) = gM p u v) :
    let C := liftedChartFamily I₁ I₂ CM CN L R hL hR
    let smooth := liftedChartFamily_smooth I₁ I₂ e CM CN L R hL hR bridge
    letI := chartedOfCover C covers
    NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover 𝓘(ℝ,NativeE m)
      (fun i => coverPartialDiffeomorph C covers smooth i) covers) := by
  let C := liftedChartFamily I₁ I₂ CM CN L R hL hR
  let smooth := liftedChartFamily_smooth I₁ I₂ e CM CN L R hL hR bridge
  letI := chartedOfCover C covers
  refine nativeOfCoordinateTensors 𝓘(ℝ,NativeE m)
    (fun i => coverPartialDiffeomorph C covers smooth i) covers
    (gluedTensor I₁ I₂ CM CN gM gN) ?_ ?_ ?_ ?_
  · intro i
    rcases i with i | j
    · exact smoothM i
    · exact smoothN j
  · intro i z _ v w
    exact gluedTensor_symmetric I₁ I₂ CM CN gM gN symmetricM symmetricN i z v w
  · intro i z hz v hv
    rcases i with i | j
    · exact chartTensor_positive I₁ gM positiveM (CM i) z hz v hv
    · exact chartTensor_positive I₂ gN positiveN (CN j) z hz v hv
  · intro i j z hz v w
    exact liftedTensor_covariant I₁ I₂ e CM CN L R hL hR bridge gM gN he i j z hz v w

#print axioms nativeOfLiftedMetrics
end LiftedMetrics
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing
