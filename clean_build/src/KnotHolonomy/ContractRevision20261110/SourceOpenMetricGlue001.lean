import KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric

/-!
Locality of an actual metric tensor on an open cover. The input tensors
already live on the SAME tangent bundle, after their actual inverse-map
pullbacks. Equality on intersections, smoothness and positivity imply a
unique smooth global metric. No compactness, physical measure, connection,
closed domain or index is supplied by this elementary gluing lemma.

The proof is the locality argument already used for capCoherentNativeTensor,
with its cap-specific window labels removed. Actual two-cap callers still
have to supply the three inverse-derivative tensors and their agreement.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOpenMetricGlue001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] {ι : Type v}
  (U : ι → TopologicalSpace.Opens M)
  (hcover : ∀ p : M, ∃ i : ι, p ∈ U i)
  (g : ι → ∀ p : M, TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ)

def openMetricChoice (p : M) : ι := Classical.choose (hcover p)

theorem openMetricChoice_mem (p : M) : p ∈ U (openMetricChoice U hcover p) :=
  Classical.choose_spec (hcover p)

def openMetricTensor (p : M) :
    TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ :=
  g (openMetricChoice U hcover p) p

variable (hagree : ∀ i j : ι, ∀ p : M, p ∈ U i → p ∈ U j → g i p = g j p)

include hagree in
theorem openMetricTensor_on (i : ι) (p : M) (hp : p ∈ U i) :
    openMetricTensor U hcover g p = g i p :=
  hagree (openMetricChoice U hcover p) i p (openMetricChoice_mem U hcover p) hp

theorem openMetricTensor_symmetric
    (hs : ∀ i : ι, ∀ p ∈ U i, ∀ u v : TangentSpace (𝓡 4) p, g i p u v = g i p v u)
    (p : M) (u v : TangentSpace (𝓡 4) p) :
    openMetricTensor U hcover g p u v = openMetricTensor U hcover g p v u :=
  hs (openMetricChoice U hcover p) p (openMetricChoice_mem U hcover p) u v

theorem openMetricTensor_positive
    (hp : ∀ i : ι, ∀ p ∈ U i, ∀ u : TangentSpace (𝓡 4) p, u ≠ 0 → 0 < g i p u u)
    (p : M) (u : TangentSpace (𝓡 4) p) (hu : u ≠ 0) :
    0 < openMetricTensor U hcover g p u u :=
  hp (openMetricChoice U hcover p) p (openMetricChoice_mem U hcover p) u hu

theorem openMetricTensor_unique
    (h : ∀ p : M, TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ)
    (hh : ∀ i : ι, ∀ p ∈ U i, h p = g i p) : h = openMetricTensor U hcover g := by
  funext p
  exact hh (openMetricChoice U hcover p) p (openMetricChoice_mem U hcover p)

include hagree in
theorem openMetricTensor_quadratic_smooth
    (hq : ∀ i : ι, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) M => g i z.proj z.2 z.2) {z | z.proj ∈ U i}) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) M => openMetricTensor U hcover g z.proj z.2 z.2) := by
  intro z
  obtain ⟨i,hi⟩ := hcover z.proj
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun w : TangentBundle (𝓡 4) M => w.proj) := contMDiff_proj _
  have hopen : IsOpen {w : TangentBundle (𝓡 4) M | w.proj ∈ U i} :=
    (U i).isOpen.preimage hproj.continuous
  have hs := (hq i z hi).contMDiffAt (hopen.mem_nhds hi)
  have he : (fun w : TangentBundle (𝓡 4) M =>
      openMetricTensor U hcover g w.proj w.2 w.2) =ᶠ[𝓝 z]
        (fun w => g i w.proj w.2 w.2) := by
    filter_upwards [hopen.mem_nhds hi] with w hw
    rw [openMetricTensor_on U hcover g hagree i w.proj hw]
  exact hs.congr_of_eventuallyEq he

def openSmoothMetric
    (hs : ∀ i : ι, ∀ p ∈ U i, ∀ u v : TangentSpace (𝓡 4) p, g i p u v = g i p v u)
    (hp : ∀ i : ι, ∀ p ∈ U i, ∀ u : TangentSpace (𝓡 4) p, u ≠ 0 → 0 < g i p u u)
    (hq : ∀ i : ι, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) M => g i z.proj z.2 z.2) {z | z.proj ∈ U i}) :
    SmoothMetric (n := 4) M where
  tensor := openMetricTensor U hcover g
  symmetric := openMetricTensor_symmetric U hcover g hs
  positive := openMetricTensor_positive U hcover g hp
  coefficients_smooth a i j := by
    have hc (v : Model 4) :=
      ((openMetricTensor_quadratic_smooth U hcover g hagree hq).comp_contMDiffOn
        (chartVector_smooth a v)).contDiffOn
    have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i + EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
    apply h.congr
    intro z hz
    simp only [Function.comp_apply,chartFrame,map_add,add_apply]
    rw [openMetricTensor_symmetric U hcover g hs _
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ j)))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))]
    ring

#print axioms openMetricTensor_on
#print axioms openMetricTensor_quadratic_smooth
#print axioms openSmoothMetric
end KnotHolonomy.ContractRevision20261110.SourceOpenMetricGlue001
