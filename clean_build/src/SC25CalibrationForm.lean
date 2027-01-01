import SC25GlobalPartition
import P029SC28FixedAxisGeometry

/-! Genuine smooth top forms obtained by cutting off the original chart.
All operations use SC01's actual tangent-valued native forms. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open SC01 SC09

section VectorForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vector_nativeCoordinate (k : ℕ) (a : E → E [⋀^Fin k]→L[ℝ] ℂ) (p z : E) :
    nativeCoordinate (𝓘(ℝ,E)) k a p z = a z := by
  unfold nativeCoordinate
  dsimp only
  simp only [mfld_simps]
  rfl

def constantNative (k : ℕ) (w : E [⋀^Fin k]→L[ℝ] ℂ) :
    NativeSmooth (M := E) (𝓘(ℝ,E)) k := by
  refine ⟨fun _ => w, ?_⟩
  intro p
  have h : nativeCoordinate (𝓘(ℝ,E)) k (fun _ => w) p = fun _ => w := by
    funext z; exact vector_nativeCoordinate k _ p z
  rw [h]
  exact contDiffOn_const
end VectorForms

/-- The complex volume form of precisely SC09's Euclidean frame. -/
def standardComplexVolume : E4 [⋀^Fin 4]→L[ℝ] ℂ where
  toAlternatingMap := Complex.ofRealCLM.toLinearMap.compAlternatingMap
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
  cont := by
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    change Continuous (fun v : Fin 4 → E4 => ((b.det v : ℝ) : ℂ))
    simp only [Module.Basis.det_apply, Matrix.det_apply, Module.Basis.toMatrix_apply]
    apply Complex.continuous_ofReal.comp
    apply continuous_finset_sum
    intro σ hσ
    apply Continuous.const_smul
    apply continuous_finset_prod
    intro i hi
    exact (b.coord (σ i)).continuous_of_finiteDimensional.comp (continuous_apply i)

theorem standardComplexVolume_frame : standardComplexVolume filledFrame = 1 := by
  change (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det filledFrame : ℝ) : ℂ) = 1
  have hf : filledFrame = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
    funext i
    exact (EuclideanSpace.basisFun_apply (Fin 4) ℝ i).symm
  rw [hf, Module.Basis.det_self]
  rfl

section CutChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M]
  (p : M) (f : SmoothBumpFunction I p)

def cutChart : M → E := fun y => f y • extChartAt I p y

theorem cutChart_smooth : ContMDiff I (𝓘(ℝ,E)) ∞ (cutChart I p f) :=
  f.contMDiff_smul contMDiffOn_extChartAt

def cutChartForm (k : ℕ) (w : E [⋀^Fin k]→L[ℝ] ℂ) : NativeSmooth (M := M) I k :=
  nativeSmoothPullback (𝓘(ℝ,E)) I (cutChart_smooth I p f) k (constantNative k w)

theorem cutChartForm_center (k : ℕ) (w : E [⋀^Fin k]→L[ℝ] ℂ) :
    nativeCoordinate I k (cutChartForm I p f k w).val p (extChartAt I p p) = w := by
  let e := extChartAt I p
  let g := cutChart I p f
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : e p ∈ e.target := e.map_source hp
  have hD : mapDomain (𝓘(ℝ,E)) I g p (0 : E) = e.target := by
    ext z
    simp [mapDomain, overlapDomain, mfld_simps, e]
  have hC : coordMap (𝓘(ℝ,E)) I g p (0 : E) = fun z => g (e.symm z) := by
    funext z
    simp [coordMap, mfld_simps, e]
  have hF : (fun z => g (e.symm z)) =ᶠ[𝓝[e.target] (e p)] id := by
    have hs := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).continuousOn.continuousWithinAt hz
    have ht : Tendsto e.symm (𝓝[e.target] (e p)) (𝓝 p) := by
      change Tendsto e.symm (𝓝[e.target] (e p)) (𝓝 (e.symm (e p))) at hs
      rwa [e.left_inv hp] at hs
    filter_upwards [f.eventuallyEq_one.comp_tendsto ht, self_mem_nhdsWithin] with z hf hz'
    change f (e.symm z) = 1 at hf
    change f (e.symm z) • e (e.symm z) = z
    rw [hf, one_smul, e.right_inv hz']
  have hF0 : g (e.symm (e p)) = id (e p) := by
    change f (e.symm (e p)) • e (e.symm (e p)) = e p
    rw [e.left_inv hp, f.eq_one, one_smul]
  have hDer : fderivWithin ℝ (coordMap (𝓘(ℝ,E)) I g p (0 : E))
      (mapDomain (𝓘(ℝ,E)) I g p (0 : E)) (e p) = ContinuousLinearMap.id ℝ E := by
    rw [hD, hC, hF.fderivWithin_eq hF0]
    exact fderivWithin_id (uniqueDiffOn_extChartAt_target p _ hz)
  change nativeCoordinate I k (rawPullback (𝓘(ℝ,E)) I g k (constantNative k w).val) p (e p) = w
  rw [nativeCoordinate_rawPullback (𝓘(ℝ,E)) I (cutChart_smooth I p f) p (0 : E)
    k (constantNative k w).val (by rwa [hD]), vector_nativeCoordinate, hDer]
  ext v
  rfl
end CutChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
