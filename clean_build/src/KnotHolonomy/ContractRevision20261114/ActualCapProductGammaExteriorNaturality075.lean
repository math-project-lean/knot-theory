import KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
import KnotHolonomy.ContractRevision20261114.ActualCapProductGlobalDSmoothSquare075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

The actual Gamma coordinate map is chart_q o sigma(g inverse) o chart_p
inverse on the SAME literal E4-model interior. Geometry is chosen before
all form degrees/forms. Its smoothness comes from existing015 and original
charts, not a wanted transition/commutation assumption. The first head
constructs the all-slot coefficient germ for EVERY RAW old012 form.
The second derives LOCAL exterior naturality for every genuine C-infinity
old012 test form, using the actual stock unscaled pullback theorem.

Importantly Gamma(alpha) being C-infinity is NOT a premise and is NOT yet
asserted here. ChartExterior exists on raw forms, and its value naturality
already follows from this germ and the actual second-order map calculus.
Intrinsic globalD commutation and Gamma-preservation of the smooth subtype
are NEXT, with their different remaining proof obligations explicit.
No chi/fibre Module, S.nativeD, arbitrary-connection flatness, incoming,
physical Gram-density/one1n, PD or FullContract conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductGammaExteriorNaturality075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private def mapPullbackAlong (k : ℕ) (α : CapProductRawForm x d n hn k)
    (f : E4 → ActualCapInterior x d n hn) (z : E4) :
    E4 [⋀^Fin k]→L[ℝ] AdjointModel := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact (α (f z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

/-- The existing manifold germ congruence, with its genuine dependent
tangent cast retained in ALL alternating slots. -/
private theorem mapPullbackAlong_congr (k : ℕ) (α : CapProductRawForm x d n hn k)
    {f h : E4 → ActualCapInterior x d n hn} {z : E4} (he : f =ᶠ[𝓝 z] h) :
    mapPullbackAlong x d n hn k α f z = mapPullbackAlong x d n hn k α h z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓘(ℝ,E4))
  have hv : f z = h z := he.eq_of_nhds
  have hc (v : Fin k → TangentSpace 𝓘(ℝ,E4) (h z)) :
      α (f z) (fun i => tangentSpaceCast 𝓘(ℝ,E4) (h z) (f z) (v i)) = α (h z) v := by
    rw [hv]
    rfl
  apply ContinuousAlternatingMap.ext
  intro v
  change α (f z) (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))) =
    α (h z) (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) h z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i)))
  rw [hd]
  exact hc _

private theorem mapPullbackAlong_comp (k : ℕ) (α : CapProductRawForm x d n hn k)
    (f : E4 → ActualCapInterior x d n hn) (φ : E4 → E4) (z : E4)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn
      MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    mapPullbackAlong x d n hn k α (f ∘ φ) z =
      (mapPullbackAlong x d n hn k α f (φ z)).compContinuousLinearMap (fderiv ℝ φ z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hchain :
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ φ) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap =
      ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm.toContinuousLinearMap).comp
          (fderiv ℝ φ z) := by
    rw [mfderiv_comp z hf hφ.mdifferentiableAt,mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm
          (fderiv ℝ φ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)))) =
      mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm (fderiv ℝ φ z w))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  let A : TangentSpace 𝓘(ℝ,E4) (f (φ z)) [⋀^Fin k]→L[ℝ] AdjointModel := α (f (φ z))
  apply ContinuousAlternatingMap.ext
  intro v
  change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ φ) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))) =
    A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm (fderiv ℝ φ z (v i))))
  apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) (f (φ z)) => A u)
  funext i
  exact congrArg (fun L : E4 →L[ℝ] TangentSpace 𝓘(ℝ,E4) (f (φ z)) => L (v i)) hchain

private def gammaAlongChart (g : Multiplicative (ZMod n))
    (p : ActualCapInterior x d n hn) : E4 → ActualCapInterior x d n hn := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ∘ (chartAt E4 p).symm

/-- The SAME actual coordinate map, with inverse BASE convention explicit. -/
def capProductGammaChartMap (g : Multiplicative (ZMod n))
    (p q : ActualCapInterior x d n hn) : E4 → E4 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact (chartAt E4 q) ∘ gammaAlongChart x d n hn g p

private theorem gammaAlongChart_contMDiffAt (g : Multiplicative (ZMod n))
    (p : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (gammaAlongChart x d n hn g p) z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hcInv : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (chartAt E4 p).symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt
      ((chartAt E4 p).open_target.mem_nhds hz)
  have hσ : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
      (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) :=
    capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn (g⁻¹)
  exact (hσ ((chartAt E4 p).symm z)).comp z hcInv

private theorem gammaChartMap_contDiffAt (g : Multiplicative (ZMod n))
    (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ((chartAt E4 p).symm z)
        ∈ (chartAt E4 q).source) :
    ContDiffAt ℝ ∞ (capProductGammaChartMap x d n hn g p q) z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hF := gammaAlongChart_contMDiffAt x d n hn g p z hz
  have hb : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (chartAt E4 q)
      (gammaAlongChart x d n hn g p z) :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E4)) (x := q)).contMDiffAt
      ((chartAt E4 q).open_source.mem_nhds hq)
  exact (hb.comp z hF).contDiffAt

/-- Actual all-slot Gamma coefficient germ. Only genuine chart incidence
is required; wanted field/germ/Jacobian identities are PRODUCED. -/
theorem capProductGamma_coordinateForm_germ (k : ℕ)
    (α : CapProductRawForm x d n hn k) (g : Multiplicative (ZMod n))
    (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ((chartAt E4 p).symm z)
        ∈ (chartAt E4 q).source) :
    capProductCoordinateForm x d n hn k (capProductGammaRawPullback x d n hn k g α) p =ᶠ[𝓝 z]
      (fun y => (capProductCoordinateForm x d n hn k α q
        (capProductGammaChartMap x d n hn g p q y)).compContinuousLinearMap
          (fderiv ℝ (capProductGammaChartMap x d n hn g p q) y)) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  let b := chartAt E4 q
  let σ := capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)
  let F := gammaAlongChart x d n hn g p
  let φ := capProductGammaChartMap x d n hn g p q
  have hσ : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ σ :=
    capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn (g⁻¹)
  have hFz : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ F z :=
    gammaAlongChart_contMDiffAt x d n hn g p z hz
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ c.target ∧ F y ∈ b.source := by
    filter_upwards [c.open_target.mem_nhds hz,
      hFz.continuousAt (b.open_source.mem_nhds hq)] with y hy hby
    exact ⟨hy,hby⟩
  filter_upwards [hnear] with y hy
  have hcInvSmooth : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ c.symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt
      (c.open_target.mem_nhds hy.1)
  have hchain : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) F y =
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) σ (c.symm y)).comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm y) :=
    mfderiv_comp y ((hσ (c.symm y)).mdifferentiableAt (by simp))
      (hcInvSmooth.mdifferentiableAt (by simp))
  have hleft : capProductCoordinateForm x d n hn k
      (capProductGammaRawPullback x d n hn k g α) p y =
        mapPullbackAlong x d n hn k α F y := by
    let A : TangentSpace 𝓘(ℝ,E4) (F y) [⋀^Fin k]→L[ℝ] AdjointModel := α (F y)
    apply ContinuousAlternatingMap.ext
    intro v
    change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) σ (c.symm y)
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)))) =
      A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) F y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)))
    apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) (F y) => A u)
    funext i
    have he := congrArg (fun L : TangentSpace 𝓘(ℝ,E4) y →L[ℝ]
        TangentSpace 𝓘(ℝ,E4) (F y) =>
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i))) hchain
    change mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) F y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)) =
      mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) σ (c.symm y)
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i))) at he
    exact he.symm
  have hφ : ContDiffAt ℝ ∞ φ y := gammaChartMap_contDiffAt x d n hn g p q y hy.1 hy.2
  have hb : φ y ∈ b.target := b.map_source hy.2
  have hback : F =ᶠ[𝓝 y] (b.symm ∘ φ) := by
    have hFy : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ F y :=
      gammaAlongChart_contMDiffAt x d n hn g p y hy.1
    filter_upwards [hFy.continuousAt (b.open_source.mem_nhds hy.2)] with w hw
    exact (b.left_inv hw).symm
  have hbInvSmooth : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ b.symm (φ y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := q)).contMDiffAt
      (b.open_target.mem_nhds hb)
  calc
    capProductCoordinateForm x d n hn k (capProductGammaRawPullback x d n hn k g α) p y =
        mapPullbackAlong x d n hn k α F y := hleft
    _ = mapPullbackAlong x d n hn k α (b.symm ∘ φ) y :=
      mapPullbackAlong_congr x d n hn k α hback
    _ = (mapPullbackAlong x d n hn k α b.symm (φ y)).compContinuousLinearMap (fderiv ℝ φ y) :=
      mapPullbackAlong_comp x d n hn k α b.symm φ y
        (hbInvSmooth.mdifferentiableAt (by simp)) (hφ.differentiableAt (by simp))
    _ = (capProductCoordinateForm x d n hn k α q (φ y)).compContinuousLinearMap
      (fderiv ℝ φ y) := rfl

private theorem extDerivWithin_open_eq {k : ℕ}
    (β : E4 → E4 [⋀^Fin k]→L[ℝ] AdjointModel) (U : Set E4) (hU : IsOpen U)
    (z : E4) (hz : z ∈ U) : extDerivWithin β U z = extDeriv β z := by
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_isOpen hU hz]

/-- Genuine LOCAL d/pullback covariance from the produced raw germ.
Gamma(alpha) being C-infinity is NOT an input; no completion of that
separate preservation proof is claimed. Every slot and original +1 clock
are retained. -/
theorem capProductGamma_chartExterior_naturality (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α)
    (g : Multiplicative (ZMod n)) (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ((chartAt E4 p).symm z)
        ∈ (chartAt E4 q).source) :
    capProductChartExterior x d n hn k (capProductGammaRawPullback x d n hn k g α) p z =
      (capProductChartExterior x d n hn k α q (capProductGammaChartMap x d n hn g p q z)).compContinuousLinearMap
        (fderiv ℝ (capProductGammaChartMap x d n hn g p q) z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let b := chartAt E4 q
  let φ := capProductGammaChartMap x d n hn g p q
  have ht : φ z ∈ b.target := b.map_source hq
  have hβ : DifferentiableAt ℝ (capProductCoordinateForm x d n hn k α q) (φ z) :=
    ((hα q (φ z) ht).contDiffAt (b.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hφ : ContDiffAt ℝ ∞ φ z := gammaChartMap_contDiffAt x d n hn g p q z hz hq
  have hg := capProductGamma_coordinateForm_germ x d n hn k α g p q z hz hq
  change extDerivWithin
      (capProductCoordinateForm x d n hn k (capProductGammaRawPullback x d n hn k g α) p)
      (chartAt E4 p).target z =
    (extDerivWithin (capProductCoordinateForm x d n hn k α q) b.target (φ z)).compContinuousLinearMap
      (fderiv ℝ φ z)
  rw [extDerivWithin_open_eq _ _ (chartAt E4 p).open_target z hz,
    extDerivWithin_open_eq _ _ b.open_target (φ z) ht]
  exact hg.extDeriv_eq.trans (extDeriv_pullback hβ hφ (by simp))

end KnotHolonomy.ContractRevision20261114.ActualCapProductGammaExteriorNaturality075
