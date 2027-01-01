import KnotHolonomy.ContractRevision20261114.ActualCapProductGammaExteriorNaturality075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

First, ANY old012 raw tangent form is reconstructed from its own actual
chart coefficient using the actual chart tangent. The proof derives the
local chart-inverse germ and mfderiv inverse square from actual chart
smoothness, chain rule and mfderiv_id. No desired reconstruction premise.

Then019 LOCAL d/pullback naturality, applied in the source own chart and
the actual image own chart, gives intrinsic POINTWISE globalD covariance.
The target Dalpha coordinate readback is the already-produced016 theorem;
the raw Gamma germ also applies to Dalpha without any smoothness input.
This proof does NOT assume or claim Gammaalpha is C-infinity. The raw
pointwise globalD is defined regardless; smooth-subtype action remains a
separate Qk/polynomial receiver. All source degrees/points are retained.
No chi/Module, S.nativeD, arbitrary retained flatness, incoming, measure,
physical1n, PD or FullContract assertion follows from this product D.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductGammaIntrinsicD075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaExteriorNaturality075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private def rawAlongPoint (k : ℕ) (δ : CapProductRawForm x d n hn k)
    (f : ActualCapInterior x d n hn → ActualCapInterior x d n hn)
    (p : ActualCapInterior x d n hn) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] AdjointModel := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact (δ (f p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f p)

private theorem rawAlongPoint_congr (k : ℕ) (δ : CapProductRawForm x d n hn k)
    {f h : ActualCapInterior x d n hn → ActualCapInterior x d n hn}
    {p : ActualCapInterior x d n hn} (he : f =ᶠ[𝓝 p] h) :
    rawAlongPoint x d n hn k δ f p = rawAlongPoint x d n hn k δ h p := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓘(ℝ,E4))
  have hv : f p = h p := he.eq_of_nhds
  have hc (v : Fin k → TangentSpace 𝓘(ℝ,E4) (h p)) :
      δ (f p) (fun i => tangentSpaceCast 𝓘(ℝ,E4) (h p) (f p) (v i)) = δ (h p) v := by
    rw [hv]
    rfl
  apply ContinuousAlternatingMap.ext
  intro v
  change δ (f p) (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f p (v i)) =
    δ (h p) (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) h p (v i))
  rw [hd]
  exact hc _

private theorem rawAlongPoint_id (k : ℕ) (δ : CapProductRawForm x d n hn k)
    (p : ActualCapInterior x d n hn) : rawAlongPoint x d n hn k δ id p = δ p := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let A : TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] AdjointModel := δ p
  apply ContinuousAlternatingMap.ext
  intro v
  change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) id p (v i)) = A v
  apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) p => A u)
  funext i
  have hid : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (@id (ActualCapInterior x d n hn)) p =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E4) p) := mfderiv_id
  exact congrArg (fun L : TangentSpace 𝓘(ℝ,E4) p →L[ℝ]
    TangentSpace 𝓘(ℝ,E4) p => L (v i)) hid

/-- Intrinsic own-chart reconstruction for EVERY RAW form, not just a
closed/smooth/test sector. Actual chart tangents act in every slot. -/
theorem capProductRawForm_self_chart_reconstruct (k : ℕ)
    (δ : CapProductRawForm x d n hn k) (p : ActualCapInterior x d n hn) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (capProductCoordinateForm x d n hn k δ p ((chartAt E4 p) p)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((chartAt E4 p) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p) p)) = δ p := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  let F : ActualCapInterior x d n hn → ActualCapInterior x d n hn := c.symm ∘ c
  have hp : p ∈ c.source := mem_chart_source E4 p
  have ht : c p ∈ c.target := c.map_source hp
  have hc : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ c p :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt (c.open_source.mem_nhds hp)
  have hcInv : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ c.symm (c p) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt (c.open_target.mem_nhds ht)
  have hchain : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) F p =
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm (c p)).comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p) :=
    mfderiv_comp p (hcInv.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  have hFid : F =ᶠ[𝓝 p] id := by
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    exact c.left_inv hy
  have htransport :
      (capProductCoordinateForm x d n hn k δ p (c p)).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p)) = rawAlongPoint x d n hn k δ F p := by
    let A : TangentSpace 𝓘(ℝ,E4) (F p) [⋀^Fin k]→L[ℝ] AdjointModel := δ (F p)
    apply ContinuousAlternatingMap.ext
    intro v
    change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm (c p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p))
            (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p (v i))))) =
      A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) F p (v i))
    apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) (F p) => A u)
    funext i
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have he := congrArg (fun L : TangentSpace 𝓘(ℝ,E4) p →L[ℝ]
      TangentSpace 𝓘(ℝ,E4) (F p) => L (v i)) hchain
    change mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) F p (v i) =
      mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm (c p)
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p (v i)) at he
    exact he.symm
  exact htransport.trans ((rawAlongPoint_congr x d n hn k δ hFid).trans
    (rawAlongPoint_id x d n hn k δ p))

/-- Intrinsic POINTWISE D/Gamma covariance, on the SAME old raw carrier.
Gammaalpha C-infinity is NOT a premise; the local019 equality plus raw
own-chart reconstruction gives this value equality directly. -/
theorem capProductGamma_globalD_commute_pointwise (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α)
    (g : Multiplicative (ZMod n)) (p : ActualCapInterior x d n hn) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    capProductGlobalD x d n hn k (capProductGammaRawPullback x d n hn k g α) p =
      capProductGammaRawPullback x d n hn (k + 1) (g) (capProductGlobalD x d n hn k α) p := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  let z := c p
  let σ := capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)
  let q := σ p
  let b := chartAt E4 q
  let φ := capProductGammaChartMap x d n hn g p q
  have hp : p ∈ c.source := mem_chart_source E4 p
  have hz : z ∈ c.target := c.map_source hp
  have hinv : c.symm z = p := c.left_inv hp
  have hq : σ (c.symm z) ∈ b.source := by
    rw [hinv]
    exact mem_chart_source E4 q
  have ht : φ z ∈ b.target := b.map_source hq
  have hlocal := capProductGamma_chartExterior_naturality x d n hn k α hα g p q z hz hq
  have hDq := capProductGlobalD_coordinateForm x d n hn k α hα q (φ z) ht
  have hraw := capProductGamma_coordinateForm_germ x d n hn (k + 1)
    (capProductGlobalD x d n hn k α) g p q z hz hq
  have hvalue := hraw.eq_of_nhds
  rw [hDq] at hvalue
  have hcoeff : capProductChartExterior x d n hn k
      (capProductGammaRawPullback x d n hn k g α) p z =
    capProductCoordinateForm x d n hn (k + 1)
      (capProductGammaRawPullback x d n hn (k + 1) g (capProductGlobalD x d n hn k α)) p z :=
    hlocal.trans hvalue.symm
  change (capProductChartExterior x d n hn k
      (capProductGammaRawPullback x d n hn k g α) p z).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p)) = _
  rw [hcoeff]
  exact capProductRawForm_self_chart_reconstruct x d n hn (k + 1)
    (capProductGammaRawPullback x d n hn (k + 1) g (capProductGlobalD x d n hn k α)) p

end KnotHolonomy.ContractRevision20261114.ActualCapProductGammaIntrinsicD075
