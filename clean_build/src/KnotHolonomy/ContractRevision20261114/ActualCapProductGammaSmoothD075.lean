import KnotHolonomy.ContractRevision20261114.ActualCapProductGammaIntrinsicD075
import KnotHolonomy.ContractRevision20261114.NormedAlternatingPullbackSmooth075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

Actual SAME Gamma inverse-base pullback preserves the OLD012 explicit
C-infinity chart criterion. The coefficient/Jacobian smoothness consumed
by021 is DERIVED from the actual sigma and original charts on a common
OPEN neighborhood of genuine overlap incidence. We do NOT infer an
infinite-order neighborhood merely from C-infinity at one point: every
point of the chosen open set gets its own produced chart-composition proof.
The actual RAW coefficient germ is already019, not a new premise.

The resulting subtype map uses the SAME raw Rg. Intrinsic020 covariance
then gives commutation with the already-produced smoothD. No coefficient
chi/complex Module or original S.nativeD identification is supplied here.
All k/x/d/n/hn/g/smoothoriginalalpha, n=1, original+1 sigma and interior
axis remain. Bare covariance Rg=(sigma(g inverse))* is retained, so a
future forward chi covariance corresponds to inverse eigenlabel, not an
unannounced clock change. No measure/physical1n/PD/FullContract claim.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductGammaSmoothD075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGlobalDSmoothSquare075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaExteriorNaturality075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaIntrinsicD075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074
open KnotHolonomy.ContractRevision20261114.NormedAlternatingPullbackSmooth075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private theorem actualGammaComposite_contMDiffAt (g : Multiplicative (ZMod n))
    (p : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
      (fun y => (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ((chartAt E4 p).symm y)) z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hcInv : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (chartAt E4 p).symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt
      ((chartAt E4 p).open_target.mem_nhds hz)
  have hσ : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
      (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) :=
    capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn (g⁻¹)
  exact (hσ ((chartAt E4 p).symm z)).comp z hcInv

private theorem actualGammaChartMap_contDiffAt (g : Multiplicative (ZMod n))
    (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ((chartAt E4 p).symm z)
        ∈ (chartAt E4 q).source) :
    ContDiffAt ℝ ∞ (capProductGammaChartMap x d n hn g p q) z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hF := actualGammaComposite_contMDiffAt x d n hn g p z hz
  have hb : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (chartAt E4 q)
      ((capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) ((chartAt E4 p).symm z)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E4)) (x := q)).contMDiffAt
      ((chartAt E4 q).open_source.mem_nhds hq)
  exact (hb.comp z hF).contDiffAt

/-- Actual Gamma pullback preserves the original explicit C-infinity
criterion. Required coefficient/Jacobian properties are PRODUCED, not
promoted to new SOURCE premises. -/
theorem capProductGamma_preserves_smooth (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α)
    (g : Multiplicative (ZMod n)) :
    CapProductFormSmooth x d n hn k (capProductGammaRawPullback x d n hn k g α) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  intro p z hz
  let c := chartAt E4 p
  let σ := capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)
  let q := σ (c.symm z)
  let b := chartAt E4 q
  let φ := capProductGammaChartMap x d n hn g p q
  have hq : σ (c.symm z) ∈ b.source := mem_chart_source E4 q
  have hF : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (fun y => σ (c.symm y)) z :=
    actualGammaComposite_contMDiffAt x d n hn g p z hz
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ c.target ∧ σ (c.symm y) ∈ b.source := by
    filter_upwards [c.open_target.mem_nhds hz,
      hF.continuousAt (b.open_source.mem_nhds hq)] with y hy hby
    exact ⟨hy,hby⟩
  obtain ⟨U,hUsub,hUopen,hzU⟩ := mem_nhds_iff.mp hnear
  have hφ : ContDiffOn ℝ ∞ φ U := by
    intro y hy
    exact (actualGammaChartMap_contDiffAt x d n hn g p q y
      (hUsub hy).1 (hUsub hy).2).contDiffWithinAt
  have hJ : ContDiffOn ℝ ∞ (fderiv ℝ φ) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hUopen).1 hφ).2
  have hA : ContDiffOn ℝ ∞ (fun y => capProductCoordinateForm x d n hn k α q (φ y)) U :=
    (hα q).comp hφ (fun y hy => b.map_source (hUsub hy).2)
  have hpull : ContDiffOn ℝ ∞
      (fun y => (capProductCoordinateForm x d n hn k α q (φ y)).compContinuousLinearMap
        (fderiv ℝ φ y)) U :=
    alternatingPullback_contDiffOn k
      (fun y => capProductCoordinateForm x d n hn k α q (φ y)) (fderiv ℝ φ) U hA hJ
  have hg := capProductGamma_coordinateForm_germ x d n hn k α g p q z hz hq
  have hpullAt : ContDiffAt ℝ ∞
      (fun y => (capProductCoordinateForm x d n hn k α q (φ y)).compContinuousLinearMap
        (fderiv ℝ φ y)) z := hpull.contDiffAt (hUopen.mem_nhds hzU)
  exact (hpullAt.congr_of_eventuallyEq hg).contDiffWithinAt

/-- The old RAW inverse-base map with its now-produced smoothness proof.
The coefficient carrier/connection/native action is not replaced. -/
def capProductGammaSmoothPullback (k : ℕ) (g : Multiplicative (ZMod n))
    (α : CapProductSmoothForm x d n hn k) : CapProductSmoothForm x d n hn k :=
  ⟨capProductGammaRawPullback x d n hn k g α.val,
    capProductGamma_preserves_smooth x d n hn k α.val α.property g⟩

/-- Commutation on the GENUINE SAME smooth-form subtype follows from
actual020 intrinsic value equality, not a newly assumed chain action. -/
theorem capProductGammaSmoothPullback_commutes_D (k : ℕ)
    (g : Multiplicative (ZMod n)) (α : CapProductSmoothForm x d n hn k) :
    capProductSmoothD x d n hn k (capProductGammaSmoothPullback x d n hn k g α) =
      capProductGammaSmoothPullback x d n hn (k + 1) g (capProductSmoothD x d n hn k α) := by
  apply Subtype.ext
  funext p
  exact capProductGamma_globalD_commute_pointwise x d n hn k α.val α.property g p

end KnotHolonomy.ContractRevision20261114.ActualCapProductGammaSmoothD075
