import KnotHolonomy.ContractRevision20261020.NativeOrbifoldLiftRegularity
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
import KnotHolonomy.ContractRevision20261020.NativeGlobalBundleConstants

/-! The original normal frame relative to one genuine fixed adjoint
chart is continuous off-axis. A finite family of actual global smooth
sections, equal to that chart's basis near its center, gives its columns.
No regularity of a point-dependent preferred-frame selector is assumed. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeOrbifoldLiftRegularity NativeOrbifoldBaseDifferential

private theorem nativeContinuousColumnSum {Z W : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    (L : ι → W →L[ℝ] ℝ) (v : ι → Z → W) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun z => ∑ i : ι, (L i).smulRight (v i z)) := by
  apply continuous_finsetSum
  intro i hi
  exact (ContinuousLinearMap.smulRightL ℝ W W (L i)).continuous.comp (hv i)

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : Geometry E) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

def actualOrbifoldFiberChartMap (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) nu C.chart) : AdjointModel →L[ℝ] AdjointModel := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle
  exact (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((trivializationAt AdjointModel (Fiber E) a).symmL ℝ (coverPoint nu C.chart z))

theorem actualOrbifoldFiberChartMap_apply (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) nu C.chart) (A : AdjointModel) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    actualOrbifoldFiberChartMap E J C a z A = C.fiberIsometry z
      ((trivializationAt AdjointModel (Fiber E) a).symmL ℝ (coverPoint nu C.chart z) A) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle
  rfl

theorem actualOrbifoldFiberChartMap_continuousAt_center
    (z₀ : OffAxisSource (G := G) nu C.chart) :
    let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) nu C.chart,C.offAxis_open⟩
    ContinuousAt (fun z : O => actualOrbifoldFiberChartMap E J C (coverPoint nu C.chart z₀) z)
      (z₀ : O) := by
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) nu C.chart,C.offAxis_open⟩
  let a := coverPoint nu C.chart z₀
  let e := trivializationAt AdjointModel (Fiber E) a
  let b := ASDDomains.coefficientBasis
  obtain ⟨σ,hσ,hσnear⟩ := exists_globalBundleConstants (n := 4)
    (M := ASDGeometry.Complement G) AdjointModel (V := Fiber E) a
    (b : Fin ASDDomains.coefficientDimension → AdjointModel)
  have hσsmooth (i : Fin ASDDomains.coefficientDimension) : SmoothSection E J (σ i) := hσ i
  let L (i : Fin ASDDomains.coefficientDimension) : AdjointModel →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap
  let Q (z : O) : AdjointModel →L[ℝ] AdjointModel :=
    ∑ i : Fin ASDDomains.coefficientDimension,
      (L i).smulRight (C.fiberIsometry z (σ i (coverPoint nu C.chart z)))
  have hQ : Continuous Q := nativeContinuousColumnSum L
    (fun i (z : O) => C.fiberIsometry z (σ i (coverPoint nu C.chart z)))
    (fun i => (actualOrbifoldLift_contMDiff E J C (σ i) (hσsmooth i)).continuous)
  have hbase := (coverPoint_contMDiff E C).continuous.continuousAt (x := (z₀ : O))
  have hnear : ∀ᶠ z : O in 𝓝 (z₀ : O),
      coverPoint nu C.chart z ∈ e.baseSet ∧
        ∀ i, (e ⟨coverPoint nu C.chart z,σ i (coverPoint nu C.chart z)⟩).2 = b i :=
    hbase.eventually hσnear
  apply hQ.continuousAt.congr
  filter_upwards [hnear] with z hz
  apply ContinuousLinearMap.ext
  intro A
  have hcol (i : Fin ASDDomains.coefficientDimension) :
      e.symmL ℝ (coverPoint nu C.chart z) (b i) = σ i (coverPoint nu C.chart z) := by
    rw [← hz.2 i,← e.continuousLinearMapAt_apply_of_mem ℝ hz.1,
      e.symmL_continuousLinearMapAt hz.1]
  have hsum : C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) A) =
      ∑ i : Fin ASDDomains.coefficientDimension,
        b.repr A i • C.fiberIsometry z (σ i (coverPoint nu C.chart z)) := by
    calc
      C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) A) =
          C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z)
            (∑ i : Fin ASDDomains.coefficientDimension, b.repr A i • b i)) :=
        congrArg (fun v => C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) v))
          (b.sum_repr A).symm
      _ = _ := by simp only [map_sum,map_smul,hcol]
  simpa only [Q,L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,actualOrbifoldFiberChartMap_apply]
      using hsum.symm

#print axioms actualOrbifoldFiberChartMap_continuousAt_center

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
