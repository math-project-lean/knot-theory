import KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity

/-!
A genuine fixed bundle chart gives a continuous normal-fiber map on a
physical neighborhood of its center. The neighborhood and one continuous
matrix field are constructed from the original global smooth sections.
No smoothness of a rough tensor, global core approximation, or measurable
preferred-frame inverse is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.NormalFiberChartNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldLiftRegularity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

private theorem continuousColumnSum {X W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    (L : ι → W →L[ℝ] ℝ) (v : ι → X → W) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun x => ∑ i : ι, (L i).smulRight (v i x)) := by
  apply continuous_finsetSum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ W W (L i)).continuous.comp (hv i)

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : Geometry E) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

/-- One continuous field on the actual off-axis covering agrees with the
literal fiber map from the SAME fixed bundle chart on a genuine physical
neighborhood. Only the original smooth-bundle and orbifold-frame laws are
used. In particular the tensor to which this map will be applied may be
rough. -/
theorem actualFiberChart_continuous_near (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let O : TopologicalSpace.Opens (Model 4) :=
      ⟨OffAxisSource (G := G) nu C.chart, C.offAxis_open⟩
    ∃ U : Set (ASDGeometry.Complement G), IsOpen U ∧ a ∈ U ∧
      U ⊆ (trivializationAt AdjointModel (Fiber E) a).baseSet ∧
      ∃ Q : O → AdjointModel →L[ℝ] AdjointModel, Continuous Q ∧
        ∀ z : O, coverPoint nu C.chart z ∈ U →
          actualOrbifoldFiberChartMap E J C a z = Q z := by
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) nu C.chart, C.offAxis_open⟩
  let e := trivializationAt AdjointModel (Fiber E) a
  let b := ASDDomains.coefficientBasis
  obtain ⟨σ, hσ, hσnear⟩ := exists_globalBundleConstants (n := 4)
    (M := ASDGeometry.Complement G) AdjointModel (V := Fiber E) a
    (b : Fin ASDDomains.coefficientDimension → AdjointModel)
  have hσsmooth (i : Fin ASDDomains.coefficientDimension) : SmoothSection E J (σ i) := hσ i
  let L (i : Fin ASDDomains.coefficientDimension) : AdjointModel →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap
  let Q (z : O) : AdjointModel →L[ℝ] AdjointModel :=
    ∑ i : Fin ASDDomains.coefficientDimension,
      (L i).smulRight (C.fiberIsometry z (σ i (coverPoint nu C.chart z)))
  have hQ : Continuous Q := continuousColumnSum L
    (fun i (z : O) => C.fiberIsometry z (σ i (coverPoint nu C.chart z)))
    (fun i => (actualOrbifoldLift_contMDiff E J C (σ i) (hσsmooth i)).continuous)
  obtain ⟨U, hUsub, hU, haU⟩ := mem_nhds_iff.mp hσnear
  refine ⟨U, hU, haU, fun x hx => (hUsub hx).1, Q, hQ, ?_⟩
  intro z hz
  have hcol (i : Fin ASDDomains.coefficientDimension) :
      e.symmL ℝ (coverPoint nu C.chart z) (b i) = σ i (coverPoint nu C.chart z) := by
    rw [← (hUsub hz).2 i,
      ← e.continuousLinearMapAt_apply_of_mem ℝ (hUsub hz).1,
      e.symmL_continuousLinearMapAt (hUsub hz).1]
  apply ContinuousLinearMap.ext
  intro A
  have hsum : C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) A) =
      ∑ i : Fin ASDDomains.coefficientDimension,
        b.repr A i • C.fiberIsometry z (σ i (coverPoint nu C.chart z)) := by
    calc
      C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) A) =
          C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z)
            (∑ i : Fin ASDDomains.coefficientDimension, b.repr A i • b i)) :=
        congrArg (fun v => C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) v))
          (b.sum_repr A).symm
      _ = _ := by simp only [map_sum, map_smul, hcol]
  simpa only [Q, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    actualOrbifoldFiberChartMap_apply] using hsum

#print axioms actualFiberChart_continuous_near

end KnotHolonomy.ContractRevision20261021.NormalFiberChartNeighborhood
