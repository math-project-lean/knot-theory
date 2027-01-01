import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
import KnotHolonomy.ContractRevision20261020.NativeWeakProductFromSmoothLimits

/-! Public scalar convergence of the SAME actual core normal-cover jet
sequence and its literal derivatives. This permits products to use ONE
common sequence; no independently selected derivative approximation is
introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeOriginalCanonicalCoverLimits
open NativeCanonicalCoverPartials NativeOriginalCoreCoverJets NativeOriginalCoreCoverLp
open NativeOriginalCoreCoverPartialLp NativeModelScalarCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCoverScalarLimitsMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCoverScalarLimitsBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem originalCore_canonicalCoverScalar_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val)) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    Tendsto (fun N => eLpNorm
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
        (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out-
        nativeCanonicalCoverScalarCoefficient S s degree k u.val j index out) 2
      (volume.restrict P)) atTop (𝓝 0) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hc := originalCoreCoverTensorJet_tendsto_canonical S hS q₀ s P hP hPU
    degree k sequence u.val hconv j
  exact nativeModelScalarTensorCoefficient_tendsto_L2 ASDDomains.coefficientBasis
    (volume.restrict P) (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val)
    (nativeCanonicalCoverJet S s degree k u.val j)
    (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hPU
      degree k (sequence N) j).aestronglyMeasurable)
    hc.1.aestronglyMeasurable hc.2 index out

include hS in
theorem originalCore_canonicalCoverScalarPartial_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val))
    (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    Tendsto (fun N => eLpNorm
      ((fun z => fderiv ℝ (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
          (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i))-
        nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out) 2
      (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hc := originalCoreCoverTensorJetPartial_tendsto_canonical S hS q₀ s P hP hPU
    degree k sequence u.val hconv j i index
  let L : AdjointModel →L[ℝ] ℝ := (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap
  have hpartialMem := originalSobolev_canonicalCoverJetPartial_memLp S hS q₀ s degree k u j i index P hP hPU
  have hprojection := nativeContinuousLinearMap_Lp_tendsto (volume.restrict P) 2 L atTop
    (fun N => originalCoreCoverTensorJetPartial S hS s degree k (sequence N) j.val i index)
    (nativeCanonicalCoverJetPartial S hS s degree k u.val j i index)
    (fun N => (originalCoreCoverTensorJetPartial_memLp S hS q₀ s P hP hPU
      degree k (sequence N) j.val (by omega) i index).aestronglyMeasurable)
    hpartialMem.aestronglyMeasurable hc
  apply hprojection.congr
  intro N
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  have hFN := (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).1
  have hdiff : DifferentiableAt ℝ (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) z :=
    ((hFN z (hPU hz)).contDiffAt (hU.mem_nhds (hPU hz))).differentiableAt (by simp)
  have heq := nativeModelScalarTensorCoefficient_fderiv ASDDomains.coefficientBasis
    (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) z hdiff i index out
  exact congrArg (fun a : ℝ => a-
    nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out z) heq.symm

include hS in
/-- The literal scalar product of two SAME canonical cover jets has
the product weak derivative of their SAME actual scalar partials. -/
theorem originalSobolev_canonicalCoverScalar_product_test_identity
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j l : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (index' : Fin (tensorRank degree l.val) → Fin 4) (out' : Fin ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (hsub : tsupport test ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ z, (nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out z*
        nativeCanonicalCoverScalarCoefficient S s degree k u.val l.castSucc index' out' z+
      nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out z*
        nativeCanonicalCoverScalarPartial S hS s degree k u.val l i index' out' z)*test z) =
      -(∫ z, (nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out z*
        nativeCanonicalCoverScalarCoefficient S s degree k u.val l.castSucc index' out' z)*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_approximation S degree k u
  let fN := fun N => nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
    (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out
  let gN := fun N => nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
    (originalCoreCoverTensorJet S hS s degree k (sequence N) l.val) index' out'
  have hfN (N : ℕ) : ContDiffOn ℝ ∞ (fN N) U :=
    nativeModelScalarTensorCoefficient_contDiffOn ASDDomains.coefficientBasis U _
      (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).1 index out
  have hgN (N : ℕ) : ContDiffOn ℝ ∞ (gN N) U :=
    nativeModelScalarTensorCoefficient_contDiffOn ASDDomains.coefficientBasis U _
      (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) l.val).1 index' out'
  exact nativeLocalWeak_product_of_smooth_limits U
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart) fN gN
    (nativeCanonicalCoverScalarCoefficient S s degree k u.val j.castSucc index out)
    (nativeCanonicalCoverScalarCoefficient S s degree k u.val l.castSucc index' out')
    (nativeCanonicalCoverScalarPartial S hS s degree k u.val j i index out)
    (nativeCanonicalCoverScalarPartial S hS s degree k u.val l i index' out')
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hfN hgN
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv j.castSucc index out)
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv l.castSucc index' out')
    (originalCore_canonicalCoverScalarPartial_L2_tendsto S hS q₀ s degree k sequence u hconv j i index out)
    (originalCore_canonicalCoverScalarPartial_L2_tendsto S hS q₀ s degree k sequence u hconv l i index' out')
    test htest hcompact hsub

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
