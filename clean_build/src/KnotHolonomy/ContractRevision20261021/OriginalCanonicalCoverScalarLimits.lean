import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
import KnotHolonomy.ContractRevision20261020.NativeWeakProductFromSmoothLimits

/-! Public scalar convergence of the SAME actual core normal-cover jet
sequence and its literal derivatives. This permits products to use ONE
common sequence; no independently selected derivative approximation is
introduced. -/
/-! E21 SOURCE CANDIDATE. All scalar values and derivatives refer to the
SAME canonical E21 tensor family and ONE given actual core sequence.
Each vector has its own measurability proof. Compact L2-times-L2 test
limits are not promoted to L2 convergence of the product itself.
No old vector MemLp, global L4 or reverse density is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance e21CoverScalarLimitsMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance e21CoverScalarLimitsBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem originalCore_canonicalCoverScalar_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val)) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    Tendsto (fun N => eLpNorm
      (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out-
        canonicalCoverScalarCoefficient S hS s degree k u j index out) 2
      (volume.restrict P)) atTop (𝓝 0) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hc := originalCoreCoverTensorJet_canonical_L2_tendsto S hS q₀ s
    degree k sequence u hconv P hP hPU j
  have hmem := canonicalCoverTensor_memLp S hS q₀ s P hP hPU degree k u j
  exact nativeModelScalarTensorCoefficient_tendsto_L2 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (volume.restrict P) (fun N => originalCoreCoverTensorJet S hS s degree k (sequence N) j.val)
    (canonicalCoverTensor S hS s degree k u j)
    (fun N => (originalCoreCoverTensorJet_memLp S hS q₀ s P hP hPU
      degree k (sequence N) j).aestronglyMeasurable)
    hmem.aestronglyMeasurable hc index out

include hS in
theorem originalCore_canonicalCoverScalarPartial_L2_tendsto
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val))
    (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    Tendsto (fun N => eLpNorm
      ((fun z => fderiv ℝ (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i))-
        canonicalCoverScalarPartial S hS s degree k u j i index out) 2
      (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hc := originalCoreCoverTensorJetPartial_canonical_L2_tendsto S hS q₀ s
    degree k sequence u hconv P hP hPU j i index
  let L : AdjointModel →L[ℝ] ℝ := (KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.coord out).toContinuousLinearMap
  have hpartialMem := canonicalCoverTensorPartial_memLp S hS q₀ s degree k u j i index P hP hPU
  have hprojection := nativeContinuousLinearMap_Lp_tendsto (volume.restrict P) 2 L atTop
    (fun N => originalCoreCoverTensorJetPartial S hS s degree k (sequence N) j.val i index)
    (canonicalCoverTensorPartial S hS s degree k u j i index)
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
  have heq := nativeModelScalarTensorCoefficient_fderiv KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) z hdiff i index out
  exact congrArg (fun a : ℝ => a-
    canonicalCoverScalarPartial S hS s degree k u j i index out z) heq.symm

include hS in
/-- The literal scalar product of two SAME canonical cover jets has
the product weak derivative of their SAME actual scalar partials. -/
theorem originalSobolev_canonicalCoverScalar_product_test_identity
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j l : Fin k) (i : Fin 4)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (index' : Fin (tensorRank degree l.val) → Fin 4) (out' : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (hsub : tsupport test ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ z, (canonicalCoverScalarPartial S hS s degree k u j i index out z*
        canonicalCoverScalarCoefficient S hS s degree k u l.castSucc index' out' z+
      canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out z*
        canonicalCoverScalarPartial S hS s degree k u l i index' out' z)*test z) =
      -(∫ z, (canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out z*
        canonicalCoverScalarCoefficient S hS s degree k u l.castSucc index' out' z)*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_sequence S degree k u
  let fN := fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out
  let gN := fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (originalCoreCoverTensorJet S hS s degree k (sequence N) l.val) index' out'
  have hfN (N : ℕ) : ContDiffOn ℝ ∞ (fN N) U :=
    nativeModelScalarTensorCoefficient_contDiffOn KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U _
      (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) j.val).1 index out
  have hgN (N : ℕ) : ContDiffOn ℝ ∞ (gN N) U :=
    nativeModelScalarTensorCoefficient_contDiffOn KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U _
      (originalCoreCoverTensorJet_spec S hS s degree k (sequence N) l.val).1 index' out'
  exact nativeLocalWeak_product_of_smooth_limits U
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart) fN gN
    (canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out)
    (canonicalCoverScalarCoefficient S hS s degree k u l.castSucc index' out')
    (canonicalCoverScalarPartial S hS s degree k u j i index out)
    (canonicalCoverScalarPartial S hS s degree k u l i index' out')
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hfN hgN
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv j.castSucc index out)
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv l.castSucc index' out')
    (originalCore_canonicalCoverScalarPartial_L2_tendsto S hS q₀ s degree k sequence u hconv j i index out)
    (originalCore_canonicalCoverScalarPartial_L2_tendsto S hS q₀ s degree k sequence u hconv l i index' out')
    test htest hcompact hsub

#print axioms originalCore_canonicalCoverScalar_L2_tendsto
#print axioms originalCore_canonicalCoverScalarPartial_L2_tendsto
#print axioms originalSobolev_canonicalCoverScalar_product_test_identity
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
