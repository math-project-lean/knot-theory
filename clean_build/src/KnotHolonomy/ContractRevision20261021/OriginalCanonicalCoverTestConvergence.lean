import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverScalarLimits
import KnotHolonomy.ContractRevision20261020.NativeCompactTestConvergence

/-! The SAME original core approximation converges in every compact
linear and quadratic full-cover test pairing. These statements use the
already proved literal core/canonical scalar L2 limits, on every compact
subset of the full source, including the normal axis. -/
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

local instance e21CoverTestMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance e21CoverTestBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem originalCore_coverScalar_locallyL2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (originalCoreCoverTensorJet S hS s degree k a j.val) index out) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro C hC hCU
  exact nativeModelScalarTensorCoefficient_memLp KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (volume.restrict C) _
    (originalCoreCoverTensorJet_memLp S hS q₀ s C hC hCU degree k a j) index out

theorem originalCore_canonicalCoverScalar_testConvergence
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val)) (j : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    nativeCompactTestConvergence (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out)
      (canonicalCoverScalarCoefficient S hS s degree k u j index out) :=
  nativeCompactTestConvergence_of_L2 _ _ _
    (fun N => originalCore_coverScalar_locallyL2 S hS q₀ s degree k (sequence N) j index out)
    (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u j index out)
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv j index out)

theorem originalCore_canonicalCoverScalar_product_testConvergence
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u.val)) (j l : Fin (k+1))
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (index' : Fin (tensorRank degree l.val) → Fin 4) (out' : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    nativeCompactTestConvergence (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (fun N z => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (originalCoreCoverTensorJet S hS s degree k (sequence N) j.val) index out z*
        nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (originalCoreCoverTensorJet S hS s degree k (sequence N) l.val) index' out' z)
      (fun z => canonicalCoverScalarCoefficient S hS s degree k u j index out z*
        canonicalCoverScalarCoefficient S hS s degree k u l index' out' z) :=
  nativeCompactTestConvergence_product_of_L2 _ _ _ _ _
    (fun N => originalCore_coverScalar_locallyL2 S hS q₀ s degree k (sequence N) j index out)
    (fun N => originalCore_coverScalar_locallyL2 S hS q₀ s degree k (sequence N) l index' out')
    (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u j index out)
    (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u l index' out')
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv j index out)
    (originalCore_canonicalCoverScalar_L2_tendsto S hS q₀ s degree k sequence u hconv l index' out')

#print axioms originalCore_coverScalar_locallyL2
#print axioms originalCore_canonicalCoverScalar_testConvergence
#print axioms originalCore_canonicalCoverScalar_product_testConvergence
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
