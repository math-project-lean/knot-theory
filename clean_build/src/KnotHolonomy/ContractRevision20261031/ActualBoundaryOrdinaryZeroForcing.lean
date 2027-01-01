import KnotHolonomy.ContractRevision20261031.ActualScalarNormalZeroForcing
import KnotHolonomy.ContractRevision20261029.ActualSignedOrdinaryFiniteFlux
import KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain

/-!
The original ordinary signed suspension, with all its connection/LC
lower terms. On a true time plateau its actual forcing is zero AE by
transporting the SAME boundary Hilbert zero through the original end
measure and the original chart. No pointwise convention for Lp zero is
used, and no normal-chart coverage is assumed.
SOURCE_ONLY until matching native and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryOrdinaryZeroForcing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricVolume NativeEndParameterGeometry NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualSupportedEndSource ActualSignedOrdinaryFiniteFlux
open ActualOrdinaryLowerRows ActualOrdinaryRowFormalIdentification ActualOrdinaryMaximalL2
open ActualFormalTransposeFiniteFlux
open KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain
open ActualScalarNormalZeroForcing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualBoundaryOrdinaryLowerMatrix
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  -actualOrdinaryLowerScalarMatrix S q z0 r out j input z +
    ∑ d : Fin 4, fderiv ℝ (actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input d) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d)

theorem actualBoundaryOrdinaryLowerMatrix_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualBoundaryOrdinaryLowerMatrix S q z0 r out j input)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  apply (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out j input).neg.add
  apply ContDiffOn.sum
  intro d _
  exact ((actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out j input d).fderiv_of_isOpen
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
    (by simp)).clm_apply contDiffOn_const

theorem actualSignedOrdinaryCoulombSource_coupled
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    actualSignedOrdinaryCoulombSource S q z0 c circle0 side anchor u w chi chiTime out r z =
      coupledLowerSource (actualBoundaryOrdinaryLowerMatrix S q z0)
        (actualOrdinaryScalarSourceRows S q z0
          (actualSignedEndScalarSource S c side anchor u w chi chiTime)
          (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime))
        (fun j input => actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi input j)
        r out z := by
  simp only [actualSignedOrdinaryCoulombSource,finiteCorrectedSource,coupledLowerSource,
    actualBoundaryOrdinaryLowerMatrix,add_mul,neg_mul,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib]
  ring

include hS in
theorem actualSignedEndOrdinarySourceRows_zero_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hpatch : ∀ z ∈ U, ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
      nativeProductEndPoint S.completion side p = (extChartAt (𝓡 4) q).symm z ∧
      chiTime p.2.val = 0) :
    ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      actualOrdinaryScalarSourceRows S q z0
        (actualSignedEndScalarSource S c side anchor u 0 chi chiTime)
        (actualSignedEndTwoSource S c circle0 side anchor u 0 chi chiTime) r out
        =ᵐ[volume.restrict U] (fun _ => 0) := by
  have hb := actualBoundaryZero_tail_ae S hS circle0 side
  have hchart := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    AdjointModel (V := Fiber S.bundle) hS.volume _).mp hb q
  intro r out
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hchart] with z hz
  intro hzU
  obtain ⟨p,hpt,hbase,hct⟩ := hpatch z hzU
  have hw := hz (hUc hzU) (show (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side
    from ⟨p,hpt,hbase⟩) p hbase
  have hs := actualSignedEndSources_zero_of_forcing S hS c circle0 side anchor u 0 chi chiTime
    p hpt hct hw
  rw [hbase] at hs
  have hzq := hUc hzU
  have hcoeff {degree : ℕ} (T : CovariantTensor S.bundle degree)
      (hT : T ((extChartAt (𝓡 4) q).symm z) = 0) (index : Fin degree → Fin 4) :
      tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q index out z = 0 := by
    unfold tensorCoefficient
    rw [hT,ContinuousMultilinearMap.zero_apply,
      (trivializationAt AdjointModel (Fiber S.bundle) q).apply_eq_prod_continuousLinearEquivAt
        ℝ ((extChartAt (𝓡 4) q).symm z) hzq.2 0,map_zero]
    change ASDDomains.coefficientBasis.repr 0 out = 0
    simp only [map_zero,Finsupp.zero_apply]
  have h0 := hcoeff _ hs.1 Fin.elim0
  have h2 := fun i j => hcoeff _ hs.2 ![i,j]
  fin_cases r <;> simp only [actualOrdinaryScalarSourceRows,h0,h2,neg_zero,mul_zero,
    Finset.sum_const_zero,Fin.cases_zero,Fin.cases_succ] <;> rfl

#print axioms actualBoundaryOrdinaryLowerMatrix_contDiffOn
#print axioms actualSignedOrdinaryCoulombSource_coupled
#print axioms actualSignedEndOrdinarySourceRows_zero_ae
end KnotHolonomy.ContractRevision20261031.ActualBoundaryOrdinaryZeroForcing
end
