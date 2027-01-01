import KnotHolonomy.ContractRevision20261030.ActualReferencePairLogRows
import KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalLocalH1
import KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryLocalH1
import KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual corrected divergence source equals F + L f for the SAME
pair value and genuine target readout. The complete reference/LC lower
matrix is retained. The logarithmic matrix is derived from the original
Regular condition. The divergence correction has the PLUS sign from
finiteCorrectedSource. Thus L = -Log - B + div(A), smooth on the full
normal source / original common ordinary chart.

These are identities and coefficient smoothness, not new final Inputs.
They impose no higher Sobolev order on f or on the corrected source and
do not assert any global high-core admission or uniform estimate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairCoupledLowerMatrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains (coefficientDimension)
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualOrdinaryLowerRows ActualOrdinaryRowFormalIdentification ActualFormalTransposeFiniteFlux
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualRegularLogLocalMatrices
open ActualReferencePairNormalWeak ActualReferencePairOrdinaryWeak ActualReferencePairLogRows
open ActualReferencePairNormalLocalH1 ActualReferencePairOrdinaryLocalH1 ActualCoulombCoupledLowerGain

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferencePairNormalCoupledLowerMatrix
    (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin coefficientDimension) (j : Fin 4)
    (input : Fin coefficientDimension) (z : Model 4) : ℝ :=
  -actualNormalLogScalarMatrix S hphi s z0 r out j input z -
    actualNormalLowerScalarMatrix S hS s z0 r out j input z +
      ∑ d : Fin 4, fderiv ℝ (actualNormalScalarPrincipalCoefficient S s z0 r out j input d) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d)

def actualReferencePairOrdinaryCoupledLowerMatrix
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin coefficientDimension) (j : Fin 4)
    (input : Fin coefficientDimension) (z : Model 4) : ℝ :=
  -actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out j input z -
    actualOrdinaryLowerScalarMatrix S q z0 r out j input z +
      ∑ d : Fin 4, fderiv ℝ (actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input d) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d)

theorem actualReferencePairNormalCoupledLowerMatrix_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin coefficientDimension) (j : Fin 4) (input : Fin coefficientDimension) :
    ContDiffOn ℝ ∞ (actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0 r out j input)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply ((actualNormalLogScalarMatrix_contDiffOn S hphi hS s z0 r out j input).neg.sub
    (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out j input)).add
  apply ContDiffOn.sum
  intro d _
  exact ((actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out j input d).fderiv_of_isOpen
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    (by simp)).clm_apply contDiffOn_const

include hphi in
theorem actualReferencePairOrdinaryCoupledLowerMatrix_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin coefficientDimension) (j : Fin 4) (input : Fin coefficientDimension) :
    ContDiffOn ℝ ∞ (actualReferencePairOrdinaryCoupledLowerMatrix S q z0 r out j input)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  apply ((actualOrdinaryLogScalarMatrix_contDiffOn S hphi q z0 r out j input).neg.sub
    (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out j input)).add
  apply ContDiffOn.sum
  intro d _
  exact ((actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out j input d).fderiv_of_isOpen
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
    (by simp)).clm_apply contDiffOn_const

private theorem corrected_source_matrix_algebra
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (log b : ι → ℝ) (da : ι → κ → ℝ) (f : ι → ℝ) (F : ℝ) :
    (F - ∑ i, log i*f i) - (∑ i, b i*f i) + (∑ i, ∑ d, da i d*f i) =
      F + ∑ i, (-log i-b i+∑ d, da i d)*f i := by
  simp only [add_mul,sub_mul,neg_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

theorem actualReferencePairNormalCorrectedSource_coupled_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume.restrict P, ∀ r out,
      actualReferencePairNormalCorrectedSource S hS hphi D0 s z0 x out r z =
        coupledLowerSource (actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0)
          (actualReferencePairNormalForcing S hS D0 s z0 x)
          (actualReferencePairNormalValue S hS D0 s z0 x) r out z := by
  filter_upwards [actualReferencePairNormalSource_forcing_log_ae S hS hphi
    D0 q0 s z0 hz0 P hP hPU x] with z hz
  intro r out
  simp only [actualReferencePairNormalCorrectedSource,finiteCorrectedSource,
    coupledLowerSource,actualReferencePairNormalCoupledLowerMatrix]
  rw [hz r out]
  exact corrected_source_matrix_algebra
    (fun i : Fin 4 × Fin coefficientDimension => actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2 z)
    (fun i d => fderiv ℝ (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2 d) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d))
    (fun i => actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2 z)
    (actualReferencePairNormalForcing S hS D0 s z0 x r out z)

theorem actualReferencePairOrdinaryCorrectedSource_coupled_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (x : actualReferencePairSpace S D0) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ r out,
      actualReferencePairOrdinaryCorrectedSource S hS hphi D0 q z0 x out r z =
        coupledLowerSource (actualReferencePairOrdinaryCoupledLowerMatrix S q z0)
          (actualReferencePairOrdinaryForcing S hS D0 q z0 x)
          (actualReferencePairOrdinaryValue S hS D0 q z0 x) r out z := by
  filter_upwards [actualReferencePairOrdinarySource_forcing_log_ae S hS hphi
    D0 q z0 hz0 x] with z hz
  intro hzU r out
  simp only [actualReferencePairOrdinaryCorrectedSource,finiteCorrectedSource,
    coupledLowerSource,actualReferencePairOrdinaryCoupledLowerMatrix]
  rw [hz hzU r out]
  exact corrected_source_matrix_algebra
    (fun i : Fin 4 × Fin coefficientDimension =>
      actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out i.1 i.2 z)
    (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2 z)
    (fun i d => fderiv ℝ (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2 d) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d))
    (fun i => actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2 z)
    (actualReferencePairOrdinaryForcing S hS D0 q z0 x r out z)

#print axioms actualReferencePairNormalCoupledLowerMatrix_contDiffOn
#print axioms actualReferencePairOrdinaryCoupledLowerMatrix_contDiffOn
#print axioms actualReferencePairNormalCorrectedSource_coupled_ae
#print axioms actualReferencePairOrdinaryCorrectedSource_coupled_ae
end KnotHolonomy.ContractRevision20261030.ActualReferencePairCoupledLowerMatrix
end
