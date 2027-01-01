import KnotHolonomy.ContractRevision20261029.ActualNormalTransposePairingOperators
import KnotHolonomy.ContractRevision20261029.ActualWeakFluxPrescribedTests

set_option synthInstance.maxHeartbeats 1000000

/-! Literal oneform transpose Green identity for the SAME prescribed
weak covariant tensor. The actual scalar graph approximants and original
coefficient-basis reconstruction prove both absolute L1 pairings and
retain the complete covariant cutoff tensor. No separate H1 or density
assumption is required. The original maximal caller is supplied next. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTransposeH1Tests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeNormalCoverCovariantTensor
open ActualSupportedEndSuspension ActualNormalTransposeScalarFlux ActualNormalCoordinateTensorUnits
open ActualNormalWeakGreenData ActualNormalTransposePairingOperators ActualWeakFluxPrescribedTests
open ActualWeakFluxH1Tests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalCovariantCutoffTensor (eta : Model 4 → ℝ)
    (T : Model 4 → NormalOneTensor) (D : Model 4 → NormalTwoTensor) (z : Model 4) : NormalTwoTensor :=
  eta z • D z + actualCoordinateDerivativeTensor
    (fun a => fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 4) ℝ a)) (T z)

theorem actualNormalTranspose_prescribed_tensor_test
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (A G : Model 4 → NormalOneTensor)
    (hA : ∀ P, IsCompact P → P ⊆ U → MemLp A 2 (volume.restrict P))
    (hG : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P))
    (hweak : ∀ (E : NormalOneTensor) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, actualNormalTransposeScalarSource S hS s circle0 side anchor A G E z*test z) =
        -(∑ index : TransposeFluxIndex, ∫ z,
          actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index z*
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2)))
    (T : Model 4 → NormalOneTensor) (D : Model 4 → NormalTwoTensor)
    (hdata : actualNormalOneWeakGreenData S hS s U T D)
    (eta : Model 4 → ℝ) (heta : ContDiff ℝ ∞ eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ U) :
    Integrable (fun z => actualNormalValuePairingOperator S hS s circle0 side anchor G z (eta z • T z)) ∧
      Integrable (fun z => actualNormalJetPairingOperator S hS s circle0 side anchor A z
        (actualNormalCovariantCutoffTensor eta T D z)) ∧
      (∫ z, actualNormalJetPairingOperator S hS s circle0 side anchor A z
        (actualNormalCovariantCutoffTensor eta T D z)) =
        -(∫ z, actualNormalValuePairingOperator S hS s circle0 side anchor G z (eta z • T z)) := by
  let I := Fin 4 × Fin ASDDomains.coefficientDimension
  let E (j : I) := actualCoordinateOneUnit j.1 j.2
  let f (j : I) (z : Model 4) := ASDDomains.coefficientBasis.repr (actualNormalOneValue T j.1 z) j.2
  let df (j : I) (a : Fin 4) (z : Model 4) :=
    ASDDomains.coefficientBasis.repr (actualNormalWeakPartialVector S hS s T D a j.1 z) j.2
  let flux (j : I) := actualNormalTransposeScalarFlux S hS s circle0 side anchor A (E j)
  let source (j : I) := actualNormalTransposeScalarSource S hS s circle0 side anchor A G (E j)
  let lower (j : I) := actualNormalTransposeScalarLower S hS s circle0 side anchor A (E j)
  let value (j : I) := actualNormalTransposeScalarValue S hS s circle0 side anchor G (E j)
  let dcut (j : I) (a : Fin 4) (z : Model 4) := eta z*df j a z+
    fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 4) ℝ a)*f j z
  let jet (j : I) (z : Model 4) := (∑ index : TransposeFluxIndex, flux j index z*dcut j index.2.2.2 z)+
    lower j z*(eta z*f j z)
  have hcoef (j : I) := actualNormalTranspose_scalar_coefficients_locallyL2 S hS s circle0 side anchor
    U hUc hUtail A G (E j) hA hG
  have hw (j : I) := actualLocalFlux_compact_prescribed_test
    (fun index : TransposeFluxIndex => index.2.2.2) U hU (flux j) (source j)
    (hcoef j).1 (hcoef j).2.2.2 (hweak (E j)) eta heta hceta hseta
    (f j) (df j) (hdata.1 j.1 j.2) (fun a => hdata.2.1 a j.1 j.2)
      (fun a => hdata.2.2 a j.1 j.2)
  have hcf (j : I) : MemLp (fun z => eta z*f j z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U (f j) eta (hdata.1 j.1 j.2) (tsupport eta) hceta hseta
      heta.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hcfs (j : I) : support (fun z => eta z*f j z) ⊆ tsupport eta := by
    intro z hz
    by_contra hh
    exact hz (by change eta z*f j z=0; rw [image_eq_zero_of_notMem_tsupport hh,zero_mul])
  have hlo (j : I) : Integrable (fun z => lower j z*(eta z*f j z)) :=
    actualSupportedLocalL2_pairing_integrable (tsupport eta) (isClosed_tsupport eta).measurableSet
      (lower j) _ ((hcoef j).2.1 (tsupport eta) hceta hseta) (hcf j) (hcfs j)
  have hval (j : I) : Integrable (fun z => value j z*(eta z*f j z)) := by
    apply ((hw j).1.sub (hlo j)).congr
    filter_upwards [] with z
    dsimp only [source,value,lower,actualNormalTransposeScalarSource,Pi.sub_apply]
    ring
  have hjet (j : I) : Integrable (jet j) :=
    (integrable_finsetSum Finset.univ (fun index _ => (hw j).2.1 index)).add (hlo j)
  have hvpoint : (fun z => actualNormalValuePairingOperator S hS s circle0 side anchor G z (eta z • T z)) =
      fun z => ∑ j : I, value j z*(eta z*f j z) := by
    funext z
    rw [map_smul,actualCoordinateOneTensor_expansion (T z)]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro out hout
    dsimp only [value,E,f,actualNormalOneValue]
    rw [actualNormalValuePairingOperator_apply]
    ring
  have hjpoint : (fun z => actualNormalJetPairingOperator S hS s circle0 side anchor A z
      (actualNormalCovariantCutoffTensor eta T D z)) = fun z => ∑ j : I, jet j z := by
    funext z
    rw [actualNormalCovariantCutoffTensor,
      actualNormalCutoffCovariantTensor_expansion S hS s T D z]
    simp only [map_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro out hout
    dsimp only [jet,flux,lower,E,f,df,dcut]
    rw [map_add,map_smul,smul_eq_mul,actualNormalJetPairingOperator_derivative,
      actualNormalJetPairingOperator_lower]
    ring
  have hunit (j : I) : (∫ z, jet j z) = -(∫ z, value j z*(eta z*f j z)) := by
    have he := (hw j).2.2
    have hsrc : (fun z => source j z*(eta z*f j z)) =
        fun z => value j z*(eta z*f j z)+lower j z*(eta z*f j z) := by
      funext z
      dsimp only [source,value,lower,actualNormalTransposeScalarSource]
      ring
    rw [hsrc,integral_add (hval j) (hlo j)] at he
    change (∫ z, (∑ index : TransposeFluxIndex, flux j index z*dcut j index.2.2.2 z)+
      lower j z*(eta z*f j z)) = _
    rw [integral_add (integrable_finsetSum Finset.univ (fun index _ => (hw j).2.1 index)) (hlo j),
      integral_finsetSum Finset.univ (fun index _ => (hw j).2.1 index)]
    linarith only [he]
  rw [hvpoint,hjpoint]
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hval j),
    integrable_finsetSum Finset.univ (fun j _ => hjet j),?_⟩
  rw [integral_finsetSum Finset.univ (fun j _ => hjet j),
    integral_finsetSum Finset.univ (fun j _ => hval j),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => hunit j)

#print axioms actualNormalTranspose_prescribed_tensor_test
end KnotHolonomy.ContractRevision20261029.ActualNormalTransposeH1Tests
end
