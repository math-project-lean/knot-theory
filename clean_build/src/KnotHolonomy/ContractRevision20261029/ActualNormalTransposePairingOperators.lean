import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarFlux
import KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateTensorUnits

/-! Bounded linear test pairings for the literal original transpose.
Exact constant-unit reconstruction identifies the SAME cutoff rough
covariant tensor with the scalar weak derivatives used in approximation.
No differentiability of the unknown occurs in this finite algebra. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTransposePairingOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeNormalCoverCovariantTensor NativeNormalChartVolume
open ActualNormalTransposeScalarFlux ActualNormalCoordinateTensorUnits ActualNormalWeakGreenData
open ActualNormalCovariantMaximalWeak ActualPhysicalTransposeJetMatrix

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

abbrev NormalTwoTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel

def actualCoordinateDerivativeTensor (df : Fin 4 → ℝ) (E : NormalOneTensor) : NormalTwoTensor :=
  ((∑ a : Fin 4, df a • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) a).smulRight E).uncurryLeft

theorem actualCoordinateDerivativeTensor_apply (df : Fin 4 → ℝ) (E : NormalOneTensor) (v w : Model 4) :
    actualCoordinateDerivativeTensor df E ![v,w] = (∑ a : Fin 4, v a*df a) • E (fun _ => w) := by
  have htail : Fin.tail ![v,w] = fun _ : Fin 1 => w := by
    funext j
    fin_cases j
    rfl
  simp [actualCoordinateDerivativeTensor,ContinuousLinearMap.uncurryLeft_apply,htail,mul_comm]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

def actualNormalJetPairingOperator (A : Model 4 → NormalOneTensor) (z : Model 4) :
    NormalTwoTensor →L[ℝ] ℝ :=
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
  ((nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z) •
    ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
      actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        (innerSL ℝ (A z (fun _ => L i))).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel ![L d,L r])

def actualNormalValuePairingOperator (G : Model 4 → NormalOneTensor) (z : Model 4) :
    NormalOneTensor →L[ℝ] ℝ :=
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
  ((nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z) •
    ∑ i : Fin 4, (innerSL ℝ (G z (fun _ => L i))).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel (fun _ => L i))

theorem actualNormalJetPairingOperator_apply (A : Model 4 → NormalOneTensor) (z : Model 4)
    (D : NormalTwoTensor) :
    actualNormalJetPairingOperator S hS s circle0 side anchor A z D =
      let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
      (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
        ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
          actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
            inner ℝ (A z (fun _ => L i)) (D ![L d,L r]) := by
  simp [actualNormalJetPairingOperator,ContinuousLinearMap.comp_apply]

theorem actualNormalValuePairingOperator_apply (G : Model 4 → NormalOneTensor) (z : Model 4)
    (T : NormalOneTensor) :
    actualNormalValuePairingOperator S hS s circle0 side anchor G z T =
      actualNormalTransposeScalarValue S hS s circle0 side anchor G T z := by
  simp [actualNormalValuePairingOperator,actualNormalTransposeScalarValue,ContinuousLinearMap.comp_apply]

theorem actualNormalJetPairingOperator_lower (A : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (z : Model 4) :
    actualNormalJetPairingOperator S hS s circle0 side anchor A z
      (actualReferenceCoverCovariantTensor S hS s (fun _ => E) z) =
        actualNormalTransposeScalarLower S hS s circle0 side anchor A E z := by
  rw [actualNormalJetPairingOperator_apply]
  rfl

theorem actualNormalJetPairingOperator_derivative (A : Model 4 → NormalOneTensor)
    (E : NormalOneTensor) (df : Fin 4 → ℝ) (z : Model 4) :
    actualNormalJetPairingOperator S hS s circle0 side anchor A z
      (actualCoordinateDerivativeTensor df E) =
        ∑ index : TransposeFluxIndex,
          actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index z * df index.2.2.2 := by
  rw [actualNormalJetPairingOperator_apply]
  simp only [actualCoordinateDerivativeTensor_apply,real_inner_smul_right,
    actualNormalTransposeScalarFlux,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem actualNormalCutoffCovariantTensor_expansion
    (T : Model 4 → NormalOneTensor) (D : Model 4 → NormalTwoTensor)
    (z : Model 4) (c : ℝ) (dc : Fin 4 → ℝ) :
    c • D z + actualCoordinateDerivativeTensor dc (T z) =
      ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
        (actualCoordinateDerivativeTensor
          (fun a => c*ASDDomains.coefficientBasis.repr (actualNormalWeakPartialVector S hS s T D a b z) out+
            dc a*ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out)
          (actualCoordinateOneUnit b out) +
        (c*ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out) •
          actualReferenceCoverCovariantTensor S hS s (fun _ => actualCoordinateOneUnit b out) z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  have he : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [he,ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,
    actualCoordinateDerivativeTensor_apply,
    actualNormalWeakCovariantTensor_expansion S hS s T D z (v 0) (v 1)]
  have ht : T z (fun _ => v 1) = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out •
        actualCoordinateOneUnit b out (fun _ => v 1) := by
    conv_lhs => rw [actualCoordinateOneTensor_expansion (T z)]
    simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,actualNormalOneValue]
  rw [ht]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply,actualCoordinateDerivativeTensor_apply,Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro out hout
  have hcoef : (∑ a : Fin 4, v 0 a *
      (c*ASDDomains.coefficientBasis.repr (actualNormalWeakPartialVector S hS s T D a b z) out+
        dc a*ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out)) =
      c*(∑ a : Fin 4, v 0 a*ASDDomains.coefficientBasis.repr
        (actualNormalWeakPartialVector S hS s T D a b z) out)+
      (∑ a : Fin 4, v 0 a*dc a)*ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      ring
    · apply Finset.sum_congr rfl
      intro a ha
      ring
  rw [hcoef]
  module

#print axioms actualCoordinateDerivativeTensor_apply
#print axioms actualNormalJetPairingOperator_apply
#print axioms actualNormalJetPairingOperator_derivative
#print axioms actualNormalCutoffCovariantTensor_expansion
end KnotHolonomy.ContractRevision20261029.ActualNormalTransposePairingOperators
end
