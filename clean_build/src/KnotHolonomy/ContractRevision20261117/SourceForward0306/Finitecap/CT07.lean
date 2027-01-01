import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT02
import CT07IntrinsicRealForm

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open Set Topology Function CategoryTheory AlgebraicTopology DifferentialGeometry.Topology Module

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
open CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalRawCapExtension
open CT06LiteralGlobalPaddingHomotopy CT06IntersectionPreservation
open CT06OriginalAbsoluteForgetSquare CT06NativeEvaluation CT06AbsoluteEvaluation
open CT07RealSignatureAlgebra CT07IntrinsicRealForm
attribute [local instance] quotientTopology

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

namespace CT07Construction
variable {x d n S} (D2 : CT02Data x d n S) (D6 : CT06Data x d n S)

/-- The same original integral exceptional basis, mapped by literal W→X. -/
def integralBasis : Basis (ActualDoublePoint d.disk) ℤ (Habs ℤ (Xp x d S.completion)) :=
  D2.exceptionalBasis.map D6.inclusionIso.toLinearEquiv

theorem integralBasis_literal (y : ActualDoublePoint d.disk) :
    integralBasis D2 D6 y =
      (literalPush ℤ x d S.completion).hom (exceptionalClass d.disk y) := by
  change D6.inclusionIso.hom.hom (D2.exceptionalBasis y) = _
  rw [D6.inclusionIso_hom, D2.exceptionalBasis_apply]

/-- Realification of the entire original integral basis, with its literal
inclusions unchanged. This is a basis of all real middle homology. -/
def realBasis : Basis (ActualDoublePoint d.disk) ℝ (FullRealMiddle x d n S) :=
  (integralBasis D2 D6).baseChange ℝ

theorem realBasis_literal (y : ActualDoublePoint d.disk) :
    realBasis D2 D6 y = (1 : ℝ) ⊗ₜ[ℤ]
      (literalPush ℤ x d S.completion).hom (exceptionalClass d.disk y) := by
  simp only [realBasis, Basis.baseChange_apply, integralBasis, Basis.map_apply]
  change (1 : ℝ) ⊗ₜ[ℤ] D6.inclusionIso.hom.hom (D2.exceptionalBasis y) = _
  rw [D6.inclusionIso_hom, D2.exceptionalBasis_apply]

theorem integralBasis_pairing (T : TopologyData d.disk) (hT : T.Conditions)
    (y z : ActualDoublePoint d.disk) :
    integralForm D6 T hT (integralBasis D2 D6 y) (integralBasis D2 D6 z) =
      T.pairing (exceptionalClass d.disk y) (exceptionalClass d.disk z) := by
  change D6.form T hT (D6.inclusionIso.hom.hom (D2.exceptionalBasis y))
    (D6.inclusionIso.hom.hom (D2.exceptionalBasis z)) = _
  rw [D6.inclusionIso_isometry, D2.exceptionalBasis_apply, D2.exceptionalBasis_apply]

/-- Congruence of the full scalar-extended intrinsic Q_X with the literal
original exceptional real pairing, for the original arbitrary T/hT. -/
theorem full_real_congruence (T : TopologyData d.disk) (hT : T.Conditions)
    (a b : ActualDoublePoint d.disk → ℝ) :
    realForm D6 T hT ((realBasis D2 D6).equivFun.symm a)
        ((realBasis D2 D6).equivFun.symm b) =
      ExceptionalPairing.realPairing d.disk T.pairing a b := by
  change realification (integralForm D6 T hT)
    (((integralBasis D2 D6).baseChange ℝ).equivFun.symm a)
    (((integralBasis D2 D6).baseChange ℝ).equivFun.symm b) = _
  rw [realified_basis_gram]
  simp only [integralBasis_pairing, ExceptionalPairing.realPairing]

include D2 in
theorem positiveIndex_eq (T : TopologyData d.disk) (hT : T.Conditions) :
    sSup (signDimensions (0 < ·) (fullPairing D6 T hT)) =
      ExceptionalPairing.positiveIndex d.disk T.pairing := by
  rw [signDimensions_congr (0 < ·)
    (ExceptionalPairing.realPairing d.disk T.pairing) (fullPairing D6 T hT)
    (realBasis D2 D6).equivFun.symm (full_real_congruence D2 D6 T hT)]
  rfl

include D2 in
theorem negativeIndex_eq (T : TopologyData d.disk) (hT : T.Conditions) :
    sSup (signDimensions (· < 0) (fullPairing D6 T hT)) =
      ExceptionalPairing.negativeIndex d.disk T.pairing := by
  rw [signDimensions_congr (· < 0)
    (ExceptionalPairing.realPairing d.disk T.pairing) (fullPairing D6 T hT)
    (realBasis D2 D6).equivFun.symm (full_real_congruence D2 D6 T hT)]
  rfl

include D2 in
/-- Literal whole-space signature conclusion, in the original convention. -/
theorem signature_eq (T : TopologyData d.disk) (hT : T.Conditions) :
    sigmaX D6 T hT = ExceptionalPairing.signature d.disk T.pairing := by
  unfold sigmaX fullSignature ExceptionalPairing.signature
  rw [positiveIndex_eq D2 D6, negativeIndex_eq D2 D6]

end CT07Construction

/-- Original CT07 material output: actual exceptional basis realification,
full intrinsic real intersection form congruence, and literal signature.
The fixed CT02 and CT06 constructors provide its parents on the same x,d,S. -/
structure CT07Data where
  realBasis : Basis (ActualDoublePoint d.disk) ℝ (FullRealMiddle x d n S)
  realBasis_exact : realBasis = CT07Construction.realBasis
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)
  realBasis_literal : ∀ y, realBasis y = (1 : ℝ) ⊗ₜ[ℤ]
    (literalPush ℤ x d S.completion).hom (exceptionalClass d.disk y)
  full_congruence : ∀ (T : TopologyData d.disk) (hT : T.Conditions)
      (a b : ActualDoublePoint d.disk → ℝ),
    realForm (actual_CT06Data_fromRaw x d n S) T hT (realBasis.equivFun.symm a)
      (realBasis.equivFun.symm b) = ExceptionalPairing.realPairing d.disk T.pairing a b
  positive_index : ∀ (T : TopologyData d.disk) (hT : T.Conditions),
    sSup (signDimensions (0 < ·) (fullPairing (actual_CT06Data_fromRaw x d n S) T hT)) =
      ExceptionalPairing.positiveIndex d.disk T.pairing
  negative_index : ∀ (T : TopologyData d.disk) (hT : T.Conditions),
    sSup (signDimensions (· < 0) (fullPairing (actual_CT06Data_fromRaw x d n S) T hT)) =
      ExceptionalPairing.negativeIndex d.disk T.pairing
  signature : ∀ (T : TopologyData d.disk) (hT : T.Conditions),
    sigmaX (actual_CT06Data_fromRaw x d n S) T hT =
      ExceptionalPairing.signature d.disk T.pairing

/-- All original CT07 fields from the verified original CT02 and CT06
producers, without a basis, signature or congruence as a new assumption. -/
def actual_CT07Data_fromRaw : CT07Data x d n S where
  realBasis := CT07Construction.realBasis
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)
  realBasis_exact := rfl
  realBasis_literal := CT07Construction.realBasis_literal
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)
  full_congruence := CT07Construction.full_real_congruence
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)
  positive_index := CT07Construction.positiveIndex_eq
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)
  negative_index := CT07Construction.negativeIndex_eq
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)
  signature := CT07Construction.signature_eq
    (actual_CT02Data_fromRaw x d n S) (actual_CT06Data_fromRaw x d n S)

/-- Export in the literal original signature definition. -/
theorem actual_CT07_original_signature (T : TopologyData d.disk) (hT : T.Conditions) :
    CT07IntrinsicRealForm.sigmaX (actual_CT06Data_fromRaw x d n S) T hT =
      ExceptionalPairing.signature d.disk T.pairing :=
  (actual_CT07Data_fromRaw x d n S).signature T hT

#print axioms actual_CT07Data_fromRaw
#print axioms actual_CT07_original_signature
end KnotHolonomy.ContractRevision20261117.SourceForward0306
