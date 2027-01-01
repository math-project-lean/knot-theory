import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT06
import CT07RealSignatureAlgebra

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open Set Topology Function CategoryTheory AlgebraicTopology DifferentialGeometry.Topology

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
attribute [local instance] quotientTopology

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

namespace CT07IntrinsicRealForm

/-- The entire realification of integral middle homology of the original X. -/
abbrev FullRealMiddle := ℝ ⊗[ℤ] Habs ℤ (Xp x d S.completion)

variable {x d n S} (D : CT06Data x d n S)

/-- Bundle the intrinsic positive cap-inverse/forget/evaluate Q_X itself as a
bilinear form. CT06's inverse comparison proves linearity; its inverse is not
the definition of this form. -/
def integralForm (T : TopologyData d.disk) (hT : T.Conditions) :
    LinearMap.BilinForm ℤ (Habs ℤ (Xp x d S.completion)) where
  toFun a := {
    toFun := fun b => D.form T hT a b
    map_add' := by
      intro b c
      simp [D.form_via_inclusion_inverse, map_add]
    map_smul' := by
      intro r b
      simp [D.form_via_inclusion_inverse, map_smul]
  }
  map_add' := by
    intro a b
    ext c
    simp [D.form_via_inclusion_inverse, map_add]
  map_smul' := by
    intro r a
    ext b
    simp [D.form_via_inclusion_inverse, map_smul]

@[simp]
theorem integralForm_apply (T : TopologyData d.disk) (hT : T.Conditions)
    (a b : Habs ℤ (Xp x d S.completion)) :
    integralForm D T hT a b = D.form T hT a b := rfl

/-- The original full real form is the universal scalar extension of Q_X. -/
def realForm (T : TopologyData d.disk) (hT : T.Conditions) :
    LinearMap.BilinForm ℝ (FullRealMiddle x d n S) :=
  CT07RealSignatureAlgebra.realification (integralForm D T hT)

@[simp]
theorem realForm_tmul (T : TopologyData d.disk) (hT : T.Conditions)
    (a b : ℝ) (h k : Habs ℤ (Xp x d S.completion)) :
    realForm D T hT (a ⊗ₜ[ℤ] h) (b ⊗ₜ[ℤ] k) =
      a * b * (D.form T hT h k : ℝ) := by
  simp [realForm]

/-- Literal original cap-inverse/forget/evaluation readback on generators. -/
theorem realForm_intrinsic (T : TopologyData d.disk) (hT : T.Conditions)
    (h k : Habs ℤ (Xp x d S.completion)) :
    realForm D T hT ((1 : ℝ) ⊗ₜ[ℤ] h) ((1 : ℝ) ⊗ₜ[ℤ] k) =
      (CT06AbsoluteEvaluation.absoluteEvaluate (Xp x d S.completion)
        ((forgetTwo (Xp x d S.completion)).hom (D.capInverse T hT h)) k : ℝ) := by
  rw [realForm_tmul, D.form_intrinsic]
  simp

/-- The function underlying the entire scalar-extended bilinear form. -/
def fullPairing (T : TopologyData d.disk) (hT : T.Conditions) :
    FullRealMiddle x d n S → FullRealMiddle x d n S → ℝ :=
  fun h k => realForm D T hT h k

/-- Signature on the whole scalar-extended middle homology of actual X. -/
def sigmaX (T : TopologyData d.disk) (hT : T.Conditions) : ℤ :=
  CT07RealSignatureAlgebra.fullSignature (fullPairing D T hT)

end CT07IntrinsicRealForm
end KnotHolonomy.ContractRevision20261117.SourceForward0306
