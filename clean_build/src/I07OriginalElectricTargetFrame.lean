import I07ElectricSelfDualAlgebra
import I07OriginalHodgeElectricBlock
import I07OriginalLocalMetric
import I07OriginalLocalAdjoint

/-! The actual target frame is obtained by restricting the constant scalar
and electric-coefficient readout to the original self-dual fibre. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalElectricTargetFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open I07OriginalFullCoverHodge I07ElectricSelfDualAlgebra
open NativeChartLocalization I07OriginalLocalAtlas

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

theorem electricMagneticBlock_action
    (z : Model 4) (v : Fin 3 → AdjointModel) :
    I07ElectricSelfDualAlgebra.electricMagneticBlock AdjointModel
        (star S s AdjointModel z) v =
      nativeCoefficientMatrixAction
        (I07OriginalHodgeElectricBlock.electricMagneticBlock S s z) v := by
  funext j
  change coefficients AdjointModel (star S s AdjointModel z
    (magneticLift AdjointModel v)) (Fin.castAdd 3 j) = _
  rw [coefficients_star, coefficients_magneticLift]
  simp only [nativeCoefficientMatrixAction]
  rw [Fin.sum_univ_add (a := 3) (b := 3)]
  simp only [Fin.addCases_left, Fin.addCases_right, smul_zero, Finset.sum_const_zero, zero_add]
  rfl

theorem original_block_bijective (z : Model 4) :
    Function.Bijective
      (I07ElectricSelfDualAlgebra.electricMagneticBlock AdjointModel
        (star S s AdjointModel z)) := by
  constructor
  · intro v w h
    rw [electricMagneticBlock_action, electricMagneticBlock_action] at h
    exact I07OriginalHodgeElectricBlock.block_action_injective S s z h
  · intro v
    refine ⟨nativeCoefficientMatrixAction
      (I07OriginalHodgeElectricBlock.electricMagneticBlock S s z)⁻¹ v, ?_⟩
    rw [electricMagneticBlock_action]
    exact I07OriginalHodgeElectricBlock.block_inverse_action S s z v

variable (hS : S.GeometryConditions)

abbrev Fibre (i : (atlas S s).Chart) (x : (atlas S s).domain i) :=
  genuineTargetFibre (I07OriginalLocalHodge.hodge S s hS)
    (I07OriginalLocalMetric.metric S s hS) (I07OriginalLocalAdjoint.adjoint S s) i x

def targetElectricLinear (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    Fibre S s hS i x →ₗ[ℝ] (AdjointModel × (Fin 3 → AdjointModel)) where
  toFun p := (p.1, electric AdjointModel p.2.val)
  map_add' p q := by
    apply Prod.ext
    · rfl
    · exact map_add (electric AdjointModel) _ _
  map_smul' c p := by
    apply Prod.ext
    · rfl
    · exact map_smul (electric AdjointModel) c _

theorem targetElectricLinear_bijective
    (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    Function.Bijective (targetElectricLinear S s hS i x) := by
  have hbij := electric_bijective_on_fixed AdjointModel (star S s AdjointModel x.val)
    (star_involution S s AdjointModel x.val x.property) (original_block_bijective S s x.val)
  constructor
  · intro p q hpq
    change (p.1, electric AdjointModel p.2.val) =
      (q.1, electric AdjointModel q.2.val) at hpq
    apply Prod.ext
    · exact congrArg (fun r : AdjointModel × (Fin 3 → AdjointModel) => r.1) hpq
    · apply Subtype.ext
      have he : electric AdjointModel p.2.val = electric AdjointModel q.2.val :=
        congrArg Prod.snd hpq
      exact congrArg Subtype.val
        (hbij.1 (a₁ := ⟨p.2.val, p.2.property⟩) (a₂ := ⟨q.2.val, q.2.property⟩) he)
  · intro p
    obtain ⟨T, hT⟩ := hbij.2 p.2
    exact ⟨(p.1, ⟨T.val, T.property⟩), Prod.ext rfl hT⟩

/-- A genuine continuous linear equivalence on the actual metric target.
Only its frame is newly selected; the fibre, metric and Hodge star are original. -/
def targetElectricEquiv (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    Fibre S s hS i x ≃L[ℝ] (AdjointModel × (Fin 3 → AdjointModel)) := by
  letI : FiniteDimensional ℝ (Fibre S s hS i x) :=
    FiniteDimensional.of_injective (targetElectricLinear S s hS i x)
      (targetElectricLinear_bijective S s hS i x).1
  exact (LinearEquiv.ofBijective (targetElectricLinear S s hS i x)
    (targetElectricLinear_bijective S s hS i x)).toContinuousLinearEquiv

@[simp] theorem targetElectricEquiv_apply
    (i : (atlas S s).Chart) (x : (atlas S s).domain i) (p : Fibre S s hS i x) :
    targetElectricEquiv S s hS i x p = (p.1, electric AdjointModel p.2.val) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalElectricTargetFrame
