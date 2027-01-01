import KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexRadial
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-! The literal punctured complex plane retracts to the SAME positive
unit circle used by the original two clocks. The positive radial scale
is supplied explicitly, without a homology-generator premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexEquiv001
open SourceContractiblePairBoundary SourcePuncturedComplexRadial

def puncturedCircleScale (z : complexPuncturedPair.snd) (t : I) : ℝ :=
  (1-(t:ℝ))*‖z.val‖⁻¹+(t:ℝ)

theorem puncturedCircleScale_pos (z : complexPuncturedPair.snd) (t : I) :
    0<puncturedCircleScale z t := by
  have hn:0<‖z.val‖:=norm_pos_iff.mpr (punctured_ne_zero z)
  by_cases ht:(t:ℝ)=1
  · simp [puncturedCircleScale,ht]
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)) (inv_pos.mpr hn))
      t.property.1

theorem puncturedCircleRetract_value (z : complexPuncturedPair.snd) :
    (unitCircleInclusion (puncturedRadial z)).val=‖z.val‖⁻¹ • z.val := by
  change z.val / (‖z.val‖:ℂ)=‖z.val‖⁻¹ • z.val
  simp [div_eq_mul_inv,Complex.real_smul,mul_comm]

def puncturedCircleRadialHomotopy :
    (unitCircleInclusion.comp puncturedRadial).Homotopy
      (ContinuousMap.id complexPuncturedPair.snd) where
  toFun q:=⟨puncturedCircleScale q.2 q.1 • q.2.val,
    smul_ne_zero (puncturedCircleScale_pos q.2 q.1).ne' (punctured_ne_zero q.2)⟩
  continuous_toFun:=by
    have hz:Continuous (fun q:I×complexPuncturedPair.snd=>q.2.val):=
      continuous_subtype_val.comp continuous_snd
    have ht:Continuous (fun q:I×complexPuncturedPair.snd=>(q.1:ℝ)):=
      continuous_subtype_val.comp continuous_fst
    have hi:Continuous (fun q:I×complexPuncturedPair.snd=>‖q.2.val‖⁻¹):=
      hz.norm.inv₀ (fun q=>norm_ne_zero_iff.mpr (punctured_ne_zero q.2))
    exact ((((continuous_const.sub ht).mul hi).add ht).smul hz).subtype_mk _
  map_zero_left z:=by
    apply Subtype.ext
    change puncturedCircleScale z 0 • z.val=(unitCircleInclusion (puncturedRadial z)).val
    rw [puncturedCircleRetract_value]
    simp [puncturedCircleScale]
  map_one_left z:=by
    apply Subtype.ext
    change puncturedCircleScale z 1 • z.val=z.val
    simp [puncturedCircleScale]

def puncturedCircleHomotopyEquiv :
    ContinuousMap.HomotopyEquiv complexPuncturedPair.snd Circle where
  toFun:=puncturedRadial
  invFun:=unitCircleInclusion
  left_inv:=⟨puncturedCircleRadialHomotopy⟩
  right_inv:=by rw [puncturedRadial_unitCircleInclusion]

theorem puncturedCircleHomotopyEquiv_forward :
    puncturedCircleHomotopyEquiv.toFun=puncturedRadial := rfl

#print axioms puncturedCircleHomotopyEquiv
end KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexEquiv001
