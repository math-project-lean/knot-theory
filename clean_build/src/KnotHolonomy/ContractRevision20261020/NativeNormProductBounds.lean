import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorLp

/-! The two exact Holder estimates needed by the original derivative
budget: L4 times L4 and L2 times Linfinity, both into the SAME global L2
space. The functions may take values in different actual jet spaces. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory
open scoped ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeNormProductBounds
variable {X A B : Type*} [MeasurableSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  (mu : Measure X) (a : X → A) (b : X → B)
  (ha : AEStronglyMeasurable a mu) (hb : AEStronglyMeasurable b mu)
include ha hb

theorem nativeNormProduct_eLpNorm_two_le_four :
    eLpNorm (fun x => ‖a x‖ * ‖b x‖) 2 mu ≤ eLpNorm a 4 mu * eLpNorm b 4 mu := by
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹+(4 : ℝ≥0)⁻¹=(2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),ENNReal.coe_ofNat] using h⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) ha.norm hb.norm
  have heq : ((fun x => ‖a x‖) • (fun x => ‖b x‖)) = (fun x => ‖a x‖ * ‖b x‖) := by
    funext x
    exact smul_eq_mul _ _
  rw [heq] at h
  simpa only [eLpNorm_norm a ha,eLpNorm_norm b hb] using h

theorem nativeNormProduct_eLpNorm_two_le_top :
    eLpNorm (fun x => ‖a x‖ * ‖b x‖) 2 mu ≤ eLpNorm a 2 mu * eLpNorm b ⊤ mu := by
  letI : ENNReal.HolderTriple (2 : ℝ≥0∞) ⊤ 2 := ⟨by simp⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := ⊤) (r := 2) ha.norm hb.norm
  have heq : ((fun x => ‖a x‖) • (fun x => ‖b x‖)) = (fun x => ‖a x‖ * ‖b x‖) := by
    funext x
    exact smul_eq_mul _ _
  rw [heq] at h
  simpa only [eLpNorm_norm a ha,eLpNorm_norm b hb] using h

theorem nativeNormProduct_memLp_two_of_four
    (ha4 : MemLp a 4 mu) (hb4 : MemLp b 4 mu) :
    MemLp (fun x => ‖a x‖ * ‖b x‖) 2 mu :=
  (nativeNormProduct_eLpNorm_two_le_four mu a b ha hb).trans_lt
    (ENNReal.mul_lt_top ha4.eLpNorm_lt_top hb4.eLpNorm_lt_top)

theorem nativeNormProduct_memLp_two_of_top
    (ha2 : MemLp a 2 mu) (hbtop : MemLp b ⊤ mu) :
    MemLp (fun x => ‖a x‖ * ‖b x‖) 2 mu :=
  (nativeNormProduct_eLpNorm_two_le_top mu a b ha hb).trans_lt
    (ENNReal.mul_lt_top ha2.eLpNorm_lt_top hbtop.eLpNorm_lt_top)

end KnotHolonomy.ContractRevision20261020.NativeNormProductBounds
