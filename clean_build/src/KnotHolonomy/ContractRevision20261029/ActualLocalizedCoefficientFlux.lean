import KnotHolonomy.ContractRevision20261020.NativeRealL2PhysicalMultiplication
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevFour

/-! Exact freezing of a localized variable flux. The SAME real L2
unknown is used in every term. The compact defect has the required
frozen-minus-variable sign, and no derivative of the unknown is assumed.
All L2 and temperate multiplier requirements are supplied internally. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualLocalizedCoefficientFlux
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ}

theorem actualLocalizedFlux_value_memLp
    (U : Set (Model n)) (f : Model n → ℝ) (hf : LocallyL2 U f)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hcc : HasCompactSupport chi) (hcU : tsupport chi ⊆ U) :
    MemLp (fun z => chi z*f z) 2 volume := by
  exact nativeLocallyL2_compact_mul_memLp U f chi hf (tsupport chi) hcc hcU
    hchi.continuous.continuousOn (fun _ hz => image_eq_zero_of_notMem_tsupport hz)

theorem actualLocalizedFlux_coefficient_memLp
    (U : Set (Model n)) (f c : Model n → ℝ) (hf : LocallyL2 U f)
    (hc : ContinuousOn c U) (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hcc : HasCompactSupport chi) (hcU : tsupport chi ⊆ U) :
    MemLp (fun z => chi z*(c z*f z)) 2 volume := by
  exact actualLocalizedFlux_value_memLp U (fun z => c z*f z)
    (nativeLocallyL2_mul_continuousOn U f c hf hc) chi hchi hcc hcU

/-- Splitting the literal localized flux yields the frozen constant
part plus the exact compact principal defect, without dropping a term. -/
theorem actualLocalizedCoefficient_distribution_split
    (U : Set (Model n)) (hU : IsOpen U) (f c : Model n → ℝ)
    (hf : LocallyL2 U f) (hc : ContDiffOn ℝ ∞ c U)
    (x₀ : Model n) (chi psi : Model n → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hcc : HasCompactSupport chi)
    (hcU : tsupport chi ⊆ U) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi) (hpU : tsupport psi ⊆ U)
    (hpchi : ∀ z ∈ tsupport chi, psi z = 1) :
    let hu := actualLocalizedFlux_value_memLp U f hf chi hchi hcc hcU
    let hcf := actualLocalizedFlux_coefficient_memLp U f c hf hc.continuousOn chi hchi hcc hcU
    (c x₀ : ℂ) • nativeRealL2Distribution (fun z => chi z*f z) hu =
      nativeRealL2Distribution (fun z => chi z*(c z*f z)) hcf +
        smulLeftCLM ℂ (fun z => ((psi z*(c x₀-c z) : ℝ) : ℂ))
          (nativeRealL2Distribution (fun z => chi z*f z) hu) := by
  dsimp only
  let delta : Model n → ℝ := fun z => psi z*(c x₀-c z)
  have hd : ContDiff ℝ ∞ delta :=
    nativeLocalCutoff_contDiff U hU (fun z => c x₀-c z)
      (contDiffOn_const.sub hc) psi hpsi hpU
  have hdc : HasCompactSupport delta := hpc.mul_right
  have hdt : (fun z => (delta z : ℂ)).HasTemperateGrowth :=
    (hdc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp hd)
  have hu := actualLocalizedFlux_value_memLp U f hf chi hchi hcc hcU
  have hcf := actualLocalizedFlux_coefficient_memLp U f c hf hc.continuousOn chi hchi hcc hcU
  have hdf0 := nativeLocallyL2_compact_mul_memLp U f (fun z => delta z*chi z) hf
    (tsupport chi) hcc hcU (hd.continuous.mul hchi.continuous).continuousOn
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  have hdf : MemLp (fun z => delta z*(chi z*f z)) 2 volume := by
    simpa only [mul_assoc] using hdf0
  have hpoint (z : Model n) : c x₀*(chi z*f z) =
      chi z*(c z*f z) + delta z*(chi z*f z) := by
    by_cases hz : z ∈ tsupport chi
    · simp only [delta,hpchi z hz,one_mul]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hz]
      ring
  have hid := nativeRealL2Distribution_ae_congr
    (fun z => c x₀*(chi z*f z))
    ((fun z => chi z*(c z*f z)) + (fun z => delta z*(chi z*f z)))
    (hu.const_mul (c x₀)) (hcf.add hdf) (Eventually.of_forall hpoint)
  rw [nativeRealL2Distribution_const_mul (c x₀) (fun z => chi z*f z) hu,
    nativeRealL2Distribution_add (fun z => chi z*(c z*f z))
      (fun z => delta z*(chi z*f z)) hcf hdf,
    nativeRealL2Distribution_mul_temperate delta (fun z => chi z*f z) hdt hu hdf] at hid
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (c x₀)
    (nativeRealL2Distribution (fun z => chi z*f z) hu)).symm.trans hid

#print axioms actualLocalizedFlux_value_memLp
#print axioms actualLocalizedFlux_coefficient_memLp
#print axioms actualLocalizedCoefficient_distribution_split
end KnotHolonomy.ContractRevision20261029.ActualLocalizedCoefficientFlux
end
