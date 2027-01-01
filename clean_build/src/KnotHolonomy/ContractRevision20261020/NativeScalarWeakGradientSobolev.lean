import KnotHolonomy.ContractRevision20261020.NativeScalarWeakLocalSobolev
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevEnergy

/-! The compact-test Sobolev estimate uses the SAME actual differential
as one linear map, and hence the same scalar-plus-gradient L2 energy. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeLocalSobolevEnergy

theorem nativeScalarCompactTest_gradient_L4_bound (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧
      ∀ (f : Model 4 → ℝ) (D : Model 4 → Model 4 →L[ℝ] ℝ)
        (hf : MemLp f 2 volume) (hD : MemLp D 2 volume),
      (∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        (∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
          -(∫ z, D z (EuclideanSpace.basisFun (Fin 4) ℝ i)*test z)) →
      eLpNorm f 4 (volume.restrict C) ≤ L*(eLpNorm f 2 volume+eLpNorm D 2 volume) := by
  obtain ⟨L,hL,hbound⟩ := nativeScalarCompactTest_L4_compact_bound C hC
  refine ⟨L*5,ENNReal.mul_ne_top hL (by norm_num),?_⟩
  intro f D hf hD hweak
  let g := fun i z => D z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hmeas (i : Fin 4) : AEStronglyMeasurable (g i) volume := by
    have hc : Continuous (fun A : Model 4 →L[ℝ] ℝ => A (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
      continuous_id.clm_apply continuous_const
    exact hc.comp_aestronglyMeasurable hD.aestronglyMeasurable
  have hpoint (i : Fin 4) : ∀ᵐ z ∂volume, ‖g i z‖ ≤ ‖D z‖ :=
    Eventually.of_forall (fun z => by
      have h := (D z).le_opNorm (EuclideanSpace.basisFun (Fin 4) ℝ i)
      simpa only [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i,mul_one] using h)
  have hg (i : Fin 4) : MemLp (g i) 2 volume := hD.of_le (hmeas i) (hpoint i)
  have hgi (i : Fin 4) : eLpNorm (g i) 2 volume ≤ eLpNorm D 2 volume :=
    eLpNorm_mono_ae (hmeas i) (hpoint i)
  have hsum : eLpNorm f 2 volume+∑ i, eLpNorm (g i) 2 volume ≤
      5*(eLpNorm f 2 volume+eLpNorm D 2 volume) := by
    calc
      _ ≤ (eLpNorm f 2 volume+eLpNorm D 2 volume)+
          ∑ _i : Fin 4, (eLpNorm f 2 volume+eLpNorm D 2 volume) :=
        add_le_add (le_add_right le_rfl)
          (Finset.sum_le_sum (fun i _ => (hgi i).trans (le_add_left le_rfl)))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  exact (hbound f g hf hg hweak).trans (by
    simpa only [mul_assoc] using mul_le_mul_right hsum L)

theorem nativeScalarCompactTest_gradient_energy_bound (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ (f : Model 4 → ℝ) (D : Model 4 → Model 4 →L[ℝ] ℝ)
        (hf : MemLp f 2 volume) (hD : MemLp D 2 volume),
      (∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        (∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
          -(∫ z, D z (EuclideanSpace.basisFun (Fin 4) ℝ i)*test z)) →
      (∫⁻ z in C, ‖f z‖ₑ^4) ≤ L*(∫⁻ z, ‖f z‖ₑ^2+‖D z‖ₑ^2)^2 := by
  obtain ⟨L,hL,hbound⟩ := nativeScalarCompactTest_gradient_L4_bound C hC
  refine ⟨16*L^4,nativeLocalEnergyConstant_lt_top L (lt_top_iff_ne_top.mpr hL),?_⟩
  intro f D hf hD hweak
  have h := nativeLocalEnergy_bound_of_L4_norm_bound volume f D
    hf.aestronglyMeasurable hD.aestronglyMeasurable C univ L
    (by simpa only [Measure.restrict_univ] using hbound f D hf hD hweak)
  simpa only [Measure.restrict_univ,setLIntegral_univ] using h

end KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
