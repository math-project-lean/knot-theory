import KnotHolonomy.ContractRevision20261029.ActualBandCoverEvaluation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Quantitative summability for the SAME original unweighted completion.
The admitted Regular profile only locates the existing smooth bands.
Their literal width-two supports have uniformly finite overlap, so the
actual band Linfinity sizes are square summable. In particular their
products with restricted L2 energies of an actual field are summable.
No spectral gap, nonlinear decay, or infinite axis-L1 conclusion is an
input or asserted here. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualRegularBandSummability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261020.NativeCountableSobolevGluing
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.ContractRevision20261029.ActualRegularBandLinfty
open KnotHolonomy.ContractRevision20261029.ActualBandCoverEvaluation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The actual band supports, shifted by consecutive integers, have at
most four-fold overlap. This is derived from their fixed numerical bump. -/
theorem actualBand_integer_overlap (c0 : ℝ)
    (q : ASDGeometry.Complement S.completion) :
    (∑' n : ℕ, (actualBandRegion S (delta := delta) (phi := phi) (c0+n)).indicator
      (fun _ => (1 : ℝ≥0∞)) q) ≤ 4 := by
  let M := max (delta false) (delta true)
  let tau := fun q : ASDGeometry.Complement S.completion =>
    max 0 (-Real.log (phi q)-c0-M-2)
  have hsub (n : ℕ) : actualBandRegion S (delta := delta) (phi := phi) (c0+n) ⊆
      nativeExpandedTimeSlab tau n := by
    intro x hx
    obtain ⟨hl,hu⟩ := bandBump_support_bounds M _ hx
    change (n : ℝ)-1 ≤ max 0 (-Real.log (phi x)-c0-M-2) ∧
      max 0 (-Real.log (phi x)-c0-M-2) ≤ (n : ℝ)+2
    constructor
    · apply le_trans _ (le_max_right _ _)
      linarith
    · apply max_le
      · positivity
      · linarith
  apply le_trans (ENNReal.tsum_le_tsum (fun n => ?_))
    (nativeExpandedTimeSlab_overlap_le_four tau (fun _ => le_max_left _ _) q)
  by_cases hq : q ∈ actualBandRegion S (delta := delta) (phi := phi) (c0+n)
  · simp only [indicator_of_mem hq,indicator_of_mem (hsub n hq),le_refl]
  · rw [indicator_of_notMem hq]
    exact bot_le

include hphi in
/-- The same restricted L2 energies, with the actual original measure,
are summable by the just-proved geometric overlap. -/
theorem actualBand_L2_energy_tsum_le {Y : Type*} [NormedAddCommGroup Y]
    (f : ASDGeometry.Complement S.completion → Y) (hf : MemLp f 2 S.measure)
    (c0 : ℝ) :
    (∑' n : ℕ, (eLpNorm f 2 (S.measure.restrict
      (actualBandRegion S (delta := delta) (phi := phi) (c0+n))))^2) ≤
      4 * (eLpNorm f 2 S.measure)^2 := by
  have heq (m : Measure (ASDGeometry.Complement S.completion))
      (hm : AEStronglyMeasurable f m) :
      (eLpNorm f 2 m)^2 = ∫⁻ x, ‖f x‖ₑ^2 ∂m := by
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hm)
  simp_rw [heq _ hf.aestronglyMeasurable.restrict,heq _ hf.aestronglyMeasurable]
  apply nativePatchEnergy_tsum_le_of_overlap S.measure _
    (fun n => actualBandRegion_measurable S hphi (c0+n)) _ _ 4
    (ae_of_all _ (actualBand_integer_overlap S c0))
  simpa only [ENNReal.rpow_two] using hf.aestronglyMeasurable.enorm.pow_const (2 : ℝ)

include hphi in
theorem actualBand_L2_square_summable {Y : Type*} [NormedAddCommGroup Y]
    (f : ASDGeometry.Complement S.completion → Y) (hf : MemLp f 2 S.measure)
    (c0 : ℝ) :
    Summable (fun n : ℕ => (eLpNorm f 2 (S.measure.restrict
      (actualBandRegion S (delta := delta) (phi := phi) (c0+n)))).toReal^2) := by
  have hh := actualBand_L2_energy_tsum_le S hphi f hf c0
  have hfin : (∑' n : ℕ, (eLpNorm f 2 (S.measure.restrict
      (actualBandRegion S (delta := delta) (phi := phi) (c0+n))))^2) ≠ ⊤ := by
    apply ne_of_lt (hh.trans_lt _)
    have hF := hf.eLpNorm_lt_top
    finiteness
  simpa only [ENNReal.toReal_pow] using ENNReal.summable_toReal hfin

include hS hphi in
/-- The original unweighted configuration's actual localized essential
suprema are square summable, strengthening the already closed limit-zero. -/
theorem actualBand_configuration_square_summable
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Summable (fun n : ℕ => (actualBandConfigurationSize S (delta := delta) (phi := phi) a
      (actualBandStart S hS hphi+n))^2) := by
  let c0 := actualBandStart S hS hphi
  let B (i : Fin (S.order-1+1)) (n : ℕ) :=
    (eLpNorm (a.val i : ASDGeometry.Complement S.completion → _) 2
      (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) (c0+n)))).toReal
  obtain ⟨C,hC,hbound⟩ := actualBand_sobolev_Linfty_bound S hS hphi 1 (S.order-1)
    (by have := hS.order_admissible; omega)
  have hb (i : Fin (S.order-1+1)) : Summable (fun n : ℕ => (B i n)^2) :=
    actualBand_L2_square_summable S hphi _ (Lp.memLp (a.val i)) c0
  have hsum : Summable (fun n : ℕ => ∑ i : Fin (S.order-1+1), (B i n)^2) :=
    summable_sum (fun i _ => hb i)
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => ?_) (hsum.mul_left (C.toReal^2*((S.order-1+1 : ℕ) : ℝ)))
  have hc : c0 ≤ c0+(n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hnt (i : Fin (S.order-1+1)) : eLpNorm
      (a.val i : ASDGeometry.Complement S.completion → _) 2
      (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) (c0+n))) ≠ ⊤ :=
    ((Lp.memLp (a.val i)).restrict _).eLpNorm_ne_top
  have hright : C * ∑ i : Fin (S.order-1+1), eLpNorm
      (a.val i : ASDGeometry.Complement S.completion → _) 2
      (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) (c0+n))) ≠ ⊤ := by
    exact ENNReal.mul_ne_top hC.ne (ENNReal.sum_ne_top.mpr (fun i _ => hnt i))
  have ha : actualBandConfigurationSize S (delta := delta) (phi := phi) a (c0+n) ≤
      C.toReal * ∑ i : Fin (S.order-1+1), B i n := by
    have h := (ENNReal.toReal_le_toReal
      (actualBandConfiguration_top_ne_top S hS hphi a (c0+n) hc) hright).mpr
        (hbound (c0+n) hc a)
    simpa only [actualBandConfigurationSize,ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun i _ => hnt i)] using h
  have hs : (∑ i : Fin (S.order-1+1), B i n)^2 ≤
      ((S.order-1+1 : ℕ) : ℝ) * ∑ i : Fin (S.order-1+1), (B i n)^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin (S.order-1+1) => (1 : ℝ)) (fun i => B i n))
  calc
    _ ≤ (C.toReal * ∑ i : Fin (S.order-1+1), B i n)^2 :=
      pow_le_pow_left₀ (actualBandConfigurationSize_nonneg S a (c0+n)) ha 2
    _ = C.toReal^2 * (∑ i : Fin (S.order-1+1), B i n)^2 := mul_pow _ _ _
    _ ≤ C.toReal^2 * (((S.order-1+1 : ℕ) : ℝ) * ∑ i : Fin (S.order-1+1), (B i n)^2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by ring

include hS hphi in
/-- A genuine square-summable band Linfinity envelope multiplied by any
same original L2 field yields a summable band forcing envelope. -/
theorem actualBand_configuration_L2_product_summable
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    {Y : Type*} [NormedAddCommGroup Y]
    (f : ASDGeometry.Complement S.completion → Y) (hf : MemLp f 2 S.measure) :
    Summable (fun n : ℕ =>
      actualBandConfigurationSize S (delta := delta) (phi := phi) a (actualBandStart S hS hphi+n) *
      (eLpNorm f 2 (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi)
        (actualBandStart S hS hphi+n)))).toReal) := by
  have ha := actualBand_configuration_square_summable S hS hphi a
  have hf' := actualBand_L2_square_summable S hphi f hf (actualBandStart S hS hphi)
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg
    (actualBandConfigurationSize_nonneg S a _) ENNReal.toReal_nonneg) (fun n => ?_) (ha.add hf')
  nlinarith [sq_nonneg (actualBandConfigurationSize S (delta := delta) (phi := phi) a
    (actualBandStart S hS hphi+n) - (eLpNorm f 2 (S.measure.restrict
      (actualBandRegion S (delta := delta) (phi := phi) (actualBandStart S hS hphi+n)))).toReal),
    sq_nonneg (actualBandConfigurationSize S (delta := delta) (phi := phi) a
      (actualBandStart S hS hphi+n)),
    sq_nonneg (eLpNorm f 2 (S.measure.restrict
      (actualBandRegion S (delta := delta) (phi := phi) (actualBandStart S hS hphi+n)))).toReal]

#print axioms actualBand_integer_overlap
#print axioms actualBand_configuration_square_summable
#print axioms actualBand_configuration_L2_product_summable

end KnotHolonomy.ContractRevision20261029.ActualRegularBandSummability
end
