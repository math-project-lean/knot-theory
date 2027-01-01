import KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRows
import KnotHolonomy.ContractRevision20261030.ActualSolutionTailPerturbation

/-! A fixed pointwise bound for the SAME original scalar/selfdual rows,
followed by the actual Solution-specific small bracket on the original
product end. A coarse numerical constant suffices because the already
proved Solution tail supplier permits every positive tolerance.

SOURCE_ONLY pending a matching kernel-on receipt. No compact support,
new physical representative, measurability input, or final coercivity
hypothesis is introduced. This module alone does not assert Fredholmness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRowBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndReferenceCalculus PositiveWeightSupply
open NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261029
open ActualPhysicalTransposeJetMatrix ActualEndTensorReadout ActualEndTensorCoreLimit
open ActualWeakEndBandTime
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationSliceBounds ActualVariationPhysicalRows
open ActualSolutionTailPerturbation

private theorem four_terms_norm_le {W : Type*} [SeminormedAddCommGroup W]
    (a b c d : W) (M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) : ‖a+b+c+d‖ ≤ 4*M := by
  have hab := norm_add_le a b
  have habc := norm_add_le (a+b) c
  have habcd := norm_add_le (a+b+c) d
  linarith

private theorem mixed_four_terms_norm_le {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] (sigma : ℝ) (hsigma : |sigma|=1)
    (a b c d : W) (M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) : ‖a-b+sigma • (c-d)‖ ≤ 4*M := by
  have hab := norm_sub_le a b
  have hcd := norm_sub_le c d
  have hh := norm_add_le (a-b) (sigma • (c-d))
  rw [norm_smul,Real.norm_eq_abs,hsigma,one_mul] at hh
  linarith

/-- Only a fixed finite-row bound is needed. No sharp target constant is
required for the later arbitrary-tolerance absorption. -/
theorem actualProductPositiveJetRows_norm_le
    (sigma : ℝ) (hsigma : |sigma|=1)
    (A : Fin 4 → Fin 4 → HilbertSU2) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖(WithLp.toLp 2 (actualProductPositiveJetRows sigma A) : RealForm)‖ ≤ 16*M := by
  have hrow (i : Fin 4) : ‖actualProductPositiveJetRows sigma A i‖ ≤ 4*M := by
    fin_cases i
    · change ‖sigma • (A 0 0+A 1 1+A 2 2+A 3 3)‖ ≤ 4*M
      rw [norm_smul,Real.norm_eq_abs,hsigma,one_mul]
      exact four_terms_norm_le (A 0 0) (A 1 1) (A 2 2) (A 3 3) M
          (hA 0 0) (hA 1 1) (hA 2 2) (hA 3 3)
    · simpa [actualProductPositiveJetRows] using
        mixed_four_terms_norm_le sigma hsigma (A 0 1) (A 1 0) (A 2 3) (A 3 2) M
          (hA 0 1) (hA 1 0) (hA 2 3) (hA 3 2)
    · simpa [actualProductPositiveJetRows] using
        mixed_four_terms_norm_le sigma hsigma (A 0 2) (A 2 0) (A 3 1) (A 1 3) M
          (hA 0 2) (hA 2 0) (hA 3 1) (hA 1 3)
    · simpa [actualProductPositiveJetRows] using
        mixed_four_terms_norm_le sigma hsigma (A 0 3) (A 3 0) (A 1 2) (A 2 1) M
          (hA 0 3) (hA 3 0) (hA 1 2) (hA 2 1)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 16*M)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin 4, (4*M)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*M)).mpr (hrow i)
    _ ≤ (16*M)^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      nlinarith [sq_nonneg M]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem actualEndTensorPhysicalRows_norm_le
    (T : CovariantTensor S.bundle 2) (z0 : Circle) (side : Bool)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualEndTensorPhysicalRows S T z0 side p‖ ≤
      256 * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
        (nativeProductEndPoint S.completion side p)‖ := by
  let N := ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
    (nativeProductEndPoint S.completion side p)‖
  have hsign : |if side then (1 : ℝ) else -1|=1 := by cases side <;> norm_num
  rw [actualEndTensorPhysicalRows_jet_matrix S hS T z0 side p ht]
  have h := actualProductPositiveJetRows_norm_le (if side then 1 else -1) hsign
    (actualEndTensorJetArray S T z0 side p) (16*N) (by dsimp only [N]; positivity)
    (fun i j => by
      have hc := actualEndTensorComponent_norm_le S hS T z0 side ![i,j] p ht
      simpa only [actualEndTensorJetArray,show ((4^2 : ℕ) : ℝ)=16 by norm_num] using hc)
  convert h using 1 <;> dsimp only [N] <;> ring

include hS in
theorem actualCoreVariationReadout_norm_eq (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualCoreVariationReadout S k b z0 side p‖ =
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
        (nativeProductEndPoint S.completion side p)‖ := by
  let anchor : physicalEndOpen S.completion side :=
    ⟨nativeProductEndPoint S.completion side p,⟨(p.1.val,p.2),rfl⟩⟩
  rw [actualCoreVariationReadout_eq_slice S k b z0 side anchor p]
  exact actualCoreVariationSlice_norm_eq S hS k b (if side then 1 else -1)
    (by cases side <;> norm_num) z0 side anchor p.2 ht p.1

include hS in
/-- Vector L2 for the actual scalar/selfdual rows comes from the SAME
already realized rank-two tensor and its original core approximation. -/
theorem originalPhysical_endTensorPhysicalRows_memLp_two (k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k)
    (T : CovariantTensor S.bundle 2)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) v T)
    (z0 : Circle) (side : Bool) :
    MemLp (actualEndTensorPhysicalRows S T z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let sigma : ℝ := if side then 1 else -1
  have hA (i j : Fin 4) : MemLp
      (fun p => actualEndTensorJetArray S T z0 side p i j) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    originalPhysical_endTensorComponent_memLp_two S hS 2 k v T hT z0 side ![i,j]
  have hm : MemLp (fun p => (WithLp.toLp 2
      (actualProductPositiveJetRows sigma (actualEndTensorJetArray S T z0 side p)) : RealForm))
      2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
    apply memLp_piLp_iff.mpr
    intro i
    fin_cases i
    · exact ((((hA 0 0).add (hA 1 1)).add (hA 2 2)).add (hA 3 3)).const_smul sigma
    · exact ((hA 0 1).sub (hA 1 0)).add (((hA 2 3).sub (hA 3 2)).const_smul sigma)
    · exact ((hA 0 2).sub (hA 2 0)).add (((hA 3 1).sub (hA 1 3)).const_smul sigma)
    · exact ((hA 0 3).sub (hA 3 0)).add (((hA 1 2).sub (hA 2 1)).const_smul sigma)
  apply (memLp_congr_ae ?_).mpr hm
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  exact actualEndTensorPhysicalRows_jet_matrix S hS T z0 side p hp

include hS in
/-- The original background bracket supplies its own row measurability
and L2 admission for every original core variation. -/
theorem actualCoreBracketPhysicalRows_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (z0 : Circle) (side : Bool) :
    MemLp (actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val)
      z0 side) 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨CB,hCB,hB⟩ := originalBackgroundBracket_nativeTerm S hS
  obtain ⟨LB,hLB,hLBn⟩ := hB u.val a ha
  let v := ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 S.order b
  exact originalPhysical_endTensorPhysicalRows_memLp_two S hS (S.order-1) (LB v)
    (nativeMixedCommutatorTensor S.bundle a b.val.val) (hLB b).1 z0 side

include hS in
/-- One actual tail position works for all physical representatives of
this original Solution, on both original ends, before all core variations.
The AE set is transported by the already proved physical measure identity. -/
theorem exists_actualSolutionTimeTail_physicalRows_small
    {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas (fun _ => True) delta phi)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) (z0 : Circle) :
    ∃ R : ℝ, 2 < R ∧
      ∀ (a : CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u.val a →
        ∀ side : Bool, ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
          R ≤ p.2.val → ∀ (k : ℕ)
            (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 k),
            ‖actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val)
              z0 side p‖ ≤ eta * ‖actualCoreVariationReadout S k b z0 side p‖ := by
  obtain ⟨R,hR,hsmall⟩ := exists_actualSolutionTimeTail_mixedCommutator_small S hS hphi u
    (eta/256) (div_pos heta (by norm_num))
  refine ⟨R,hR,?_⟩
  intro a ha side
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have hp := hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae (hsmall a ha))
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [hp,ht] with p hsmallp htp
  intro hpR k b
  have htime : actualAttachedTime d (nativeProductEndPoint S.completion side p).val =
      p.2.val := by
    change actualAttachedTime d (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2)) = _
    exact actualAttachedTime_openEnd_all d side (p.1.val,p.2)
  have hb := hsmallp (htime.symm ▸ hpR) b.val.val
  rw [actualCoreVariationReadout_norm_eq S hS k b z0 side p htp]
  calc
    _ ≤ 256 * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeMixedCommutatorTensor S.bundle a b.val.val)
        (nativeProductEndPoint S.completion side p)‖ :=
      actualEndTensorPhysicalRows_norm_le S hS _ z0 side p htp
    _ ≤ 256 * ((eta/256) * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        b.val.val (nativeProductEndPoint S.completion side p)‖) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

#print axioms actualProductPositiveJetRows_norm_le
#print axioms actualEndTensorPhysicalRows_norm_le
#print axioms actualCoreVariationReadout_norm_eq
#print axioms originalPhysical_endTensorPhysicalRows_memLp_two
#print axioms actualCoreBracketPhysicalRows_memLp_two
#print axioms exists_actualSolutionTimeTail_physicalRows_small
end KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRowBounds
end
