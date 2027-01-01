import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantCoordinateJets
import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
SOURCE_ONLY until the full file has a matching kernel-on receipt.

One fixed actual ordinary chart: the SAME canonical cutoff H^k array
controls the original E21 physical covariant-jet energy on the literal
inverse-chart image of E. The original adjoint chart isometry, reverse
metric-coordinate bound and actual metric-volume law are reused.

Only scalar norm equality transports old/native normalization to E21;
no equality or measurability of a preferred coordinate vector is assumed.
The constant precedes the physical tensor and its retained Bessel array.
This is the finite compact-body direction, not an all-shift end bound.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeMetricCoordinates NativeMetricVolume
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetEnergy
open ActualOrdinaryCovariantSobolevOperator ActualOrdinaryCovariantCoordinateJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The already derived native adjoint reverse bound, squared with a
fixed finite Cauchy--Schwarz factor. No tensor regularity is needed. -/
theorem actualOrdinaryCompactTensor_norm_sq_bound
    (q : ASDGeometry.Complement S.completion) (E : Set (Model 4))
    (hE : IsCompact E) (hsub : E ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ E, ∀ T : CovariantTensor S.bundle p,
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric coefficientBasis
        (fun _ => 1) T ((extChartAt (𝓡 4) q).symm z)‖^2 ≤
      D * ∑ index : Fin p → Fin 4, ∑ out : Fin coefficientDimension,
        ‖tensorCoefficient AdjointModel coefficientBasis T q index out z‖^2 := by
  classical
  obtain ⟨B,hB,hbound⟩ := actualAdjointWeightedTensor_compact_reverse_bound
    S.bundle S.adjoint S.metricData.metric coefficientBasis q p E hE hsub
  let I := (Fin p → Fin 4) × Fin coefficientDimension
  let D : ℝ := B^2 * (Fintype.card I : ℝ)
  refine ⟨D,mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _),?_⟩
  intro z hz T
  let f : I → ℝ := fun i => ‖tensorCoefficient AdjointModel coefficientBasis T q i.1 i.2 z‖
  have hn : ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric coefficientBasis
        (fun _ => 1) T ((extChartAt (𝓡 4) q).symm z)‖ ≤ B*∑ i : I, f i := by
    simpa only [I,f,Fintype.sum_prod_type,Real.norm_eq_abs] using hbound z hz T
  have hs := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hB (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))).mpr hn
  have hcs : (∑ i : I, f i)^2 ≤ (∑ i : I, (f i)^2)*(Fintype.card I : ℝ) := by
    simpa only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) f (fun _ => (1 : ℝ))
  calc
    _ ≤ B^2*(∑ i : I, f i)^2 := by simpa only [mul_pow] using hs
    _ ≤ B^2*((∑ i : I, (f i)^2)*(Fintype.card I : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
    _ = _ := by simp only [D,I,f,Fintype.sum_prod_type]; ring

/-- Reverse integral comparison for the same inverse-chart image and
original metric measure. The function need only be measurable; preferred
moving-frame measurability is not an input. -/
theorem actualOrdinaryCompactPatch_reverse_lintegral (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (E : Set (Model 4))
    (hE : IsCompact E) (hsub : E ⊆ (extChartAt (𝓡 4) q).target) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ F : ASDGeometry.Complement S.completion → ℝ≥0∞,
      Measurable F →
      (∫⁻ x in (extChartAt (𝓡 4) q).symm '' E, F x ∂S.measure) ≤
        L * ∫⁻ z in E, F ((extChartAt (𝓡 4) q).symm z) := by
  obtain ⟨L,hL,hmeasure⟩ := actualCompactChart_measure_upper_bound
    S.completion S.metricData.metric S.measure hS.volume q E hE hsub
  have hpush := actualInverseChart_restricted_pushforward
    S.completion S.metricData.metric S.measure hS.volume q E hE.measurableSet
  rw [actualInverseChart_image_restrict_eq S.completion S.measure q E hsub] at hpush
  refine ⟨L,lt_top_iff_ne_top.mpr hL,?_⟩
  intro F hF
  calc
    _ = ∫⁻ x, F x ∂Measure.map (extChartAt (𝓡 4) q).symm
        ((Measure.map (extChartAt (𝓡 4) q)
          (S.measure.restrict (extChartAt (𝓡 4) q).source)).restrict E) := by rw [hpush]
    _ = ∫⁻ z, F ((extChartAt (𝓡 4) q).symm z) ∂
        ((Measure.map (extChartAt (𝓡 4) q)
          (S.measure.restrict (extChartAt (𝓡 4) q).source)).restrict E) :=
      lintegral_map' hF.aemeasurable
        ((actualInverseChart_aemeasurable S.completion S.metricData.metric
          S.measure hS.volume q).restrict (s := E))
    _ ≤ ∫⁻ z, F ((extChartAt (𝓡 4) q).symm z) ∂
        L • (volume : Measure (Model 4)).restrict E := lintegral_mono' hmeasure le_rfl
    _ = _ := lintegral_smul_measure L _

/-- The exact fixed-chart consumer for compact-body finite covers.
C is selected before T, psi and b. The input is the same canonical
coefficient distribution, and the output is the same original E21 jet
and measure; no global jet or compact support premise is introduced. -/
theorem actualOrdinaryPhysicalJet_cutoff_Bessel_energy_bound (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (chi : ActualNormalCompactTest U)
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1)
    (E : Set (Model 4)) (hE : IsCompact E) (hEV : E ⊆ V)
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (psi : ActualNormalCompactTest U),
        (∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1)) →
        ∀ b : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          tensorCoefficient AdjointModel coefficientBasis T q index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution _ hLp) →
        (∫⁻ x in (extChartAt (𝓡 4) q).symm '' E,
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T j x‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  classical
  obtain ⟨D,hD,hphysical⟩ := actualOrdinaryCompactTensor_norm_sq_bound
    S q E hE (hEV.trans (hVU.trans hsub)) (tensorRank p j)
  obtain ⟨L,hL,hmeasure⟩ := actualOrdinaryCompactPatch_reverse_lintegral
    S hS q E hE ((hEV.trans (hVU.trans hsub)).trans inter_subset_left)
  obtain ⟨A,hA,hscalar⟩ := actualOrdinaryCovariantJet_cutoff_Bessel_L2_bound
    S q U hU hsub chi V hV hVU hchi E hE.measurableSet hEV p k j hj
  let I := (Fin (tensorRank p j) → Fin 4) × Fin coefficientDimension
  let C : ℝ≥0∞ := L*ENNReal.ofReal D*((Fintype.card I : ℝ≥0∞)*A)
  refine ⟨C,ENNReal.mul_lt_top (ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (by simp) hA),?_⟩
  intro T hT psi hpsi b hb
  let Tj := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j
  let g : I → Model 4 → ℝ≥0∞ := fun i z =>
    ‖tensorCoefficient AdjointModel coefficientBasis Tj.val q i.1 i.2 z‖ₑ^2
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun x =>
    ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
      coefficientBasis (fun _ => 1) T j x‖ₑ^2
  have hg (i : I) : AEMeasurable (g i) (volume.restrict E) :=
    (((nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis
      Tj.val Tj.property q i.1 i.2).continuousOn.mono
        (hEV.trans (hVU.trans hsub))).enorm.aemeasurable hE.measurableSet).pow_const (2 : ℕ)
  have hsum : (∫⁻ z in E, ∑ i : I, g i z) ≤ (Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2 := by
    rw [lintegral_finsetSum' Finset.univ (fun i _ => hg i)]
    calc
      _ ≤ ∑ _i : I, A*‖b‖ₑ^2 := Finset.sum_le_sum fun i _ =>
        hscalar T hT psi hpsi b hb i.1 i.2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  have hpoint (z) (hz : z ∈ E) :
      F ((extChartAt (𝓡 4) q).symm z) ≤ ENNReal.ofReal D * ∑ i : I, g i z := by
    have hp := hphysical z hz Tj.val
    dsimp only [Tj] at hp
    rw [nativeSmoothTensorJet_weighted_eq] at hp
    have h := ENNReal.ofReal_le_ofReal hp
    rw [ENNReal.ofReal_mul hD,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] at h
    simpa only [F,g,Tj,I,Fintype.sum_prod_type] using h
  have hlocal : (∫⁻ z in E, F ((extChartAt (𝓡 4) q).symm z)) ≤
      ENNReal.ofReal D*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2) := by
    calc
      _ ≤ ∫⁻ z in E, ENNReal.ofReal D * ∑ i : I, g i z :=
        setLIntegral_mono' hE.measurableSet hpoint
      _ = ENNReal.ofReal D*(∫⁻ z in E, ∑ i : I, g i z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := _root_.mul_le_mul_right hsum _
  calc
    _ = ∫⁻ x in (extChartAt (𝓡 4) q).symm '' E, F x ∂S.measure := by
      apply lintegral_congr_ae
      exact Eventually.of_forall fun x => by
        have hn := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          S.nativeAdjoint.property.1 (fun _ => 1) T hT j x
        simpa only [F,← ofReal_norm] using congrArg (fun r : ℝ => ENNReal.ofReal r^(2 : ℕ)) hn
    _ ≤ L*∫⁻ z in E, F ((extChartAt (𝓡 4) q).symm z) :=
      hmeasure F (actualOriginalSmoothJet_energy_measurable S T hT j)
    _ ≤ L*(ENNReal.ofReal D*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2)) :=
      _root_.mul_le_mul_right hlocal L
    _ = C*‖b‖ₑ^2 := by dsimp only [C]; ac_rfl

/-- A compact-body packet needs only its already selected value cutoff.
The same cutoff localizes the actual connection coefficients, and its
neighborhood-one locus supplies V without any extra cutoff premise. -/
theorem actualOrdinaryPhysicalJet_single_cutoff_energy_bound (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (E : Set (Model 4)) (hE : IsCompact E) (hEU : E ⊆ U)
    (psi : ActualNormalCompactTest U)
    (hpsi : ∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1))
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (b : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          tensorCoefficient AdjointModel coefficientBasis T q index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution _ hLp) →
        (∫⁻ x in (extChartAt (𝓡 4) q).symm '' E,
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T j x‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  let V : Set (Model 4) := U ∩ interior {z | psi.fn z = 1}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hVU : V ⊆ U := inter_subset_left
  have hEV : E ⊆ V := by
    intro z hz
    exact ⟨hEU hz,mem_interior_iff_mem_nhds.mpr (hpsi z hz)⟩
  have hchi : ∀ z ∈ V, psi.fn z = 1 := fun _ hz =>
    interior_subset (s := {z : Model 4 | psi.fn z = 1}) hz.2
  obtain ⟨C,hC,hbound⟩ := actualOrdinaryPhysicalJet_cutoff_Bessel_energy_bound
    S hS q U hU hsub psi V hV hVU hchi E hE hEV p k j hj
  exact ⟨C,hC,fun T hT b hb => hbound T hT psi hpsi b hb⟩

#print axioms actualOrdinaryCompactTensor_norm_sq_bound
#print axioms actualOrdinaryCompactPatch_reverse_lintegral
#print axioms actualOrdinaryPhysicalJet_cutoff_Bessel_energy_bound
#print axioms actualOrdinaryPhysicalJet_single_cutoff_energy_bound
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevEnergy
end
