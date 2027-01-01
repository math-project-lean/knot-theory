import KnotHolonomy.ContractRevision20261030.ActualNormalCovariantCoordinateJets
import KnotHolonomy.ContractRevision20261030.ActualTranslatedCovariantEnergyComparison
import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

Fixed compact-body normal patch, with no end or time restriction. The
original smooth full-cover lift supplied by OrbifoldSmoothTensor is
propagated by the original reference connection/LC to the SAME physical
native jets. The literal original normal chart and metric measure are
used directly, not an outward-translation theorem at shift zero.

The packet's one cutoff serves as both value and coefficient cutoff.
Its neighborhood-one property includes every boundary point of E, and
full-preimage saturation retains every covering sheet. Constants are
chosen before the physical tensor, its same lift and the Bessel array.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualFixedNormalCovariantSobolevEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open NativeNormalCoverCovariantTensor NativeOriginalOrbifoldJetPropagation
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricBounds
open NativeReferenceCoverEnergy NativeMetricCoordinates NativeMetricPullbackEnergyBound
open NativeNormalComplementChart NativeNormalCoverPhysicalIntegration
open NativeNormalCoverUpperLp NativeNormalCoverCompactLp NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetEnergy
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
open ActualNormalCovariantSobolevOperator ActualNormalCovariantCoordinateJets
open ActualTranslatedCovariantEnergyComparison

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS

/-- The fixed original cover metric controls the same ordered physical
rank-p norm through its literal cover differential and fiber isometry. -/
theorem actualFixedNormalTensor_compact_physical_energy_bound
    (s : Completion.Surface d) (E : Set (Model 4)) (hE : IsCompact E) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ E →
      ∀ (T : CovariantTensor S.bundle p)
        (C : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
      (∀ v, C v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun i => coverTangent nu (S.atlas.charts s).chart z (v i)))) →
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric coefficientBasis
        (fun _ => 1) T (coverPoint nu (S.atlas.charts s).chart z)‖^2 ≤ B*‖C‖^2 := by
  obtain ⟨a,ha,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) E hE
  let b : ℝ := 1+a⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let B : ℝ := (Fintype.card (Fin p → Fin 4) : ℝ)*(b^p)^2
  refine ⟨B,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  intro z hz T C hC
  let q := coverPoint nu (S.atlas.charts s).chart z
  let L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q :=
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
  have hL : ∀ v : Model 4, a*‖v‖^2 ≤ S.metricData.metric.tensor q (L v) (L v) := by
    intro v
    change a*‖v‖^2 ≤ S.metricData.metric.tensor
      (coverPoint nu (S.atlas.charts s).chart z)
      (coverTangent nu (S.atlas.charts s).chart z v)
      (coverTangent nu (S.atlas.charts s).chart z v)
    rw [actualAtlasCover_metric S hS s z]
    exact hlower z.val hz v
  obtain ⟨v,hv,hvbound⟩ := actualMetricFrame_pullback_bound S.metricData.metric q L a ha hL
  have hentry (index : Fin p → Fin 4) :
      ‖T q (fun j => metricFrame S.metricData.metric q (index j))‖ ≤ ‖C‖*b^p := by
    have hn : ‖C (fun j => v (index j))‖ = ‖T q (fun j => L (v (index j)))‖ := by
      rw [hC]
      exact ((S.atlas.charts s).fiberIsometry z).norm_map _
    simp_rw [hv] at hn
    rw [← hn]
    have hp := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (m := fun j => v (index j)) (b := fun _ : Fin p => b) (le_refl ‖C‖)
      (fun j => hvbound (index j))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hp
  rw [actualWeightedTensor_norm_sq]
  calc
    _ ≤ ∑ _index : Fin p → Fin 4, (‖C‖*b^p)^2 := by
      apply Finset.sum_le_sum
      intro index _
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg C) (pow_nonneg hb p))).mpr (hentry index)
    _ = B*‖C‖^2 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,B]
      ring

/-- Same original normal patch, all sheets, no strict-tail hypothesis.
The preimage restriction is reduced to E using actual saturation. -/
theorem actualFixedNormalSaturatedPatch_reverse_lintegral
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (E : Set (Model 4)) (hE : IsCompact E)
    (hsaturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (ASDGeometry.normalUniformizingCoordinates nu '' E) ⊆ E) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ F : ASDGeometry.Complement S.completion → ℝ≥0∞,
      Measurable F →
      (∫⁻ q in actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ E,
          F q ∂S.measure) ≤
        L*∫⁻ z in E, F (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
          (ASDGeometry.normalUniformizingCoordinates nu z)) := by
  let Q := ASDGeometry.normalUniformizingCoordinates nu '' E
  have hQ : IsCompact Q := hE.image (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  obtain ⟨B,hB,hupper⟩ := actualNormalCover_compact_lintegral_upper_bound
    S.completion nu hS.metric.1 S.metricData hS.metric.2.1
    S.measure hS.volume q₀ s Q hQ
  rw [← hS.atlasReduction.1 s] at hupper
  let A := actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ E
  have hA : MeasurableSet A :=
    actualCompactNormalCoordinates_measurable S.completion nu (S.atlas.charts s).chart q₀ E hE
  have hAQ : A ⊆ Q := inter_subset_left
  have hAs : A ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source :=
    inter_subset_right
  have hpreE : ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A ⊆ E :=
    (preimage_mono hAQ).trans hsaturated
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_lt_top,?_⟩
  intro F hF
  exact (hupper A hA hAQ hAs F hF.aemeasurable).trans
    (_root_.mul_le_mul_right (lintegral_mono_set hpreE) (ENNReal.ofReal B))

/-- Fixed compact-body single-cutoff consumer. The full smooth lift is
precisely one original OrbifoldSmoothTensor witness, not a new analytic
condition on the final contract. Its actual propagation supplies every
physical jet. The same Bessel witness is retained in the conclusion. -/
theorem actualFixedNormalPhysicalJet_single_cutoff_energy_bound
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (E : Set (Model 4)) (hE : IsCompact E) (hEU : E ⊆ U)
    (hsaturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (ASDGeometry.normalUniformizingCoordinates nu '' E) ⊆ E)
    (psi : ActualNormalCompactTest U)
    (hpsi : ∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1))
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
        (hf : ContDiffOn ℝ ∞ f
          (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
        (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
          (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
            (T (coverPoint nu (S.atlas.charts s).chart z)
              (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))))
        (b : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          nativeModelScalarTensorCoefficient coefficientBasis f index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution _ hLp) →
        (∫⁻ q in actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ E,
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  classical
  let V : Set (Model 4) := U ∩ interior {z | psi.fn z = 1}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hVU : V ⊆ U := inter_subset_left
  have hEV : E ⊆ V := fun z hz =>
    ⟨hEU hz,mem_interior_iff_mem_nhds.mpr (hpsi z hz)⟩
  have hone : ∀ z ∈ V, psi.fn z = 1 := fun _ hz =>
    interior_subset (s := {z : Model 4 | psi.fn z = 1}) hz.2
  obtain ⟨B,hB,hphysical⟩ := actualFixedNormalTensor_compact_physical_energy_bound
    S hS s E hE (tensorRank p j)
  obtain ⟨D,hD,hcoordinates⟩ := actualCoverTensor_coefficient_norm_sq_bound (tensorRank p j)
  obtain ⟨L,hL,hmeasure⟩ := actualFixedNormalSaturatedPatch_reverse_lintegral
    S hS q₀ s E hE hsaturated
  obtain ⟨A,hA,hscalar⟩ := actualCoverCovariantJet_cutoff_Bessel_L2_bound
    S hS s U hU hsub psi V hV hVU hone E hE.measurableSet hEV p k j hj
  let I := CoverTensorIndex (tensorRank p j)
  let C : ℝ≥0∞ := L*(ENNReal.ofReal B*ENNReal.ofReal D)*((Fintype.card I : ℝ≥0∞)*A)
  refine ⟨C,ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hL (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    (ENNReal.mul_lt_top (by simp) hA),?_⟩
  intro T hT f hf heq b hb
  let J := actualReferenceCoverTensorJet S hS s f j
  let Tj := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j
  have hJ := actualReferenceCoverTensorJet_lifts S hS s T f hf heq hT j
  let g : I → Model 4 → ℝ≥0∞ := fun i z =>
    ‖nativeModelScalarTensorCoefficient coefficientBasis J i.1 i.2 z‖ₑ^2
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q =>
    ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
      coefficientBasis (fun _ => 1) T j q‖ₑ^2
  have hg (i : I) : AEMeasurable (g i) (volume.restrict E) :=
    (((nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      J hJ.1 i.1 i.2).continuousOn.mono (hEU.trans hsub)).enorm.aemeasurable hE.measurableSet).pow_const (2 : ℕ)
  have hsum : (∫⁻ z in E, ∑ i : I, g i z) ≤ (Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2 := by
    rw [lintegral_finsetSum' Finset.univ (fun i _ => hg i)]
    calc
      _ ≤ ∑ _i : I, A*‖b‖ₑ^2 := Finset.sum_le_sum fun i _ =>
        hscalar f (hf.mono hsub) psi hpsi b hb i.1 i.2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  have hpoint : ∀ᵐ z ∂volume.restrict E,
      F (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
        (ASDGeometry.normalUniformizingCoordinates nu z)) ≤
      (ENNReal.ofReal B*ENNReal.ofReal D)*∑ i : I, g i z := by
    filter_upwards [ae_restrict_mem hE.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub (hEU hz)) hn⟩
    have hp := hphysical zz hz Tj.val (J z) (hJ.2 zz)
    dsimp only [Tj] at hp
    rw [nativeSmoothTensorJet_weighted_eq] at hp
    have hd := hcoordinates (J z)
    change ‖J z‖^2 ≤ D*∑ index : Fin (tensorRank p j) → Fin 4,
      ∑ out : Fin coefficientDimension,
        ‖nativeModelScalarTensorCoefficient coefficientBasis J index out z‖^2 at hd
    have h := ENNReal.ofReal_le_ofReal (hp.trans (mul_le_mul_of_nonneg_left hd hB))
    rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_mul hD,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] at h
    have hpnt := actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ zz
    change F (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
      (ASDGeometry.normalUniformizingCoordinates nu zz.val)) ≤ _
    rw [hpnt]
    simpa only [F,g,I,Fintype.sum_prod_type,mul_assoc] using h
  have hlocal : (∫⁻ z in E, F (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
        (ASDGeometry.normalUniformizingCoordinates nu z))) ≤
      (ENNReal.ofReal B*ENNReal.ofReal D)*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2) := by
    calc
      _ ≤ ∫⁻ z in E, (ENNReal.ofReal B*ENNReal.ofReal D)*∑ i : I, g i z :=
        lintegral_mono_ae hpoint
      _ = (ENNReal.ofReal B*ENNReal.ofReal D)*(∫⁻ z in E, ∑ i : I, g i z) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := _root_.mul_le_mul_right hsum _
  calc
    _ = ∫⁻ q in actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ E,
          F q ∂S.measure := by
      apply lintegral_congr_ae
      exact Eventually.of_forall fun q => by
        have hn := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          S.nativeAdjoint.property.1 (fun _ => 1) T hT j q
        simpa only [F,← ofReal_norm] using congrArg (fun r : ℝ => ENNReal.ofReal r^(2 : ℕ)) hn
    _ ≤ L*∫⁻ z in E, F (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
        (ASDGeometry.normalUniformizingCoordinates nu z)) :=
      hmeasure F (actualOriginalSmoothJet_energy_measurable S T hT j)
    _ ≤ L*((ENNReal.ofReal B*ENNReal.ofReal D)*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2)) :=
      _root_.mul_le_mul_right hlocal L
    _ = C*‖b‖ₑ^2 := by dsimp only [C]; ac_rfl

#print axioms actualFixedNormalTensor_compact_physical_energy_bound
#print axioms actualFixedNormalSaturatedPatch_reverse_lintegral
#print axioms actualFixedNormalPhysicalJet_single_cutoff_energy_bound
end KnotHolonomy.ContractRevision20261030.ActualFixedNormalCovariantSobolevEnergy
end
