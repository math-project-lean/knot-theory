import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoordinateJets
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryMetricEnergyComparison

/-!
SOURCE_ONLY. The fixed ordinary coefficient operator, actual translated
metric/fiber norm, and original end-chart measure control the SAME E21
physical covariant jet on the literal translated inner image.

The cutoff Bessel witness is unchanged. C precedes c,T,b. The only
smoothness used is the original SmoothTensor of the SAME representative;
no higher physical jet norm or global regularity assumption occurs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantJetEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (chartDomain)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetEnergy
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryEndGeometry ActualOrdinaryCovariantSobolevOperator
open ActualTranslatedOrdinaryTensorReadout ActualTranslatedOrdinarySmoothJetAdmission
open ActualTranslatedOrdinaryCovariantCoordinateJets ActualTranslatedOrdinaryMetricEnergyComparison

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The original physical j-th jet is controlled by the SAME canonical
cutoff H^k array. The constant depends on the fixed ordinary patch/order
and precedes every actual outward shift and all physical data. -/
theorem actualTranslatedOrdinaryPhysicalJet_cutoff_Bessel_energy_bound
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ U, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z ∈ U, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (chi : ActualNormalCompactTest U)
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1)
    (E : Set (Model 4)) (hE : IsCompact E) (hEV : E ⊆ V)
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
      (psi : ActualNormalCompactTest U),
      (∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1)) →
      ∀ b : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)),
      (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
        actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) 2 volume,
        (b index out).toDistr = nativeRealL2Distribution _ hLp) →
      (∫⁻ x in actualTranslatedOrdinaryBase S side anchor c hc q '' E,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j x‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  classical
  have hEU := hEV.trans hVU
  obtain ⟨D,hD,hphysical⟩ := actualTranslatedOrdinaryScalar_compact_physical_energy_bound
    S hS side anchor q E hE (hEU.trans hsub) (fun z hz => hend z (hEU hz))
    (fun z hz => ht z (hEU hz)) (tensorRank p j)
  obtain ⟨L,hL,hmeasure⟩ := actualTranslatedOrdinaryCompactPatch_reverse_lintegral
    S hS side anchor q E hE (hEU.trans hsub) (fun z hz => hend z (hEU hz))
    (fun z hz => ht z (hEU hz))
  obtain ⟨A,hA,hscalar⟩ := actualTranslatedOrdinaryCovariantJet_cutoff_Bessel_L2_bound
    S hS side anchor q U hU hsub hend ht chi V hV hVU hchi E hE.measurableSet hEV p k j hj
  let I := (Fin (tensorRank p j) → Fin 4) × Fin coefficientDimension
  let C : ℝ≥0∞ := L*ENNReal.ofReal D*((Fintype.card I : ℝ≥0∞)*A)
  refine ⟨C,ENNReal.mul_lt_top (ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (by simp) hA),?_⟩
  intro c hc T hT psi hpsi b hb
  let Tj := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j
  let g : I → Model 4 → ℝ≥0∞ := fun i z =>
    ‖actualTranslatedOrdinaryScalar S side anchor c hc q Tj.val i.1 i.2 z‖ₑ^2
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun x =>
    ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
      (fun _ => 1) T j x‖ₑ^2
  have hg (i : I) : AEMeasurable (g i) (volume.restrict E) := by
    have hcont := (actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q E
      (hEU.trans hsub) (fun z hz => hend z (hEU hz)) Tj.val Tj.property i.1 i.2).continuousOn
    exact (hcont.enorm.aemeasurable hE.measurableSet).pow_const (2 : ℕ)
  have hsum : (∫⁻ z in E, ∑ i : I, g i z) ≤ (Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2 := by
    rw [lintegral_finsetSum' Finset.univ (fun i _ => hg i)]
    calc
      _ ≤ ∑ _i : I, A*‖b‖ₑ^2 := Finset.sum_le_sum fun i _ =>
        hscalar c hc T hT psi hpsi b hb i.1 i.2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  have hpoint (z) (hz : z ∈ E) :
      F (actualTranslatedOrdinaryBase S side anchor c hc q z) ≤
        ENNReal.ofReal D * ∑ i : I, g i z := by
    have hp := hphysical c hc Tj.val z hz
    dsimp only [Tj] at hp
    rw [nativeSmoothTensorJet_weighted_eq] at hp
    have h := ENNReal.ofReal_le_ofReal hp
    rw [ENNReal.ofReal_mul hD,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] at h
    simpa only [F,g,Tj,I,Fintype.sum_prod_type] using h
  have hlocal : (∫⁻ z in E, F (actualTranslatedOrdinaryBase S side anchor c hc q z)) ≤
      ENNReal.ofReal D*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2) := by
    calc
      _ ≤ ∫⁻ z in E, ENNReal.ofReal D * ∑ i : I, g i z :=
        setLIntegral_mono' hE.measurableSet hpoint
      _ = ENNReal.ofReal D*(∫⁻ z in E, ∑ i : I, g i z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := _root_.mul_le_mul_right hsum _
  calc
    _ = ∫⁻ x in actualTranslatedOrdinaryBase S side anchor c hc q '' E, F x ∂S.measure := by
      apply lintegral_congr_ae
      exact Eventually.of_forall fun x => by
        have hn := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          S.nativeAdjoint.property.1 (fun _ => 1) T hT j x
        simpa only [F,← ofReal_norm] using congrArg (fun r : ℝ => ENNReal.ofReal r^(2 : ℕ)) hn
    _ ≤ L*∫⁻ z in E, F (actualTranslatedOrdinaryBase S side anchor c hc q z) :=
      hmeasure c hc F (actualOriginalSmoothJet_energy_measurable S T hT j)
    _ ≤ L*(ENNReal.ofReal D*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2)) :=
      _root_.mul_le_mul_right hlocal L
    _ = C*‖b‖ₑ^2 := by dsimp only [C]; ac_rfl

include hS in
/-- The packet's SAME value cutoff also localizes the original
connection/LC coefficients. Its neighborhood-one output supplies the
open region V, without adding another cutoff or high-jet assumption. -/
theorem actualTranslatedOrdinaryPhysicalJet_single_cutoff_energy_bound
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ U, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z ∈ U, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (E : Set (Model 4)) (hE : IsCompact E) (hEU : E ⊆ U)
    (psi : ActualNormalCompactTest U)
    (hpsi : ∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1))
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
      (b : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))),
      (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
        actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) 2 volume,
        (b index out).toDistr = nativeRealL2Distribution _ hLp) →
      (∫⁻ x in actualTranslatedOrdinaryBase S side anchor c hc q '' E,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j x‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  let V : Set (Model 4) := U ∩ interior {z | psi.fn z = 1}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hVU : V ⊆ U := inter_subset_left
  have hEV : E ⊆ V := fun z hz =>
    ⟨hEU hz,mem_interior_iff_mem_nhds.mpr (hpsi z hz)⟩
  have hchi : ∀ z ∈ V, psi.fn z = 1 := by
    intro z hz
    exact (show z ∈ {w : Model 4 | psi.fn w = 1} from interior_subset hz.2)
  obtain ⟨C,hC,hbound⟩ := actualTranslatedOrdinaryPhysicalJet_cutoff_Bessel_energy_bound
    S hS side anchor q U hU hsub hend ht psi V hV hVU hchi E hE hEV p k j hj
  exact ⟨C,hC,fun c hc T hT b hb => hbound c hc T hT psi hpsi b hb⟩

#print axioms actualTranslatedOrdinaryPhysicalJet_cutoff_Bessel_energy_bound
#print axioms actualTranslatedOrdinaryPhysicalJet_single_cutoff_energy_bound
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantJetEnergy
end
