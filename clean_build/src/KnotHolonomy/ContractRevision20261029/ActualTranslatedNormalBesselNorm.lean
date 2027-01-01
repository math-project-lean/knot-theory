import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetAdmission
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFourierSobolev

/-!
A genuine shift-uniform cutoff Bessel norm supplier for the SAME original
unweighted physical completion and actual curvature. The norm constant is
selected in the fixed original B/LC jet kernel before every end shift and
every completed tensor. The actual full-axis weak equations provide entry
to that kernel; no norm-bound family or additional regularity is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalBesselNorm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeCovariantCalculus NativeModelScalarCoordinates
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open ActualTranslatedNormalTensorJet ActualTranslatedNormalWeakJets
open ActualTranslatedNormalWeakPartials ActualWeakCurvatureFirstJet
open ActualNormalJetGraphEstimate ActualTranslatedNormalJetArray ActualTranslatedNormalJetAdmission

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
  (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hQ hsub hend ht hU hUQ in
/-- SAME original canonical completion, with one norm constant before all
shifts and all original tensors. L2 admission is supplied in the output. -/
theorem actualTranslatedCanonical_cutoff_Bessel_norm_uniform
    (p k : ℕ) (χ : ActualNormalCompactTest U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k),
      ∃ b : (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
        ‖b‖ ≤ M * ‖v.val‖ ∧ ∀ index out,
          ∃ hLp : MemLp (fun z => χ.fn z * actualTranslatedScalarJet S hS
            side anchor c hc q₀ s p k v 0 index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution
            (fun z => χ.fn z * actualTranslatedScalarJet S hS
              side anchor c hc q₀ s p k v 0 index out z) hLp := by
  obtain ⟨B,hB,hgraph⟩ := actualNormalJetDomain_cutoff_norm_bound S hS s U hU
    (hUQ.trans hsub) p k χ
  obtain ⟨A,hA,harray⟩ := actualTranslatedNormalJetArray_norm_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht p k
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro c hc v
  let x : ActualNormalJetDomain S hS s U p k :=
    ⟨actualTranslatedNormalJetArray S hS side anchor q₀ s Q hQ hsub hend ht c hc p k v,
      actualTranslatedNormalJetArray_mem_domain S hS side anchor q₀ s Q hQ hsub hend ht U hU hUQ
        c hc p k v⟩
  obtain ⟨b,hb,hn⟩ := hgraph x
  refine ⟨b,?_,?_⟩
  · calc
      ‖b‖ ≤ B * ‖x.val‖ := hn
      _ ≤ B * (A * ‖v.val‖) := mul_le_mul_of_nonneg_left (harray c hc v) hB
      _ = (B*A) * ‖v.val‖ := by ring
  · intro index out
    let hLp := actualTranslatedScalarJet_cutoff_memLp S hS side anchor q₀ s Q hsub hend ht U hUQ
      c hc p k v 0 index out χ
    refine ⟨hLp,(hb index out).trans ?_⟩
    exact actualTranslatedNormalJetArray_cutoff_distribution S hS
      side anchor q₀ s Q hQ hsub hend ht U hUQ c hc p k v 0 index out χ hLp

include hS hQ hsub hend ht hU hUQ in
/-- The SAME given physical phi=1 representative inherits the quantitative
bound from its original completed tensor. The physical object is retained. -/
theorem originalPhysical_translated_cutoff_Bessel_norm_uniform
    (p k : ℕ) (χ : ActualNormalCompactTest U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k) (T : CovariantTensor S.bundle p),
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v T →
      ∃ b : (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
        ‖b‖ ≤ M * ‖v.val‖ ∧ ∀ index out,
          ∃ hLp : MemLp (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
            (actualTranslatedNormalTensor S side anchor c hc q₀ s T) index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution
            (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
              (actualTranslatedNormalTensor S side anchor c hc q₀ s T) index out z) hLp := by
  obtain ⟨M,hM,hbound⟩ := actualTranslatedCanonical_cutoff_Bessel_norm_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht U hU hUQ p k χ
  refine ⟨M,hM,?_⟩
  intro c hc v T hT
  obtain ⟨b,hn,hb⟩ := hbound c hc v
  refine ⟨b,hn,?_⟩
  intro index out
  obtain ⟨hLp,hb⟩ := hb index out
  have heq := (ae_restrict_iff' hQ.measurableSet).mp
    (actualTranslatedCanonicalWeakJet_zero_ae S hS
      side anchor q₀ s Q hQ hsub hend ht c hc p k v T hT)
  have hfg : (fun z => χ.fn z * actualTranslatedScalarJet S hS
      side anchor c hc q₀ s p k v 0 index out z) =ᵐ[volume]
      (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) index out z) := by
    filter_upwards [heq] with z hz
    by_cases hzQ : z ∈ Q
    · exact congrArg (fun a => χ.fn z * nativeModelScalarTensorProjection coefficientBasis index out a) (hz hzQ)
    · have hzχ : χ.fn z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hzQ (hUQ (χ.subset h)))
      rw [hzχ,zero_mul,zero_mul]
  have hLpT := hLp.ae_eq hfg
  exact ⟨hLpT,hb.trans (nativeRealL2Distribution_ae_congr _ _ hLp hLpT hfg)⟩

include hS hQ hsub hend ht hU hUQ in
/-- The original weak curvature supplies its own original H2 element.
There is no H2 or shift-uniform bound assumption on the curvature. -/
theorem actualWeakCurvature_translated_cutoff_Bessel_two_uniform
    (χ : ActualNormalCompactTest U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
      (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (c : ℝ) (hc : 0 ≤ c),
      ∃ b : (Fin 2 → Fin 4) → Fin coefficientDimension → H^{2}(Model 4,ℂ),
        ‖b‖ ≤ M * ‖(actualCurvatureSobolevTwo S hS hAbelian u).val‖ ∧ ∀ index out,
          ∃ hLp : MemLp (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
            (actualTranslatedNormalTensor S side anchor c hc q₀ s
              (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap)) index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution
            (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
              (actualTranslatedNormalTensor S side anchor c hc q₀ s
                (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap)) index out z) hLp := by
  obtain ⟨M,hM,hbound⟩ := originalPhysical_translated_cutoff_Bessel_norm_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht U hU hUQ 2 2 χ
  exact ⟨M,hM,fun hAbelian u c hc => hbound c hc (actualCurvatureSobolevTwo S hS hAbelian u) _
    (actualCurvatureSobolevTwo_realizes S hS hAbelian u)⟩

include hS hQ hsub hend ht hU hUQ in
/-- The already fixed regular representative uses the SAME original H2
element and actual end transport with the same quantitative conclusion. -/
theorem actualRegularCurvature_translated_cutoff_Bessel_two_uniform
    (χ : ActualNormalCompactTest U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
      (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (c : ℝ) (hc : 0 ≤ c),
      ∃ b : (Fin 2 → Fin 4) → Fin coefficientDimension → H^{2}(Model 4,ℂ),
        ‖b‖ ≤ M * ‖(actualCurvatureSobolevTwo S hS hAbelian u).val‖ ∧ ∀ index out,
          ∃ hLp : MemLp (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
            (actualTranslatedNormalTensor S side anchor c hc q₀ s
              (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)) index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution
            (fun z => χ.fn z * nativeModelScalarTensorCoefficient coefficientBasis
              (actualTranslatedNormalTensor S side anchor c hc q₀ s
                (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)) index out z) hLp := by
  obtain ⟨M,hM,hbound⟩ := originalPhysical_translated_cutoff_Bessel_norm_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht U hU hUQ 2 2 χ
  exact ⟨M,hM,fun hAbelian u c hc => hbound c hc (actualCurvatureSobolevTwo S hS hAbelian u) _
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u)⟩

#print axioms actualTranslatedCanonical_cutoff_Bessel_norm_uniform
#print axioms originalPhysical_translated_cutoff_Bessel_norm_uniform
#print axioms actualWeakCurvature_translated_cutoff_Bessel_two_uniform
#print axioms actualRegularCurvature_translated_cutoff_Bessel_two_uniform
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalBesselNorm
end
