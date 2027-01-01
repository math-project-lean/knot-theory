import KnotHolonomy.ContractRevision20261029.ActualConeWeakProductIntegral
import KnotHolonomy.ContractRevision20261029.ActualEndSuspensionL2
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The SAME original maximal-pair equation on the actual t>1 end.
The only support qualification below belongs to the auxiliary smooth
time cutoff. Both chi and its derivative vanish off that original tail.
The rough unknown still has only its original maximal-domain admission. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalEndTailWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualConeWeakProductIntegral ActualEndSuspensionL2

theorem actualTimeCutoff_zero_off_tail (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hsupp : tsupport chi ⊆ Ioi (1 : ℝ)) (t : ℝ) (ht : ¬ 1 < t) :
    chi t = 0 ∧ chiTime t = 0 := by
  have hn : t ∉ tsupport chi := fun hp => ht (hsupp hp)
  exact ⟨image_eq_zero_of_notMem_tsupport hn,
    (hchi t).unique (HasDerivAt.of_notMem_tsupport hn)⟩

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ x v, A x v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (g : Complement K × ℝ → RealForm)
  (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
  (hc : HasCompactSupport g)

/-- Actual real-time restricted product equation, with the full source. -/
theorem actualMaximalGraph_productTailIntegral
    (u w : H K nu)
    (huw : (u,w) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph)
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (hsupp : tsupport chi ⊆ Ioi (1 : ℝ)) (c : ℝ) :
    (∫ p : Complement K × ℝ,
      inner ℝ (actualConeProductField K u chi p)
        (actualProductTestTranspose K hnu z₀ A hA hreg g hg hc c p)
      ∂((patchedConeMeasure K nu).prod ((volume : Measure ℝ).restrict (Ioi 1)))) =
    ∫ p : Complement K × ℝ,
      inner ℝ (actualConeProductSource K u w chi chiTime c p) (g p)
      ∂((patchedConeMeasure K nu).prod ((volume : Measure ℝ).restrict (Ioi 1))) := by
  have hmu : (patchedConeMeasure K nu).prod ((volume : Measure ℝ).restrict (Ioi 1)) =
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi 1) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := patchedConeMeasure K nu) (ν := (volume : Measure ℝ))
        (univ : Set (Complement K)) (Ioi 1))
  rw [hmu]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)]
  · exact actualMaximalGraph_productIntegral K hnu z₀ A hA hreg g hg hc
      u w huw chi chiTime hchi hchiTime hcchi c
  · have ht : ¬ 1 < p.2 := fun ht => hp ⟨mem_univ _,ht⟩
    obtain ⟨hz,hzt⟩ := actualTimeCutoff_zero_off_tail chi chiTime hchi hsupp p.2 ht
    simp only [actualConeProductSource,hz,hzt,zero_smul,mul_zero,add_zero,inner_zero_left]
  · have ht : ¬ 1 < p.2 := fun ht => hp ⟨mem_univ _,ht⟩
    have hz := (actualTimeCutoff_zero_off_tail chi chiTime hchi hsupp p.2 ht).1
    simp only [actualConeProductField,hz,zero_smul,inner_zero_left]

section PhysicalEnd
universe u
variable {K : Representative} {d : ImmersedDisk K}
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hnu : 0 < nu) (side : Bool) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
  (hA : ∀ x v, A x v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)) => A z.proj z.2))
  (g : Complement (ASDGeometry.endKnot (K := K) side) × ℝ → RealForm)
  (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
  (hc : HasCompactSupport g)

theorem actualEndProduct_integrable_restrict_realTime
    (f : Complement (ASDGeometry.endKnot (K := K) side) × ℝ → ℝ)
    (hf : Integrable f ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
      (volume : Measure ℝ))) :
    Integrable (fun p : NativeEndProduct K side => f (p.1,p.2.val))
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hr : Integrable f
      ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
        ((volume : Measure ℝ).restrict (Ioi 1))) :=
    hf.mono_measure (Measure.prod_mono (le_refl _) (Measure.restrict_le_self (s := Ioi 1)))
  exact MeasurePreserving.integrable_comp_of_integrable
    (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side) hr

/-- Both actual positive-time product pairings are L1 in the SAME tail
measure. This follows from the original L2 graph and genuine compact test. -/
theorem actualMaximalGraph_positiveTail_integrable
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi) (c : ℝ) :
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualProductTestTranspose _ (Nat.cast_pos.mpr hnu) z₀ A hA hreg g hg hc c
          (p.1,p.2.val))) (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val)) (g (p.1,p.2.val)))
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hleft := actualMaximalProduct_test_pairing_integrable
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hnu)
    z₀ A hA hreg g hg hc u chi hcont hcchi c
  have hright := actualMaximalProduct_source_pairing_integrable
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hnu)
    g hg hc u w chi chiTime hchi hchiTime hcchi c
  constructor
  · exact actualEndProduct_integrable_restrict_realTime side _ hleft
  · exact actualEndProduct_integrable_restrict_realTime side _ hright

/-- The maximal equation is read on the actual retained PositiveTime,
with its original patched-cone times actual Lebesgue-tail measure. -/
theorem actualMaximalGraph_positiveTailIntegral
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hnu) z₀ A hA hreg)†.graph)
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (hsupp : tsupport chi ⊆ Ioi (1 : ℝ)) (c : ℝ) :
    (∫ p : NativeEndProduct K side,
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualProductTestTranspose _ (Nat.cast_pos.mpr hnu) z₀ A hA hreg g hg hc c
          (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
    ∫ p : NativeEndProduct K side,
      inner ℝ (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val)) (g (p.1,p.2.val))
      ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
  have hm := actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side
  have he : MeasurableEmbedding (fun p : NativeEndProduct K side => (p.1,p.2.val)) :=
    (Topology.IsOpenEmbedding.id.prodMap
      Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal).measurableEmbedding
  exact (hm.integral_comp he (fun p => inner ℝ (actualConeProductField _ u chi p)
    (actualProductTestTranspose _ (Nat.cast_pos.mpr hnu) z₀ A hA hreg g hg hc c p))).trans
    ((actualMaximalGraph_productTailIntegral _ (Nat.cast_pos.mpr hnu) z₀ A hA hreg g hg hc
      u w huw chi chiTime hchi hchiTime hcchi hsupp c).trans
        (hm.integral_comp he (fun p => inner ℝ
          (actualConeProductSource _ u w chi chiTime c p) (g p))).symm)

end PhysicalEnd

#print axioms actualMaximalGraph_productTailIntegral
#print axioms actualMaximalGraph_positiveTail_integrable
#print axioms actualMaximalGraph_positiveTailIntegral
end KnotHolonomy.ContractRevision20261029.ActualMaximalEndTailWeak
end
