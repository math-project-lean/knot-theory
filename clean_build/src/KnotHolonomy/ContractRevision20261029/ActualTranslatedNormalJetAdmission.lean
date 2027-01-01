import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetArray

/-!
Actual admission of the SAME translated original completed jets to the
fixed normal B/LC weak-jet kernel. All localized distribution equations
are derived from the already proved original full-axis compact tests.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeCovariantCalculus NativeModelScalarCoordinates NativeModelCovariantPartialBounds
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains
open ActualTranslatedNormalTensorJet ActualTranslatedNormalWeakJets ActualTranslatedNormalPartials
open ActualTranslatedNormalWeakPartials ActualNormalJetGraphEstimate ActualTranslatedNormalJetArray

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
  (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hsub hend ht hUQ in
theorem actualTranslatedScalarJet_cutoff_memLp
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : ActualNormalCompactTest U) :
    MemLp (fun z => ψ.fn z * actualTranslatedScalarJet S hS
      side anchor c hc q₀ s p k v j index out z) 2 volume := by
  exact nativeLocallyL2_compact_mul_memLp U _ ψ.fn
    (actualTranslatedScalarJet_locallyL2 S hS side anchor q₀ s U (hUQ.trans hsub)
      (fun z hz => hend z (hUQ hz)) (fun z hz => ht z (hUQ hz)) c hc p k v j index out)
    (tsupport ψ.fn) ψ.compact ψ.subset ψ.smooth.continuous.continuousOn
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)

include hUQ in
theorem actualTranslatedNormalJetArray_cutoff_distribution
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : ActualNormalCompactTest U)
    (hLp : MemLp (fun z => ψ.fn z * actualTranslatedScalarJet S hS
      side anchor c hc q₀ s p k v j index out z) 2 volume) :
    actualNormalJetCutoff p k j index out ψ.fn
      (actualTranslatedNormalJetArray S hS side anchor q₀ s Q hQ hsub hend ht c hc p k v) =
      nativeRealL2Distribution (fun z => ψ.fn z * actualTranslatedScalarJet S hS
        side anchor c hc q₀ s p k v j index out z) hLp := by
  ext test
  change (smulLeftCLM ℂ (fun z => (ψ.fn z : ℂ))
    (Lp.toTemperedDistribution (actualTranslatedNormalJetArray S hS
      side anchor q₀ s Q hQ hsub hend ht c hc p k v j index out))) test = _
  rw [TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply,
    nativeRealL2Distribution_apply]
  apply integral_congr_ae
  filter_upwards [actualTranslatedNormalJetArray_ae S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v j index out] with z hz
  rw [SchwartzMap.smulLeftCLM_apply_apply ψ.complex_temperate,hz]
  simp only [smul_eq_mul,Complex.ofReal_mul]
  by_cases hzQ : z ∈ Q
  · rw [Set.indicator_of_mem hzQ]
    ring
  · have hzψ : ψ.fn z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hzQ (hUQ (ψ.subset h)))
    simp only [Set.indicator_of_notMem hzQ,hzψ,Complex.ofReal_zero,zero_mul,mul_zero]

include hU hUQ in
/-- No weak-jet equation is assumed here: the original completed
tensor's SAME actual translated array satisfies every defining equation
of the fixed normal kernel, including tests meeting the axis. -/
theorem actualTranslatedNormalJetArray_mem_domain
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    actualTranslatedNormalJetArray S hS side anchor q₀ s Q hQ hsub hend ht c hc p k v ∈
      ActualNormalJetDomain S hS s U p k := by
  let x := actualTranslatedNormalJetArray S hS side anchor q₀ s Q hQ hsub hend ht c hc p k v
  let cut (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) (ψ : ActualNormalCompactTest U) : Model 4 → ℝ :=
    fun z => ψ.fn z * actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j index out z
  have hcut (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) (ψ : ActualNormalCompactTest U) : MemLp (cut j index out ψ) 2 volume :=
    actualTranslatedScalarJet_cutoff_memLp S hS side anchor q₀ s Q hsub hend ht U hUQ
      c hc p k v j index out ψ
  have hembed (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) (ψ : ActualNormalCompactTest U) :
      actualNormalJetCutoff p k j index out ψ.fn x =
        nativeRealL2Distribution (cut j index out ψ) (hcut j index out ψ) :=
    actualTranslatedNormalJetArray_cutoff_distribution S hS side anchor q₀ s Q hQ hsub hend ht U hUQ
      c hc p k v j index out ψ (hcut j index out ψ)
  change actualNormalJetConstraints S hS s U p k x =
    (fun _ _ _ _ _ => (0 : 𝓢'(Model 4,ℂ)))
  funext j i index out ψ
  change (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
    (actualNormalJetCutoff p k j.castSucc index out ψ.fn x) -
      (actualNormalJetPartial S hS s p k j i index out ψ.fn x +
        actualNormalJetCutoff p k j.castSucc index out (ψ.derivative i).fn x)) = 0
  apply sub_eq_zero.mpr
  let f := actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j.castSucc index out
  let g := actualTranslatedScalarPartial S hS side anchor c hc q₀ s p k v j i index out
  have hf : LocallyL2 U f := actualTranslatedScalarJet_locallyL2 S hS side anchor q₀ s U
    (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) (fun z hz => ht z (hUQ hz))
    c hc p k v j.castSucc index out
  have hg : LocallyL2 U g := actualTranslatedScalarPartial_locallyL2 S hS side anchor q₀ s U
    (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) (fun z hz => ht z (hUQ hz))
    c hc p k v j i index out
  have hweak := actualTranslatedScalarJet_test_identity S hS side anchor q₀ s U hU
    (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) (fun z hz => ht z (hUQ hz))
    c hc p k v j i index out
  have hd := nativeLocalWeakDirectional_cutoff_distribution U f g
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hf hg hweak ψ.fn ψ.smooth ψ.compact ψ.subset
  dsimp only at hd
  rw [hembed j.castSucc index out ψ]
  rw [hd]
  have hB := (referenceCoverCoefficients_condition S hS s).1.mono (hUQ.trans hsub)
  let ψB (input : Fin coefficientDimension) : ActualNormalCompactTest U :=
    ψ.mulLocal hU (nativeModelConnectionScalarCoefficient coefficientBasis
      (referenceCoverCoefficients S hS s) i out input)
      (nativeModelConnectionScalarCoefficient_contDiffOn coefficientBasis
        (referenceCoverCoefficients S hS s) U hB i out input)
  let ψG (slot : Fin (tensorRank p j.val)) (l : Fin 4) : ActualNormalCompactTest U :=
    ψ.mulLocal hU
      (fun z => christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z l i (index slot))
      (actualModelChristoffel_contDiff (actualAtlasCoverSmoothMetric S hS s) l i (index slot)).contDiffOn
  let Bsum : Model 4 → ℝ := fun z => ∑ input, cut j.castSucc index input (ψB input) z
  let Gsum : Model 4 → ℝ := fun z => ∑ slot, ∑ l, cut j.castSucc (Function.update index slot l) out (ψG slot l) z
  have hBsum : MemLp Bsum 2 volume := memLp_finsetSum Finset.univ (fun input _ => hcut _ _ _ (ψB input))
  have hGsum : MemLp Gsum 2 volume := memLp_finsetSum Finset.univ
    (fun slot _ => memLp_finsetSum Finset.univ (fun l _ => hcut _ _ _ (ψG slot l)))
  let a : Model 4 → ℝ := (cut j.succ (Fin.cons i index) out ψ - Bsum) + Gsum +
    cut j.castSucc index out (ψ.derivative i)
  have ha : MemLp a 2 volume := (((hcut _ _ _ ψ).sub hBsum).add hGsum).add (hcut _ _ _ (ψ.derivative i))
  have hformula (z : Model 4) : ψ.fn z * g z +
      fderiv ℝ ψ.fn z (EuclideanSpace.basisFun (Fin 4) ℝ i) * f z = a z := by
    have h := nativeModelScalarPartialCoefficient_eq coefficientBasis
      (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
      (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.castSucc)
      (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.succ) i index out z
    change g z = _ at h
    rw [h]
    simp only [a,cut,Bsum,Gsum,ψB,ψG,ActualNormalCompactTest.mulLocal,
      ActualNormalCompactTest.derivative,Pi.add_apply,Pi.sub_apply,actualTranslatedScalarJet,
      f,mul_add,mul_sub,Finset.mul_sum,mul_assoc]
  have hsumB : nativeRealL2Distribution Bsum hBsum =
      ∑ input, actualNormalJetCutoff p k j.castSucc index input (ψB input).fn x := by
    rw [nativeRealL2Distribution_finsetSum Finset.univ
      (fun input => cut j.castSucc index input (ψB input))
      (fun input => hcut _ _ _ (ψB input))]
    apply Finset.sum_congr rfl
    intro input _
    exact (hembed j.castSucc index input (ψB input)).symm
  have hsumG : nativeRealL2Distribution Gsum hGsum =
      ∑ slot, ∑ l, actualNormalJetCutoff p k j.castSucc (Function.update index slot l) out (ψG slot l).fn x := by
    rw [nativeRealL2Distribution_finsetSum Finset.univ
      (fun slot z => ∑ l, cut j.castSucc (Function.update index slot l) out (ψG slot l) z)
      (fun slot => memLp_finsetSum Finset.univ (fun l _ => hcut _ _ _ (ψG slot l)))]
    apply Finset.sum_congr rfl
    intro slot _
    rw [nativeRealL2Distribution_finsetSum Finset.univ
      (fun l => cut j.castSucc (Function.update index slot l) out (ψG slot l))
      (fun l => hcut _ _ _ (ψG slot l))]
    apply Finset.sum_congr rfl
    intro l _
    exact (hembed j.castSucc (Function.update index slot l) out (ψG slot l)).symm
  rw [nativeRealL2Distribution_ae_congr _ a _ ha (Eventually.of_forall hformula)]
  change nativeRealL2Distribution
    ((cut j.succ (Fin.cons i index) out ψ-Bsum)+Gsum+cut j.castSucc index out (ψ.derivative i)) _ = _
  rw [nativeRealL2Distribution_add _ _ (((hcut j.succ (Fin.cons i index) out ψ).sub hBsum).add hGsum)
      (hcut j.castSucc index out (ψ.derivative i)),
    nativeRealL2Distribution_add _ _ ((hcut j.succ (Fin.cons i index) out ψ).sub hBsum) hGsum,
    nativeRealL2Distribution_sub _ _ (hcut j.succ (Fin.cons i index) out ψ) hBsum,
    hsumB,hsumG,← hembed j.succ (Fin.cons i index) out ψ,← hembed j.castSucc index out (ψ.derivative i)]
  simp only [actualNormalJetPartial,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ψB,ψG,ActualNormalCompactTest.mulLocal]
  rfl

#print axioms actualTranslatedNormalJetArray_mem_domain
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetAdmission
end
