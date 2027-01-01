import KnotHolonomy.ContractRevision20261030.ActualNormalCovariantCoordinateJets
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
SOURCE_ONLY until the full file has a matching kernel-on receipt.

Only locality of the actual finite reference/LC coordinate recursion is
needed. The input tensor is smooth on the open off-axis region where the
physical jet is read; no full-axis smooth extension is required. Compact
tests are localized within that region by the original cutoff supplier.
The existing globally bounded H^k-to-L2 operator is retained, and local
L2 uniqueness identifies its output with the SAME actual covariant jet.

The final energy statement permits E to meet the axis: it only asks that
almost every point of E lie in the smooth open region. The actual caller
supplies this from the proved nullity of the original normal axis.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualNormalCovariantOffAxisLocality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open NativeModelCovariantTensor NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open NativeNormalCoverCovariantTensor NativeOriginalOrbifoldJetPropagation
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open ActualNormalCovariantSobolevOperator ActualNormalCovariantCoordinateJets

private theorem vanishing_add {a b : 𝓢'(Model 4,ℂ)} {V : Set (Model 4)}
    (ha : Distribution.IsVanishingOn a V) (hb : Distribution.IsVanishingOn b V) :
    Distribution.IsVanishingOn (a+b : 𝓢'(Model 4,ℂ)) V := by
  intro test htest
  change a test+b test=0
  rw [ha test htest,hb test htest,add_zero]

private theorem vanishing_sub {a b : 𝓢'(Model 4,ℂ)} {V : Set (Model 4)}
    (ha : Distribution.IsVanishingOn a V) (hb : Distribution.IsVanishingOn b V) :
    Distribution.IsVanishingOn (a-b : 𝓢'(Model 4,ℂ)) V := by
  intro test htest
  change a test-b test=0
  rw [ha test htest,hb test htest,sub_self]

private theorem vanishing_sum {ι : Type*} (t : Finset ι)
    (a : ι → 𝓢'(Model 4,ℂ)) {V : Set (Model 4)}
    (ha : ∀ i ∈ t, Distribution.IsVanishingOn (a i) V) :
    Distribution.IsVanishingOn (∑ i ∈ t, a i : 𝓢'(Model 4,ℂ)) V := by
  intro test htest
  let e : 𝓢'(Model 4,ℂ) →L[ℂ] ℂ :=
    PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ test
  change e (∑ i ∈ t, a i)=0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => ha i hi test htest

/-- Local uniqueness is isolated before the original geometric carrier
is introduced. Both comparison functions are already genuine L2/Schwartz. -/
private theorem lp_schwartz_ae_of_vanishing
    (V : Set (Model 4)) (hV : IsOpen V)
    (v : Lp ℂ 2 (volume : Measure (Model 4))) (g : 𝓢(Model 4,ℂ))
    (h : Distribution.IsVanishingOn ((v : 𝓢'(Model 4,ℂ))-(g : 𝓢'(Model 4,ℂ))) V) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V → v z=g z := by
  have hv : LocallyIntegrable (v : Model 4 → ℂ) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  have hg : LocallyIntegrable (g : Model 4 → ℂ) volume := g.continuous.locallyIntegrable
  have he := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hv.locallyIntegrableOn V).sub (hg.locallyIntegrableOn V)) (by
      intro test ht hc hs
      let a : 𝓢(Model 4,ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp ht)
      have ha : tsupport (a : Model 4 → ℂ) ⊆ V := by
        exact (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero test).trans hs
      have hz := h a ha
      change (v : 𝓢'(Model 4,ℂ)) a-(g : 𝓢'(Model 4,ℂ)) a=0 at hz
      rw [Lp.toTemperedDistribution_apply,SchwartzMap.coe_apply] at hz
      change (∫ z, (test z : ℂ) • v z)-(∫ z, (test z : ℂ) • g z)=0 at hz
      simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub (hv.integrable_smul_left_of_hasCompactSupport ht.continuous hc)
        (hg.integrable_smul_left_of_hasCompactSupport ht.continuous hc)]
      simpa only [Complex.real_smul,smul_eq_mul] using hz)
  filter_upwards [he] with z hz
  intro hzV
  exact sub_eq_zero.mp (hz hzV)

private theorem lp_energy (v : Lp ℂ 2 (volume : Measure (Model 4))) :
    (∫⁻ z, ‖v z‖ₑ^(2 : ℕ))=‖v‖ₑ^(2 : ℕ) := by
  rw [Lp.enorm_def]
  simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
      (Lp.memLp v).aestronglyMeasurable).symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface d) (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (chi : ActualNormalCompactTest U)

private theorem actualCovariantCoordinateStep_vanishing (p : ℕ)
    (a : ActualCovariantCoordinateArray p (𝓢'(Model 4,ℂ))) (V : Set (Model 4))
    (ha : ∀ index out, Distribution.IsVanishingOn (a index out) V) :
    ∀ index out, Distribution.IsVanishingOn
      (actualCovariantCoordinateStep S hS s U hU hsub chi p a index out) V := by
  intro index out
  let tail : Fin p → Fin 4 := fun i => index i.succ
  have hd := Distribution.TemperedDistribution.IsVanishingOn.lineDerivOp
    (ha tail out) (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))
  have hb := vanishing_sum Finset.univ
    (fun input => smulLeftCLM ℂ (fun z =>
      ((actualCovariantConnectionCutoff S hS s U hU hsub chi (index 0) out input).fn z : ℂ))
      (a tail input)) (fun input _ =>
        Distribution.TemperedDistribution.IsVanishingOn.smulLeftCLM
          (ha tail input)
          (actualCovariantConnectionCutoff S hS s U hU hsub chi (index 0) out input).complex_temperate)
  have hg := vanishing_sum Finset.univ
    (fun slot : Fin p => ∑ l : Fin 4, smulLeftCLM ℂ (fun z =>
      ((actualCovariantChristoffelCutoff S hS s U hU chi l (index 0) (index slot.succ)).fn z : ℂ))
      (a (Function.update tail slot l) out)) (fun slot _ =>
        vanishing_sum Finset.univ _ (fun l _ =>
          Distribution.TemperedDistribution.IsVanishingOn.smulLeftCLM
            (ha (Function.update tail slot l) out)
            (actualCovariantChristoffelCutoff S hS s U hU chi l (index 0) (index slot.succ)).complex_temperate))
  simp only [actualCovariantCoordinateStep,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,lineDerivOpCLM_apply]
  exact vanishing_sub (vanishing_add hd hb) hg

private theorem actualCovariantCoordinateIter_vanishing (p j : ℕ)
    (a : ActualCovariantCoordinateArray p (𝓢'(Model 4,ℂ))) (V : Set (Model 4))
    (ha : ∀ index out, Distribution.IsVanishingOn (a index out) V) :
    ∀ index out, Distribution.IsVanishingOn
      (actualCovariantCoordinateIter S hS s U hU hsub chi p j a index out) V := by
  induction j with
  | zero => exact ha
  | succ j ih =>
      exact actualCovariantCoordinateStep_vanishing S hS s U hU hsub chi
        (tensorRank p j) _ V ih

/-- Agreement as distributions on the same open test region is
preserved by the literal finite covariant-coordinate operator. -/
theorem actualCovariantCoordinateIter_locality (p j : ℕ)
    (a b : ActualCovariantCoordinateArray p (𝓢'(Model 4,ℂ))) (V : Set (Model 4))
    (hab : ∀ index out, Distribution.IsVanishingOn (a index out-b index out) V) :
    ∀ index out, Distribution.IsVanishingOn
      (actualCovariantCoordinateIter S hS s U hU hsub chi p j a index out-
       actualCovariantCoordinateIter S hS s U hU hsub chi p j b index out) V := by
  have hz := actualCovariantCoordinateIter_vanishing S hS s U hU hsub chi p j
    (a-b) V hab
  simpa only [map_sub,Pi.sub_apply] using hz

/-- The globally bounded operator is identified only where the SAME
input is smooth. R is the existing exact L2 map, not a new PDE input. -/
theorem actualCovariantCoordinateL2_same_ae
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z=1) (p k j : ℕ)
    (R : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)) →L[ℂ]
      ActualCovariantCoordinateArray (tensorRank p j) (Lp ℂ 2 (volume : Measure (Model 4))))
    (hR : ∀ b index out, (R b index out : 𝓢'(Model 4,ℂ))=
      actualCovariantCoordinateIter S hS s U hU hsub chi p j
        (fun i o => (b i o).toDistr) index out)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f V)
    (psi : ActualNormalCompactTest U) (hpsi : ∀ z ∈ V, psi.fn z=1)
    (b : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)))
    (hb : ∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
      nativeModelScalarTensorCoefficient coefficientBasis f index out z) 2 volume,
      (b index out).toDistr=nativeRealL2Distribution _ hLp) :
    ∀ index out, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
      R b index out z=(nativeModelScalarTensorCoefficient coefficientBasis
        (actualReferenceCoverTensorJet S hS s f j) index out z : ℂ) := by
  classical
  have hJs : ∀ n : ℕ,
      ContDiffOn ℝ ∞ (actualReferenceCoverTensorJet S hS s f n) V := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
        exact actualModelCovariantTensor_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) _ V hV
          ((referenceCoverCoefficients_condition S hS s).1.mono (hVU.trans hsub)) ih
  have hJ := hJs j
  intro index out
  let g : Model 4 → ℂ := fun z => (nativeModelScalarTensorCoefficient coefficientBasis
    (actualReferenceCoverTensorJet S hS s f j) index out z : ℂ)
  have hg : ContinuousOn g V := Complex.continuous_ofReal.comp_continuousOn
    (nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis V _ hJ index out).continuousOn
  have hv := (Lp.memLp (R b index out)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hzero := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hv.locallyIntegrableOn V).sub (hg.locallyIntegrableOn hV.measurableSet)) (by
      intro test ht hc hs
      obtain ⟨D,hD,hCD,hDV⟩ := exists_compact_between hc hV hs
      obtain ⟨eta,heta,hetac,hetaV,hone,_⟩ := nativeCompactCutoff_exists D V hD hV hDV
      let W : Set (Model 4) := interior D
      have hW : IsOpen W := isOpen_interior
      have hWV : W ⊆ V := interior_subset.trans hDV
      have htestW : tsupport test ⊆ W := hCD
      let a : ActualCovariantCoordinateArray p (𝓢(Model 4,ℂ)) := fun i o =>
        ((hetac.mul_right).comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp
            (nativeLocalCutoff_contDiff V hV _
              (nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis V f hf i o)
              eta heta hetaV))
      have ha (i o z) (hz : z ∈ W) : a i o z=
          (nativeModelScalarTensorCoefficient coefficientBasis f i o z : ℂ) := by
        change ((eta z*nativeModelScalarTensorCoefficient coefficientBasis f i o z : ℝ) : ℂ)=_
        rw [hone z (interior_subset hz),one_mul]
      have hlocal (i o) : Distribution.IsVanishingOn
          ((b i o).toDistr-(a i o : 𝓢'(Model 4,ℂ))) W := by
        obtain ⟨hLp,hbi⟩ := hb i o
        intro t hts
        change (b i o).toDistr t-(a i o : 𝓢'(Model 4,ℂ)) t=0
        rw [hbi,nativeRealL2Distribution_apply,SchwartzMap.coe_apply,sub_eq_zero]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change t z * ((psi.fn z *
            nativeModelScalarTensorCoefficient coefficientBasis f i o z : ℝ) : ℂ) =
              t z • a i o z
          by_cases hz : z ∈ W
          · rw [hpsi z (hWV hz),one_mul,ha i o z hz]
            rfl
          · have htz : t z=0 := image_eq_zero_of_notMem_tsupport (fun hz' => hz (hts hz'))
            simp only [htz,zero_smul,zero_mul]
      let G := actualCovariantSchwartzIter S hS s U hU hsub chi p j a index out
      have hloc := actualCovariantCoordinateIter_locality S hS s U hU hsub chi p j
        (fun i o => (b i o).toDistr) (fun i o => (a i o : 𝓢'(Model 4,ℂ))) W hlocal index out
      have hvan : Distribution.IsVanishingOn
          ((R b index out : 𝓢'(Model 4,ℂ))-(G : 𝓢'(Model 4,ℂ))) W := by
        rw [hR]
        simpa only [G,actualCovariantCoordinateIter_schwartz] using hloc
      have hAE := lp_schwartz_ae_of_vanishing W hW (R b index out) G hvan
      have hG (z) (hz : z ∈ W) : G z=g z :=
        actualCovariantSchwartzIter_eq_coverJet S hS s U hU hsub chi W hW
          (hWV.trans hVU) (fun z hz => hchi z (hWV hz)) p j f
          (hf.mono hWV) a ha index out z hz
      apply integral_eq_zero_of_ae
      filter_upwards [hAE] with z hz
      by_cases ht0 : test z=0
      · simp only [ht0,zero_smul,Pi.zero_apply]
      · have hzW : z ∈ W := htestW (subset_tsupport test ht0)
        change test z • (R b index out z-g z)=0
        rw [hz hzW,hG z hzW,sub_self,smul_zero])
  filter_upwards [hzero] with z hz
  intro hzV
  exact sub_eq_zero.mp (hz hzV)

include hU hsub in
/-- The same H^k witness bounds the actual jet on E even when E meets
an exceptional null set. No smoothness at that null set is assumed. -/
theorem actualCoverCovariantJet_local_Bessel_L2_bound
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z=1)
    (E : Set (Model 4)) (hE : MeasurableSet E)
    (hEV : ∀ᵐ z ∂volume.restrict E, z ∈ V)
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
        (hf : ContDiffOn ℝ ∞ f V)
        (psi : ActualNormalCompactTest U) (hpsi : ∀ z ∈ V, psi.fn z=1)
        (b : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          nativeModelScalarTensorCoefficient coefficientBasis f index out z) 2 volume,
          (b index out).toDistr=nativeRealL2Distribution _ hLp) →
        ∀ index out,
          MemLp (nativeModelScalarTensorCoefficient coefficientBasis
            (actualReferenceCoverTensorJet S hS s f j) index out) 2 (volume.restrict E) ∧
          (∫⁻ z in E, ‖nativeModelScalarTensorCoefficient coefficientBasis
            (actualReferenceCoverTensorJet S hS s f j) index out z‖ₑ^(2 : ℕ)) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  obtain ⟨R,hR,hbound⟩ := exists_actualCovariantCoordinateL2Map S hS s U hU hsub chi p k j hj
  refine ⟨‖R‖ₑ^2,ENNReal.pow_lt_top (by simp),?_⟩
  intro f hf psi hpsi b hb index out
  have hAE := actualCovariantCoordinateL2_same_ae S hS s U hU hsub chi V hV hVU hchi
    p k j R hR f hf psi hpsi b hb index out
  have he : (fun z => (R b index out z).re)=ᵐ[volume.restrict E]
      nativeModelScalarTensorCoefficient coefficientBasis (actualReferenceCoverTensorJet S hS s f j) index out := by
    filter_upwards [ae_restrict_of_ae hAE,hEV] with z hz hzV
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hz hzV)
  have hL2 : MemLp (nativeModelScalarTensorCoefficient coefficientBasis
      (actualReferenceCoverTensorJet S hS s f j) index out) 2 (volume.restrict E) :=
    (memLp_congr_ae he).mp
      (((Lp.memLp (R b index out)).continuousLinearMap_comp Complex.reCLM).restrict E)
  refine ⟨hL2,?_⟩
  have hnorm : ∀ᵐ z ∂volume.restrict E,
      ‖nativeModelScalarTensorCoefficient coefficientBasis
        (actualReferenceCoverTensorJet S hS s f j) index out z‖ₑ^2=‖R b index out z‖ₑ^2 := by
    filter_upwards [ae_restrict_of_ae hAE,hEV] with z hz hzV
    rw [hz hzV]
    simp only [← ofReal_norm,Complex.norm_real]
  have hn : ‖R b index out‖ ≤ ‖R‖*‖b‖ :=
    ((norm_le_pi_norm (R b index) out).trans (norm_le_pi_norm (R b) index)).trans (hbound b)
  calc
    _ = ∫⁻ z in E, ‖R b index out z‖ₑ^2 := lintegral_congr_ae hnorm
    _ ≤ ∫⁻ z, ‖R b index out z‖ₑ^2 := setLIntegral_le_lintegral E _
    _ = ‖R b index out‖ₑ^2 := lp_energy _
    _ ≤ (‖R‖ₑ*‖b‖ₑ)^2 := by
      apply pow_le_pow_left₀ bot_le
      simpa only [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
        using ENNReal.ofReal_le_ofReal hn
    _ = _ := mul_pow _ _ _

#print axioms actualCovariantCoordinateIter_locality
#print axioms actualCovariantCoordinateL2_same_ae
#print axioms actualCoverCovariantJet_local_Bessel_L2_bound
end KnotHolonomy.ContractRevision20261030.ActualNormalCovariantOffAxisLocality
end
