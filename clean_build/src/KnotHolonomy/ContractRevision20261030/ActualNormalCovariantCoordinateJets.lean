import KnotHolonomy.ContractRevision20261030.ActualNormalCovariantSobolevOperator

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

Identify the fixed finite coordinate operator with the SAME smooth
normal lift on the open set where the coefficient cutoff is one. A
separate value cutoff supplies a Schwartz function without extending
the original chart or imposing compact support on the physical tensor.

The H^k witness is retained literally, and the output bound is the L2
energy of each actual covariant coordinate on a prescribed inner set.
Only the original B/LC recursion is used. The physical metric and measure
comparison is not asserted by this coefficient-only module.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualNormalCovariantCoordinateJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open NativeModelCovariantPartials NativeModelCovariantTensor NativeModelCovariantPartialBounds
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open NativeNormalCoverCovariantTensor NativeOriginalOrbifoldJetPropagation
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030.ActualNormalCovariantSobolevOperator

private theorem schwartz_multiplier_distribution
    (g : Model 4 → ℂ) (hg : g.HasTemperateGrowth) (f : 𝓢(Model 4,ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ g f : 𝓢'(Model 4,ℂ)) =
      smulLeftCLM ℂ g (f : 𝓢'(Model 4,ℂ)) := by
  ext test
  rw [SchwartzMap.coe_apply,TemperedDistribution.smulLeftCLM_apply_apply,SchwartzMap.coe_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change test z • (SchwartzMap.smulLeftCLM ℂ g f) z =
      (SchwartzMap.smulLeftCLM ℂ g test) z • f z
    rw [SchwartzMap.smulLeftCLM_apply_apply hg,SchwartzMap.smulLeftCLM_apply_apply hg]
    simp only [smul_eq_mul]
    ring

private theorem schwartz_energy (f : 𝓢(Model 4,ℂ)) :
    (∫⁻ z, ‖f z‖ₑ^(2 : ℕ)) = ‖f.toLp 2 (volume : Measure (Model 4))‖ₑ^(2 : ℕ) := by
  have he : eLpNorm f 2 (volume : Measure (Model 4))^(2 : ℕ) = ∫⁻ z, ‖f z‖ₑ^(2 : ℕ) := by
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        (f.memLp 2 (volume : Measure (Model 4))).aestronglyMeasurable
  rw [Lp.enorm_def,eLpNorm_congr_ae (f.coeFn_toLp 2 (volume : Measure (Model 4)))]
  exact he.symm

private theorem realCutoff_schwartz_distribution
    (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hLp : MemLp f 2 volume) :
    (((hc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hf)) : 𝓢'(Model 4,ℂ)) =
      nativeRealL2Distribution f hLp := by
  ext test
  rw [SchwartzMap.coe_apply,nativeRealL2Distribution_apply]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface d) (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (chi : ActualNormalCompactTest U)

def actualCovariantSchwartzStep (p : ℕ)
    (f : ActualCovariantCoordinateArray p (𝓢(Model 4,ℂ))) :
    ActualCovariantCoordinateArray (p+1) (𝓢(Model 4,ℂ)) := fun index out =>
  ∂_{EuclideanSpace.basisFun (Fin 4) ℝ (index 0)} (f (fun j => index j.succ) out) +
    (∑ input : Fin coefficientDimension, SchwartzMap.smulLeftCLM ℂ (fun z =>
      ((actualCovariantConnectionCutoff S hS s U hU hsub chi (index 0) out input).fn z : ℂ))
      (f (fun j => index j.succ) input)) -
    ∑ slot : Fin p, ∑ l : Fin 4, SchwartzMap.smulLeftCLM ℂ (fun z =>
      ((actualCovariantChristoffelCutoff S hS s U hU chi l (index 0) (index slot.succ)).fn z : ℂ))
      (f (Function.update (fun j => index j.succ) slot l) out)

def actualCovariantSchwartzIter (p : ℕ) : (j : ℕ) →
    ActualCovariantCoordinateArray p (𝓢(Model 4,ℂ)) →
      ActualCovariantCoordinateArray (tensorRank p j) (𝓢(Model 4,ℂ))
  | 0, f => f
  | j+1, f => actualCovariantSchwartzStep S hS s U hU hsub chi
      (tensorRank p j) (actualCovariantSchwartzIter p j f)

private theorem actualCovariantCoordinateStep_schwartz (p : ℕ)
    (f : ActualCovariantCoordinateArray p (𝓢(Model 4,ℂ))) (index) (out) :
    actualCovariantCoordinateStep S hS s U hU hsub chi p
      (fun i o => (f i o : 𝓢'(Model 4,ℂ))) index out =
      (actualCovariantSchwartzStep S hS s U hU hsub chi p f index out : 𝓢'(Model 4,ℂ)) := by
  simp only [actualCovariantCoordinateStep,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,lineDerivOpCLM_apply]
  change (∂_{EuclideanSpace.basisFun (Fin 4) ℝ (index 0)}
    (f (fun j => index j.succ) out : 𝓢'(Model 4,ℂ))) +
    (∑ input : Fin coefficientDimension, smulLeftCLM ℂ (fun z =>
      ((actualCovariantConnectionCutoff S hS s U hU hsub chi (index 0) out input).fn z : ℂ))
      (f (fun j => index j.succ) input : 𝓢'(Model 4,ℂ))) -
    (∑ slot : Fin p, ∑ l : Fin 4, smulLeftCLM ℂ (fun z =>
      ((actualCovariantChristoffelCutoff S hS s U hU chi l (index 0) (index slot.succ)).fn z : ℂ))
      (f (Function.update (fun j => index j.succ) slot l) out : 𝓢'(Model 4,ℂ))) =
    SchwartzMap.toTemperedDistributionCLM (Model 4) ℂ volume
      (actualCovariantSchwartzStep S hS s U hU hsub chi p f index out)
  simp only [actualCovariantSchwartzStep,map_sub,map_add,map_sum]
  rw [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro input _
    exact (schwartz_multiplier_distribution _
      (actualCovariantConnectionCutoff S hS s U hU hsub chi (index 0) out input).complex_temperate _).symm
  · apply Finset.sum_congr rfl
    intro slot _
    apply Finset.sum_congr rfl
    intro l _
    exact (schwartz_multiplier_distribution _
      (actualCovariantChristoffelCutoff S hS s U hU chi l (index 0) (index slot.succ)).complex_temperate _).symm

theorem actualCovariantCoordinateIter_schwartz (p j : ℕ)
    (f : ActualCovariantCoordinateArray p (𝓢(Model 4,ℂ))) :
    actualCovariantCoordinateIter S hS s U hU hsub chi p j
      (fun i o => (f i o : 𝓢'(Model 4,ℂ))) =
      fun i o => (actualCovariantSchwartzIter S hS s U hU hsub chi p j f i o : 𝓢'(Model 4,ℂ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change actualCovariantCoordinateStep S hS s U hU hsub chi (tensorRank p j)
        (actualCovariantCoordinateIter S hS s U hU hsub chi p j _) = _
      rw [ih]
      funext index out
      exact actualCovariantCoordinateStep_schwartz S hS s U hU hsub chi _ _ index out

private theorem actualModel_covariant_scalar (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z)
    (index : Fin (p+1) → Fin 4) (out : Fin coefficientDimension) :
    nativeModelScalarTensorCoefficient coefficientBasis
      (actualReferenceCoverCovariantTensor S hS s f) index out z =
      fderiv ℝ (nativeModelScalarTensorCoefficient coefficientBasis f (fun j => index j.succ) out) z
        (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) +
      (∑ input : Fin coefficientDimension,
        nativeModelConnectionScalarCoefficient coefficientBasis (referenceCoverCoefficients S hS s)
          (index 0) out input z * nativeModelScalarTensorCoefficient coefficientBasis f
            (fun j => index j.succ) input z) -
      ∑ slot : Fin p, ∑ l : Fin 4,
        christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z l (index 0) (index slot.succ) *
          nativeModelScalarTensorCoefficient coefficientBasis f
            (Function.update (fun j => index j.succ) slot l) out z := by
  let tail : Fin p → Fin 4 := fun j => index j.succ
  have hp := actualModelTensorCoefficient_partial_eq (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) f z hf (index 0) tail
  have hs := congrArg (fun w => coefficientBasis.repr w out) hp
  rw [← nativeModelScalarTensorCoefficient_fderiv coefficientBasis f z hf (index 0) tail out] at hs
  change fderiv ℝ (nativeModelScalarTensorCoefficient coefficientBasis f tail out) z
    (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) =
      nativeModelScalarPartialCoefficient coefficientBasis (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) f (actualReferenceCoverCovariantTensor S hS s f)
        (index 0) tail out z at hs
  rw [nativeModelScalarPartialCoefficient_eq] at hs
  have hi : Fin.cons (index 0) tail = index := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [hi] at hs
  dsimp only [tail] at hs
  linarith only [hs]

include hsub in
private theorem coverJet_contDiffOn (p j : ℕ) (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (actualReferenceCoverTensorJet S hS s f j) V := by
  induction j with
  | zero => exact hf
  | succ j ih =>
      exact actualModelCovariantTensor_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) _ V hV
        ((referenceCoverCoefficients_condition S hS s).1.mono (hVU.trans hsub)) ih

/-- The finite recursion agrees on an open set, including the axis,
with the actual normal covariant jet of the same smooth lift. -/
theorem actualCovariantSchwartzIter_eq_coverJet
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1) (p j : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f V)
    (a : ActualCovariantCoordinateArray p (𝓢(Model 4,ℂ)))
    (ha : ∀ index out z, z ∈ V → a index out z =
      (nativeModelScalarTensorCoefficient coefficientBasis f index out z : ℂ)) :
    ∀ index out z, z ∈ V →
      actualCovariantSchwartzIter S hS s U hU hsub chi p j a index out z =
        (nativeModelScalarTensorCoefficient coefficientBasis
          (actualReferenceCoverTensorJet S hS s f j) index out z : ℂ) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
      intro index out z hz
      dsimp only [tensorRank] at index
      let F := actualReferenceCoverTensorJet S hS s f j
      let tail : Fin (tensorRank p j) → Fin 4 := fun l => index l.succ
      let g := nativeModelScalarTensorCoefficient coefficientBasis F tail out
      have hF := coverJet_contDiffOn S hS s U hsub p j V hV hVU f hf
      have hFd := (hF.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
      have hgd := ((nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis V F hF tail out).contDiffAt
        (hV.mem_nhds hz)).differentiableAt (by simp)
      have he : (fun y => actualCovariantSchwartzIter S hS s U hU hsub chi p j a tail out y)
          =ᶠ[𝓝 z] (fun y => (g y : ℂ)) := by
        filter_upwards [hV.mem_nhds hz] with y hy
        exact ih tail out y hy
      have hd := congrArg (fun L : Model 4 →L[ℝ] ℂ => L (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))) he.fderiv_eq
      have hcast := congrArg (fun L : Model 4 →L[ℝ] ℂ =>
        L (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)))
        (Complex.ofRealCLM.hasFDerivAt.comp z hgd.hasFDerivAt).fderiv
      simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply] at hcast
      have hcast' : (fderiv ℝ (fun y => (g y : ℂ)) z)
          (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) =
          ((fderiv ℝ g z) (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) : ℂ) := by
        simpa only [Function.comp_def,Complex.ofRealCLM_apply,g] using hcast
      have hd' : (fderiv ℝ
          (actualCovariantSchwartzIter S hS s U hU hsub chi p j a tail out) z)
          (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) =
          ((fderiv ℝ g z) (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) : ℂ) :=
        hd.trans hcast'
      dsimp only [tail] at hd'
      have hformula := actualModel_covariant_scalar S hS s (tensorRank p j) F z hFd index out
      change actualCovariantSchwartzStep S hS s U hU hsub chi (tensorRank p j)
        (actualCovariantSchwartzIter S hS s U hU hsub chi p j a) index out z = _
      simp only [actualCovariantSchwartzStep,SchwartzMap.add_apply,SchwartzMap.sub_apply,
        SchwartzMap.sum_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,
        SchwartzMap.smulLeftCLM_apply_apply
          (actualCovariantConnectionCutoff S hS s U hU hsub chi (index 0) out _).complex_temperate,
        SchwartzMap.smulLeftCLM_apply_apply
          (actualCovariantChristoffelCutoff S hS s U hU chi _ (index 0) _).complex_temperate,
        smul_eq_mul]
      rw [hd']
      simp_rw [ih _ _ z hz]
      simp only [actualCovariantConnectionCutoff,actualCovariantChristoffelCutoff,
        ActualNormalCompactTest.mulLocal,hchi z hz,one_mul]
      simpa only [actualReferenceCoverTensorJet_succ,F,g,tail,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul]
        using (congrArg Complex.ofReal hformula).symm

private def scalarCutoffSchwartz (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f U) (psi : ActualNormalCompactTest U)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) : 𝓢(Model 4,ℂ) :=
  ((psi.compact.mul_right).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (nativeLocalCutoff_contDiff U hU _
        (nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis U f hf index out)
        psi.fn psi.smooth psi.subset))

include hU hsub in
/-- The fixed patch constant is selected before the smooth lift, the
value cutoff, and its actual Bessel witnesses. The integrated scalar is
the literal original covariant-cover coefficient of that same lift. -/
theorem actualCoverCovariantJet_cutoff_Bessel_L2_bound
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1) (E : Set (Model 4))
    (hE : MeasurableSet E) (hEV : E ⊆ V)
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
        (hf : ContDiffOn ℝ ∞ f U) (psi : ActualNormalCompactTest U),
        (∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1)) →
        ∀ b : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          nativeModelScalarTensorCoefficient coefficientBasis f index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution _ hLp) →
        ∀ index out,
          (∫⁻ z in E, ‖nativeModelScalarTensorCoefficient coefficientBasis
            (actualReferenceCoverTensorJet S hS s f j) index out z‖ₑ^(2 : ℕ)) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  obtain ⟨R,hR,hbound⟩ := exists_actualCovariantCoordinateL2Map S hS s U hU hsub chi p k j hj
  refine ⟨‖R‖ₑ^2,ENNReal.pow_lt_top (by simp),?_⟩
  intro f hf psi hpsi b hb index out
  let a := scalarCutoffSchwartz U hU p f hf psi
  have hab (i o) : (b i o).toDistr = (a i o : 𝓢'(Model 4,ℂ)) := by
    obtain ⟨hLp,hbi⟩ := hb i o
    exact hbi.trans (realCutoff_schwartz_distribution _
      (nativeLocalCutoff_contDiff U hU _
        (nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis U f hf i o)
        psi.fn psi.smooth psi.subset) psi.compact.mul_right hLp).symm
  let g := actualCovariantSchwartzIter S hS s U hU hsub chi p j a index out
  have hdist : (R b index out : 𝓢'(Model 4,ℂ)) = (g : 𝓢'(Model 4,ℂ)) := by
    rw [hR]
    simp_rw [hab]
    exact congrFun (congrFun
      (actualCovariantCoordinateIter_schwartz S hS s U hU hsub chi p j a) index) out
  have hLpEq : R b index out = g.toLp 2 (volume : Measure (Model 4)) := by
    have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Model 4)) 2) :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    apply hinj
    exact hdist.trans (Lp.toTemperedDistribution_toLp_eq g).symm
  have hpoint (z) (hz : z ∈ E) :
      ‖nativeModelScalarTensorCoefficient coefficientBasis
        (actualReferenceCoverTensorJet S hS s f j) index out z‖ₑ^2 = ‖g z‖ₑ^2 := by
    have hnear : {y | y ∈ V ∧ psi.fn y = 1} ∈ 𝓝 z :=
      Filter.Eventually.and
        (show ∀ᶠ y in 𝓝 z, y ∈ V from hV.mem_nhds (hEV hz)) (hpsi z hz)
    obtain ⟨W,hWsub,hW,hzW⟩ := mem_nhds_iff.mp hnear
    have hWV : W ⊆ V := fun _ hy => (hWsub hy).1
    have ha (i o y) (hy : y ∈ W) : a i o y =
        (nativeModelScalarTensorCoefficient coefficientBasis f i o y : ℂ) := by
      change ((psi.fn y*nativeModelScalarTensorCoefficient coefficientBasis f i o y : ℝ) : ℂ) = _
      rw [(hWsub hy).2,one_mul]
    dsimp only [g]
    rw [actualCovariantSchwartzIter_eq_coverJet S hS s U hU hsub chi W hW (hWV.trans hVU)
      (fun y hy => hchi y (hWV hy))
      p j f (hf.mono (hWV.trans hVU)) a ha index out z hzW]
    simp only [← ofReal_norm,Complex.norm_real]
  have hn : ‖R b index out‖ ≤ ‖R‖*‖b‖ :=
    ((norm_le_pi_norm (R b index) out).trans (norm_le_pi_norm (R b) index)).trans (hbound b)
  calc
    _ = ∫⁻ z in E, ‖g z‖ₑ^2 := setLIntegral_congr_fun hE hpoint
    _ ≤ ∫⁻ z, ‖g z‖ₑ^2 := setLIntegral_le_lintegral E _
    _ = ‖R b index out‖ₑ^2 := by rw [schwartz_energy,← hLpEq]
    _ ≤ (‖R‖ₑ*‖b‖ₑ)^2 := by
      apply pow_le_pow_left₀ bot_le
      simpa only [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal hn
    _ = _ := mul_pow _ _ _

#print axioms actualCovariantCoordinateIter_schwartz
#print axioms actualCovariantSchwartzIter_eq_coverJet
#print axioms actualCoverCovariantJet_cutoff_Bessel_L2_bound
end KnotHolonomy.ContractRevision20261030.ActualNormalCovariantCoordinateJets
end
