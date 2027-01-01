import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantCoordinateJets
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetAdmission

/-!
SOURCE_ONLY: no native execution or recursive axiom audit.

The existing fixed ordinary Schwartz covariance operator is identified
with the SAME physical native covariant jets after the genuine outward
end translation. Its connection and LC coefficients are the original
baseline coefficients by the actual all-rank translated formula.

The constant is chosen before every shift and physical tensor. Smoothness
is only the original physical SmoothTensor, already supplied for the
actual genuine-output solution; no new high-jet or full normal-axis
smoothness premise is added. Neighborhood-one at all E points preserves
the jets on its boundary as well as its interior.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoordinateJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (chartDomain)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCovariantSobolevOperator ActualOrdinaryCovariantCoordinateJets
open ActualTranslatedOrdinaryTensorReadout ActualTranslatedOrdinaryCovariantCoefficients
open ActualTranslatedOrdinarySmoothJetAdmission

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
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion)
  (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ U, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ U, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
  (chi : ActualNormalCompactTest U)

include hS hend ht in
/-- The unchanged finite ordinary operator differentiates the literal
translated coefficient, including every reference and LC term. -/
theorem actualTranslatedOrdinaryCovariantSchwartzIter_eq_jet
    (c : ℝ) (hc : 0 ≤ c)
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1) (p j : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (a : ActualOrdinaryCoordinateArray p (𝓢(Model 4,ℂ)))
    (ha : ∀ index out z, z ∈ V → a index out z =
      (actualTranslatedOrdinaryScalar S side anchor c hc q T index out z : ℂ)) :
    ∀ index out z, z ∈ V →
      actualOrdinaryCovariantSchwartzIter S q U hU hsub chi p j a index out z =
        (actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index out z : ℂ) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
      intro index out z hz
      dsimp only [tensorRank] at index
      let Tj := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
        S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j
      let tail : Fin (tensorRank p j) → Fin 4 := fun l => index l.succ
      let g := actualTranslatedOrdinaryScalar S side anchor c hc q Tj.val tail out
      have hgd : DifferentiableAt ℝ g z :=
        ((actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q V
          (hVU.trans hsub) (fun y hy => hend y (hVU hy)) Tj.val Tj.property tail out).contDiffAt
          (hV.mem_nhds hz)).differentiableAt (by simp)
      have he : (fun y => actualOrdinaryCovariantSchwartzIter S q U hU hsub chi p j a tail out y)
          =ᶠ[𝓝 z] (fun y => (g y : ℂ)) := by
        filter_upwards [hV.mem_nhds hz] with y hy
        exact ih tail out y hy
      have hd := congrArg (fun L : Model 4 →L[ℝ] ℂ => L (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))) he.fderiv_eq
      have hcast := congrArg (fun L : Model 4 →L[ℝ] ℂ =>
        L (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)))
        (Complex.ofRealCLM.hasFDerivAt.comp z hgd.hasFDerivAt).fderiv
      simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply] at hcast
      change fderiv ℝ (fun y => (g y : ℂ)) z
        (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) =
          (fderiv ℝ g z (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) : ℂ) at hcast
      rw [hcast] at hd
      have hformula := actualTranslatedOrdinaryScalar_covariant_formula S hS side anchor c hc q
        Tj.val Tj.property z (hsub (hVU hz)) (hend z (hVU hz)) (ht z (hVU hz))
        (index 0) tail out
      have hi : Fin.cases (index 0) tail = index := by
        funext i
        refine Fin.cases ?_ (fun l => ?_) i <;> rfl
      rw [hi] at hformula
      change actualOrdinaryCovariantSchwartzStep S q U hU hsub chi (tensorRank p j)
        (actualOrdinaryCovariantSchwartzIter S q U hU hsub chi p j a) index out z = _
      simp only [actualOrdinaryCovariantSchwartzStep,SchwartzMap.add_apply,SchwartzMap.sub_apply,
        SchwartzMap.sum_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,
        SchwartzMap.smulLeftCLM_apply_apply
          (actualOrdinaryCovariantConnectionCutoff S q U hU hsub chi (index 0) out _).complex_temperate,
        SchwartzMap.smulLeftCLM_apply_apply
          (actualOrdinaryCovariantChristoffelCutoff S q U hU hsub chi _ (index 0) _).complex_temperate,
        smul_eq_mul]
      rw [hd]
      simp_rw [ih _ _ z hz]
      simp only [actualOrdinaryCovariantConnectionCutoff,actualOrdinaryCovariantChristoffelCutoff,
        ActualNormalCompactTest.mulLocal,hchi z hz,one_mul]
      simpa only [actualTranslatedOrdinarySmoothScalarJet,nativeSmoothTensorJet_succ,
        Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Tj,tail,g]
        using (congrArg Complex.ofReal hformula).symm

private def translatedScalarCutoffSchwartz
    (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (psi : ActualNormalCompactTest U)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) : 𝓢(Model 4,ℂ) :=
  ((psi.compact.mul_right).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (nativeLocalCutoff_contDiff U hU _
        (actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q U hsub hend T hT index out)
        psi.fn psi.smooth psi.subset))

include hS hU hsub hend ht in
/-- One fixed coordinate operator controls the SAME translated native
j-th scalar jet. The H^k witness is retained, and C precedes c and T. -/
theorem actualTranslatedOrdinaryCovariantJet_cutoff_Bessel_L2_bound
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1) (E : Set (Model 4))
    (hE : MeasurableSet E) (hEV : E ⊆ V)
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (c : ℝ) (hc : 0 ≤ c)
        (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (psi : ActualNormalCompactTest U),
        (∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1)) →
        ∀ b : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution _ hLp) →
        ∀ index out,
          (∫⁻ z in E, ‖actualTranslatedOrdinarySmoothScalarJet
            S side anchor c hc q p T hT j index out z‖ₑ^(2 : ℕ)) ≤
              C*‖b‖ₑ^(2 : ℕ) := by
  obtain ⟨R,hR,hbound⟩ := exists_actualOrdinaryCovariantCoordinateL2Map S q U hU hsub chi p k j hj
  refine ⟨‖R‖ₑ^2,ENNReal.pow_lt_top (by simp),?_⟩
  intro c hc T hT psi hpsi b hb index out
  let a := translatedScalarCutoffSchwartz S side anchor q U hU hsub hend c hc p T hT psi
  have hab (i o) : (b i o).toDistr = (a i o : 𝓢'(Model 4,ℂ)) := by
    obtain ⟨hLp,hbi⟩ := hb i o
    exact hbi.trans (realCutoff_schwartz_distribution _
      (nativeLocalCutoff_contDiff U hU _
        (actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q U hsub hend T hT i o)
        psi.fn psi.smooth psi.subset) psi.compact.mul_right hLp).symm
  let g := actualOrdinaryCovariantSchwartzIter S q U hU hsub chi p j a index out
  have hdist : (R b index out : 𝓢'(Model 4,ℂ)) = (g : 𝓢'(Model 4,ℂ)) := by
    rw [hR]
    simp_rw [hab]
    exact congrFun (congrFun
      (actualOrdinaryCovariantCoordinateIter_schwartz S q U hU hsub chi p j a) index) out
  have hLpEq : R b index out = g.toLp 2 (volume : Measure (Model 4)) := by
    have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Model 4)) 2) :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    apply hinj
    exact hdist.trans (Lp.toTemperedDistribution_toLp_eq g).symm
  have hpoint (z) (hz : z ∈ E) :
      ‖actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index out z‖ₑ^2 =
        ‖g z‖ₑ^2 := by
    have hnear : {y | y ∈ V ∧ psi.fn y = 1} ∈ 𝓝 z :=
      Filter.Eventually.and
        (show ∀ᶠ y in 𝓝 z, y ∈ V from hV.mem_nhds (hEV hz)) (hpsi z hz)
    obtain ⟨W,hWsub,hW,hzW⟩ := mem_nhds_iff.mp hnear
    have hWV : W ⊆ V := fun _ hy => (hWsub hy).1
    have ha (i o y) (hy : y ∈ W) : a i o y =
        (actualTranslatedOrdinaryScalar S side anchor c hc q T i o y : ℂ) := by
      change ((psi.fn y*actualTranslatedOrdinaryScalar S side anchor c hc q T i o y : ℝ) : ℂ) = _
      rw [(hWsub hy).2,one_mul]
    dsimp only [g]
    rw [actualTranslatedOrdinaryCovariantSchwartzIter_eq_jet S hS side anchor q U hU hsub hend ht
      chi c hc W hW (hWV.trans hVU) (fun y hy => hchi y (hWV hy)) p j T hT a ha index out z hzW]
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

#print axioms actualTranslatedOrdinaryCovariantSchwartzIter_eq_jet
#print axioms actualTranslatedOrdinaryCovariantJet_cutoff_Bessel_L2_bound
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoordinateJets
end
