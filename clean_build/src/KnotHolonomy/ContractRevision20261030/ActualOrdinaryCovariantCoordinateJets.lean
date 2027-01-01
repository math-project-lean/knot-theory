import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevOperator

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

On one actual ordinary common chart, identify the finite cutoff
coordinate recursion with the SAME original native covariant jets.
Only the value cutoff is extended to a Schwartz function. The original
physical tensor is smooth on its original manifold; no compact support,
higher weak jet admission, or global integrability is assumed.

The fixed H^k coefficient witness is retained literally. The conclusion
is a restricted scalar L2 estimate, before the separate original metric
and measure comparison. This fixed-chart statement makes no uniform
outward-translation assertion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantCoordinateJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevOperator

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
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (q : ASDGeometry.Complement S.completion)
  (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (chi : ActualNormalCompactTest U)

def actualOrdinaryCovariantSchwartzStep (p : ℕ)
    (f : ActualOrdinaryCoordinateArray p (𝓢(Model 4,ℂ))) :
    ActualOrdinaryCoordinateArray (p+1) (𝓢(Model 4,ℂ)) := fun index out =>
  ∂_{EuclideanSpace.basisFun (Fin 4) ℝ (index 0)} (f (fun j => index j.succ) out) +
    (∑ input : Fin coefficientDimension, SchwartzMap.smulLeftCLM ℂ (fun z =>
      ((actualOrdinaryCovariantConnectionCutoff S q U hU hsub chi (index 0) out input).fn z : ℂ))
      (f (fun j => index j.succ) input)) -
    ∑ slot : Fin p, ∑ l : Fin 4, SchwartzMap.smulLeftCLM ℂ (fun z =>
      ((actualOrdinaryCovariantChristoffelCutoff S q U hU hsub chi l (index 0) (index slot.succ)).fn z : ℂ))
      (f (Function.update (fun j => index j.succ) slot l) out)

def actualOrdinaryCovariantSchwartzIter (p : ℕ) : (j : ℕ) →
    ActualOrdinaryCoordinateArray p (𝓢(Model 4,ℂ)) →
      ActualOrdinaryCoordinateArray (tensorRank p j) (𝓢(Model 4,ℂ))
  | 0, f => f
  | j+1, f => actualOrdinaryCovariantSchwartzStep S q U hU hsub chi
      (tensorRank p j) (actualOrdinaryCovariantSchwartzIter p j f)

private theorem actualOrdinaryCovariantCoordinateStep_schwartz (p : ℕ)
    (f : ActualOrdinaryCoordinateArray p (𝓢(Model 4,ℂ))) (index) (out) :
    actualOrdinaryCovariantCoordinateStep S q U hU hsub chi p
      (fun i o => (f i o : 𝓢'(Model 4,ℂ))) index out =
      (actualOrdinaryCovariantSchwartzStep S q U hU hsub chi p f index out : 𝓢'(Model 4,ℂ)) := by
  simp only [actualOrdinaryCovariantCoordinateStep,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,lineDerivOpCLM_apply]
  change (∂_{EuclideanSpace.basisFun (Fin 4) ℝ (index 0)}
    (f (fun j => index j.succ) out : 𝓢'(Model 4,ℂ))) +
    (∑ input : Fin coefficientDimension, smulLeftCLM ℂ (fun z =>
      ((actualOrdinaryCovariantConnectionCutoff S q U hU hsub chi (index 0) out input).fn z : ℂ))
      (f (fun j => index j.succ) input : 𝓢'(Model 4,ℂ))) -
    (∑ slot : Fin p, ∑ l : Fin 4, smulLeftCLM ℂ (fun z =>
      ((actualOrdinaryCovariantChristoffelCutoff S q U hU hsub chi l (index 0) (index slot.succ)).fn z : ℂ))
      (f (Function.update (fun j => index j.succ) slot l) out : 𝓢'(Model 4,ℂ))) =
    SchwartzMap.toTemperedDistributionCLM (Model 4) ℂ volume
      (actualOrdinaryCovariantSchwartzStep S q U hU hsub chi p f index out)
  simp only [actualOrdinaryCovariantSchwartzStep,map_sub,map_add,map_sum]
  rw [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro input _
    exact (schwartz_multiplier_distribution _
      (actualOrdinaryCovariantConnectionCutoff S q U hU hsub chi (index 0) out input).complex_temperate _).symm
  · apply Finset.sum_congr rfl
    intro slot _
    apply Finset.sum_congr rfl
    intro l _
    exact (schwartz_multiplier_distribution _
      (actualOrdinaryCovariantChristoffelCutoff S q U hU hsub chi l (index 0) (index slot.succ)).complex_temperate _).symm

theorem actualOrdinaryCovariantCoordinateIter_schwartz (p j : ℕ)
    (f : ActualOrdinaryCoordinateArray p (𝓢(Model 4,ℂ))) :
    actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j
      (fun i o => (f i o : 𝓢'(Model 4,ℂ))) =
      fun i o => (actualOrdinaryCovariantSchwartzIter S q U hU hsub chi p j f i o : 𝓢'(Model 4,ℂ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change actualOrdinaryCovariantCoordinateStep S q U hU hsub chi (tensorRank p j)
        (actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j _) = _
      rw [ih]
      funext index out
      exact actualOrdinaryCovariantCoordinateStep_schwartz S q U hU hsub chi _ _ index out

/-- On a genuine open subset where the coefficient cutoff is one, the
Schwartz recursion equals the literal original native smooth tensor jet.
The equality is differentiated only after it holds on a neighborhood. -/
theorem actualOrdinaryCovariantSchwartzIter_eq_jet
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1) (p j : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (a : ActualOrdinaryCoordinateArray p (𝓢(Model 4,ℂ)))
    (ha : ∀ index out z, z ∈ V → a index out z =
      (tensorCoefficient AdjointModel coefficientBasis T q index out z : ℂ)) :
    ∀ index out z, z ∈ V →
      actualOrdinaryCovariantSchwartzIter S q U hU hsub chi p j a index out z =
        (tensorCoefficient AdjointModel coefficientBasis
          (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
            S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val q index out z : ℂ) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
      intro index out z hz
      dsimp only [tensorRank] at index
      let Tj := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
        S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j
      let tail : Fin (tensorRank p j) → Fin 4 := fun l => index l.succ
      let g := tensorCoefficient AdjointModel coefficientBasis Tj.val q tail out
      have hgd : DifferentiableAt ℝ g z :=
        (((nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis
          Tj.val Tj.property q tail out).mono (hVU.trans hsub)).contDiffAt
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
      have hformula := nativeCovariantTensor_coefficient_formula AdjointModel coefficientBasis
        S.metricData.metric S.nativeAdjoint.val Tj.val Tj.property q z
        (hsub (hVU hz)) (index 0) tail out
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
      simpa only [nativeSmoothTensorJet_succ,Complex.ofReal_add,Complex.ofReal_sub,
        Complex.ofReal_sum,Complex.ofReal_mul,Tj,tail,g]
        using (congrArg Complex.ofReal hformula).symm

private def scalarCutoffSchwartz (p : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (psi : ActualNormalCompactTest U)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) : 𝓢(Model 4,ℂ) :=
  ((psi.compact.mul_right).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (nativeLocalCutoff_contDiff U hU _
        ((nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis
          T hT q index out).mono hsub) psi.fn psi.smooth psi.subset))

include hU hsub in
/-- The fixed patch/order constant precedes the SAME physical tensor,
its value cutoff, and the literal Bessel array. Neighborhood-one at
all E points preserves the original jets even at the boundary of E. -/
theorem actualOrdinaryCovariantJet_cutoff_Bessel_L2_bound
    (V : Set (Model 4)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hchi : ∀ z ∈ V, chi.fn z = 1) (E : Set (Model 4))
    (hE : MeasurableSet E) (hEV : E ⊆ V)
    (p k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (psi : ActualNormalCompactTest U),
        (∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1)) →
        ∀ b : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)),
        (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
          tensorCoefficient AdjointModel coefficientBasis T q index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution _ hLp) →
        ∀ index out,
          (∫⁻ z in E, ‖tensorCoefficient AdjointModel coefficientBasis
            (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
              S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val q index out z‖ₑ^(2 : ℕ)) ≤
                C*‖b‖ₑ^(2 : ℕ) := by
  obtain ⟨R,hR,hbound⟩ := exists_actualOrdinaryCovariantCoordinateL2Map S q U hU hsub chi p k j hj
  refine ⟨‖R‖ₑ^2,ENNReal.pow_lt_top (by simp),?_⟩
  intro T hT psi hpsi b hb index out
  let a := scalarCutoffSchwartz S q U hU hsub p T hT psi
  have hab (i o) : (b i o).toDistr = (a i o : 𝓢'(Model 4,ℂ)) := by
    obtain ⟨hLp,hbi⟩ := hb i o
    exact hbi.trans (realCutoff_schwartz_distribution _
      (nativeLocalCutoff_contDiff U hU _
        ((nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis
          T hT q i o).mono hsub) psi.fn psi.smooth psi.subset)
        psi.compact.mul_right hLp).symm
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
      ‖tensorCoefficient AdjointModel coefficientBasis
        (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val q index out z‖ₑ^2 = ‖g z‖ₑ^2 := by
    have hnear : {y | y ∈ V ∧ psi.fn y = 1} ∈ 𝓝 z :=
      Filter.Eventually.and
        (show ∀ᶠ y in 𝓝 z, y ∈ V from hV.mem_nhds (hEV hz)) (hpsi z hz)
    obtain ⟨W,hWsub,hW,hzW⟩ := mem_nhds_iff.mp hnear
    have hWV : W ⊆ V := fun _ hy => (hWsub hy).1
    have ha (i o y) (hy : y ∈ W) : a i o y =
        (tensorCoefficient AdjointModel coefficientBasis T q i o y : ℂ) := by
      change ((psi.fn y*tensorCoefficient AdjointModel coefficientBasis T q i o y : ℝ) : ℂ) = _
      rw [(hWsub hy).2,one_mul]
    dsimp only [g]
    rw [actualOrdinaryCovariantSchwartzIter_eq_jet S q U hU hsub chi W hW (hWV.trans hVU)
      (fun y hy => hchi y (hWV hy)) p j T hT a ha index out z hzW]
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

#print axioms actualOrdinaryCovariantCoordinateIter_schwartz
#print axioms actualOrdinaryCovariantSchwartzIter_eq_jet
#print axioms actualOrdinaryCovariantJet_cutoff_Bessel_L2_bound
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantCoordinateJets
end
