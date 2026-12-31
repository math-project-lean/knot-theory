import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombCoreChartAndOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDStabilizerActsOnTheSameCoulombChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
universe u

open private conjAdjointFiber conjAdjointFiber_toEnd conjAdjointTensor
  adjointSection_contMDiffAt_iff_endSection
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private original_fiber_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private originalEnd_sectionSmooth_of_itsActualRealHom originalSmoothEnd_product
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private smooth_smul_fun from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private originalTensorReadout_bijective pointTensorOfReadout pointTensor_readout
  from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration


private theorem globalize_section
    {M F : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
    {O : Set M} (hO : IsOpen O) (σ : ∀ x, V x)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace F V)) O)
    {q : M} (hq : q ∈ O) :
    ∃ τ : ∀ x, V x, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace F V)) ∧ (∀ᶠ x in 𝓝 q, τ x = σ x) := by
  obtain ⟨χ, -, hχO⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hO.mem_nhds hq)
  let τ : ∀ x, V x := fun x => χ x • σ x
  refine ⟨τ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section ((hσ x (hχO hx)).contMDiffAt (hO.mem_nhds (hχO hx)))
    · apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := F) (E := V) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hy' : χ y = 0 := by
        have : y ∉ support χ := fun h => hy (subset_closure h)
        simpa only [mem_support, not_not] using this
      simp [τ, hy', Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [τ, hx]

section SmoothCalculation

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

local notation "P" => ASDGeometry.Complement G
local notation "ad" => ASDAdjoint.AdjointModel
local notation "AdFiber" => ASDAdjoint.Fiber E
local notation "OS" => TotalSpace SU2Model E.Fiber

/-- Evaluate the smooth total gauge map on a finite local frame and recover the
endomorphism section from those columns. -/
private theorem smooth_end_of_smooth_action :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (L : ∀ q : P, E.Fiber q →L[ℂ] E.Fiber q),
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun z : OS => (⟨z.proj, L z.proj z.snd⟩ : OS)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞
        (fun q : P => (⟨q, (L q).restrictScalars ℝ⟩ :
          TotalSpace (SU2Model →L[ℝ] SU2Model) (fun p => E.Fiber p →L[ℝ] E.Fiber p))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := original_fiber_smooth E
  intro L hL q
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt SU2Model E.Fiber q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let U (p : P) : SU2Model →L[ℝ] SU2Model :=
    (e.continuousLinearMapAt ℝ p).comp (((L p).restrictScalars ℝ).comp (e.symmL ℝ p))
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ U q
  let d := Module.finrank ℝ SU2Model
  let b : SU2Model ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ (n := d)).symm
  let R := (b.arrowCongr (1 : SU2Model ≃L[ℝ] SU2Model)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have hR (i : Fin d) : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun p => R (U p) i) q := by
    let v := b.symm (Pi.single i 1)
    let v₀ : E.Fiber q := e.symmL ℝ q v
    let σ : ∀ p : P, E.Fiber p := FiberBundle.extend SU2Model v₀
    have hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : P => (⟨p, σ p⟩ : OS)) q :=
      FiberBundle.contMDiffAt_extend (𝓡 4) SU2Model v₀
    have hAct := hL.contMDiffAt.comp q hσ
    have hc := (e.contMDiffAt_section_iff hq).mp hAct
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
    have hv₀ : (e (⟨q, v₀⟩ : OS)).2 = v := by
      rw [show v₀ = e.symm q v from e.symmL_apply (R := ℝ) hq v]
      exact congrArg Prod.snd (e.apply_mk_symm hq v)
    have hσp : σ p = e.symmL ℝ p v := by
      change e.symm p (e (⟨q, v₀⟩ : OS)).2 = e.symmL ℝ p v
      rw [hv₀, e.symmL_apply (R := ℝ) hp]
    have hRv : R (U p) i = U p v := rfl
    rw [hRv]
    change U p v = (e (⟨p, L p (σ p)⟩ : OS)).2
    rw [hσp]
    exact e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp (L p (e.symmL ℝ p v))
  have hb := contMDiffAt_pi_space.mpr hR
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    R.symm.contDiff.contMDiff.contMDiffAt.comp q hb

private theorem smooth_conjugate_one_form
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (h : ASDConfiguration.SmoothGauge E) (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T →
      CovariantSobolev.SmoothTensor ad
        (conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E h) T) := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro E J H
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro h T hT
  let c := ASDWeightedGauge.ContinuousGauge.ofSmooth E h
  let U : ASDWeightedGauge.EndSection E := fun p => (h.map p).toContinuousLinearMap
  let W : ASDWeightedGauge.EndSection E := fun p => (h.map p).symm.toContinuousLinearMap
  have hU := originalEnd_sectionSmooth_of_itsActualRealHom S U
    (smooth_end_of_smooth_action E U h.smooth)
  have hW := originalEnd_sectionSmooth_of_itsActualRealHom S W
    (smooth_end_of_smooth_action E W h.inverse_smooth)
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro O hO Y hY q hq
  let σ : ASDAdjoint.Section E := fun p => T p (fun i => Y i p)
  let τ : ASDAdjoint.Section E := fun p => conjAdjointFiber E c p (σ p)
  have hσ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT O hO Y hY
  obtain ⟨σ', hσ', heq⟩ := globalize_section hO σ hσ hq
  let B : ASDWeightedGauge.EndSection E := fun p => (σ' p).val
  have hB := originalEnd_sectionSmooth_of_itsActualRealHom S B (J.inclusion_smooth.comp hσ')
  let Z : ASDWeightedGauge.EndSection E := fun p => (U p).comp ((B p).comp (W p))
  have hZ : ASDWeightedGauge.SmoothEndSection E H Z :=
    originalSmoothEnd_product S U (fun p => (B p).comp (W p)) hU
      (originalSmoothEnd_product S B W hB hW)
  apply ContMDiffAt.contMDiffWithinAt
  apply (adjointSection_contMDiffAt_iff_endSection E J H τ q).mpr
  apply hZ.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [heq] with p hp
  symm
  congr 1
  apply ContinuousLinearMap.ext
  intro t
  change h.map p (ASDAdjoint.AdjointFiber.toEnd _ (σ' p) ((h.map p).symm t)) =
    ASDAdjoint.AdjointFiber.toEnd _ (conjAdjointFiber E c p (σ p)) t
  rw [hp, conjAdjointFiber_toEnd]
  rfl

/-- On smooth sections the induced commutator derivative commutes with the
actual parallel bundle gauge. -/
private theorem derivative_conjugate_section :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (Ac : E.NativeConnection)
      (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
      A.val.val = Ac →
      ∀ (h : ASDConfiguration.SmoothGauge E), ASDConfiguration.Intertwines E h A A →
      ∀ (σ τ : ASDAdjoint.Section E),
        ASDAdjoint.SmoothSection E J σ → ASDAdjoint.SmoothSection E J τ →
        (∀ p, τ p = conjAdjointFiber E (ASDWeightedGauge.ContinuousGauge.ofSmooth E h) p (σ p)) →
        ∀ (q : P) (v : TangentSpace (𝓡 4) q),
          DA.val τ q v =
            conjAdjointFiber E (ASDWeightedGauge.ContinuousGauge.ofSmooth E h) q (DA.val σ q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := original_fiber_smooth E
  intro A Ac DA hAc h hPar σ τ hσ hτ hEq q v
  subst Ac
  let c := ASDWeightedGauge.ContinuousGauge.ofSmooth E h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨w, hw, hwq⟩ := smoothOriginalSection_surjective_at E q t
  let z : ASDAdjoint.OriginalSection E := fun p => (h.map p).symm (w p)
  have hz : ASDAdjoint.SmoothOriginalSection E z := h.inverse_smooth.comp hw
  let σz : ASDAdjoint.OriginalSection E := fun p => ASDAdjoint.AdjointFiber.toEnd _ (σ p) (z p)
  have hσz : ASDAdjoint.SmoothOriginalSection E σz :=
    (J.inclusion_smooth.comp hσ).clm_bundle_apply hz
  have hWin : (fun p => h.map p (z p)) = w :=
    funext fun p => (h.map p).apply_symm_apply (w p)
  have hTw : (fun p => ASDAdjoint.AdjointFiber.toEnd _ (τ p) (w p)) =
      fun p => h.map p (σz p) := by
    funext p
    rw [hEq, conjAdjointFiber_toEnd]
    rfl
  have hτder := DA.property.2 τ w hτ hw q v
  have hσder := DA.property.2 σ z hσ hz q v
  change ASDAdjoint.AdjointFiber.toEnd _ (DA.val τ q v) (w q) =
    A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (τ p) (w p)) q v -
      ASDAdjoint.AdjointFiber.toEnd _ (τ q) (A.val.val w q v) at hτder
  change ASDAdjoint.AdjointFiber.toEnd _ (DA.val σ q v) (z q) =
    A.val.val σz q v - ASDAdjoint.AdjointFiber.toEnd _ (σ q) (A.val.val z q v) at hσder
  rw [hTw, hPar σz hσz q v, hEq, conjAdjointFiber_toEnd] at hτder
  have hWder := hPar z hz q v
  rw [hWin] at hWder
  change ASDAdjoint.AdjointFiber.toEnd _ (DA.val τ q v) t =
    ASDAdjoint.AdjointFiber.toEnd _ (conjAdjointFiber E c q (DA.val σ q v)) t
  rw [← hwq, hτder, conjAdjointFiber_toEnd]
  change h.map q (A.val.val σz q v) -
    h.map q (ASDAdjoint.AdjointFiber.toEnd _ (σ q) ((h.map q).symm (A.val.val w q v))) =
    h.map q (ASDAdjoint.AdjointFiber.toEnd _ (DA.val σ q v) (z q))
  rw [hWder, ContinuousLinearEquiv.symm_apply_apply, hσder, map_sub]

private theorem extend_smooth_tangent :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) P)) ∧
        X q = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro q v
  let X := FiberBundle.extend (Model 4) v
  obtain ⟨O, hO, hX⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) (Model 4) (k := ∞) v
  obtain ⟨U, hUO, hU, hq⟩ := mem_nhds_iff.mp hO
  obtain ⟨Y, hY, hEq⟩ := globalize_section hU X (hX.mono hUO) hq
  exact ⟨Y, hY, hEq.self_of_nhds.trans (FiberBundle.extend_apply_self (Model 4) v)⟩

/-- The Levi-Civita correction acts only on tangent slots. The same
fiberwise conjugation therefore commutes with the original metric trace. -/
private theorem metric_trace_conjugate :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : ASDConfiguration.SmoothSU2Connection E)
      (Ac : E.NativeConnection) (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
      A.val.val = Ac →
      ∀ (h : ASDConfiguration.SmoothGauge E), ASDConfiguration.Intertwines E h A A →
      ∀ (T : ASDAdjoint.CovariantTensor E 1) (hT : CovariantSobolev.SmoothTensor ad T),
        let c := ASDWeightedGauge.ContinuousGauge.ofSmooth E h
        let U := conjAdjointTensor E c T
        ∀ hU : CovariantSobolev.SmoothTensor ad U,
          ∀ q : P,
            originalScalarMetricTrace E g (fun p => AdjointFirstCovariantTensor.firstTensor E J g DA.val U hU p) q 0 =
              conjAdjointFiber E c q
                (originalScalarMetricTrace E g (fun p => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT p) q 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A Ac DA hAc h hPar T hT c U hU q
  have hFirst (w : Fin 2 → TangentSpace (𝓡 4) q) :
      AdjointFirstCovariantTensor.firstTensor E J g DA.val U hU q w =
        conjAdjointFiber E c q (AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q w) := by
    have ex (i : Fin 2) := extend_smooth_tangent (G := G) q (w i)
    choose X hX hw using ex
    have hXd (i : Fin 2) := (hX i q).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hVal : (fun i => X i q) = w := funext hw
    have hTstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g DA.val T hT q X hXd
    have hUstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g DA.val U hU q X hXd
    rw [hVal] at hTstep hUstep
    rw [← hTstep, ← hUstep, AdjointFirstCovariantTensor.covariantStep_eq_firstStep,
      AdjointFirstCovariantTensor.covariantStep_eq_firstStep]
    let Y : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := P) := fun i => X i.succ
    let σ : ASDAdjoint.Section E := fun x => T x (fun i => Y i x)
    let τ : ASDAdjoint.Section E := fun x => U x (fun i => Y i x)
    have hσ : ASDAdjoint.SmoothSection E J σ := contMDiffOn_univ.mp
      (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT univ isOpen_univ Y
        (fun i => (hX i.succ).contMDiffOn))
    have hτ : ASDAdjoint.SmoothSection E J τ := contMDiffOn_univ.mp
      (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J U hU univ isOpen_univ Y
        (fun i => (hX i.succ).contMDiffOn))
    have hD := derivative_conjugate_section E J A Ac DA hAc h hPar σ τ hσ hτ
      (fun _ => rfl) q (X 0 q)
    let C := (conjAdjointFiber E c q).toLinearEquiv
    let corr (i : Fin 1) := fun k => (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X 0))) k q
    change DA.val τ q (X 0 q) - ∑ i : Fin 1, C (T q (corr i)) =
      C (DA.val σ q (X 0 q) - ∑ i : Fin 1, T q (corr i))
    rw [hD, map_sub, map_sum]
    rfl
  let C := (conjAdjointFiber E c q).toLinearEquiv
  let W (i : Fin 4) := ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q i]
  change (-∑ i : Fin 4, AdjointFirstCovariantTensor.firstTensor E J g DA.val U hU q (W i)) =
    C (-∑ i : Fin 4, AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q (W i))
  rw [map_neg, map_sum]
  simp only [hFirst, C, LinearIsometryEquiv.coe_toLinearEquiv]


/-- The native zeroth-jet coefficient is the CFC readout in the same metric
and the same adjoint basis. -/
private theorem coefficient_readout :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (q : P),
      CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1) T q =
        CFCMetricReadout.originalTensorReadout (V := AdFiber) (p := p) ad g q ASDDomains.coefficientBasis (T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g p T q
  have h := congrFun
    (CFCMetricReadout.originalTensorReadout_full_value
      (V := AdFiber) (p := p) ad g q ASDDomains.coefficientBasis) (T q)
  simpa only [CovariantWeakSobolev.weightedTensor, one_mul] using h.symm

private theorem zero_jet_is_coefficient :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (g : ASDGeometry.Metric G) (D : CovariantDerivative (𝓡 4) ad AdFiber)
      {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (q : P),
      CovariantSobolev.weightedJet ad g D ASDDomains.coefficientBasis (fun _ => 1) T 0 q =
        CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1) T q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro g D p T q
  apply PiLp.ext
  intro i
  simp only [CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor, one_mul]
  change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 j)) q)) i.2 =
    CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
      (T q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
  simp only [FiberBundle.extend_apply_self]


/-- Equality on the actual one-form slots determines the whole fiber tensor. -/
private theorem one_form_slot_conjugation :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (h : ASDWeightedGauge.ContinuousGauge E) (T U : ASDAdjoint.CovariantTensor E 1)
      (q : P),
      (∀ (v : TangentSpace (𝓡 4) q) (t : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (U q ![v]) t =
          h.map q (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) ((h.map q).symm t))) →
      U q = conjAdjointTensor E h T q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro h T U q hSlot
  apply ContinuousMultilinearMap.ext
  intro w
  have hw : ![w 0] = w := by
    funext i
    fin_cases i
    rfl
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro t
  have hc := hSlot (w 0) t
  rw [hw] at hc
  change ASDAdjoint.AdjointFiber.toEnd _ (U q w) t =
    ASDAdjoint.AdjointFiber.toEnd _ (conjAdjointFiber E h q (T q w)) t
  exact hc.trans (conjAdjointFiber_toEnd E h q (T q w) t).symm


end SmoothCalculation


private theorem pointwise_linear_relation_survives_Lp_limits
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure P} {f g : ℕ → Lp V 2 μ} {a b : Lp V 2 μ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (L : P → V →L[ℝ] V) (h : ∀ n, ∀ᵐ q ∂μ, g n q = L q (f n q)) :
    ∀ᵐ q ∂μ, b q = L q (a q) := by
  obtain ⟨i, hi, hfi⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hgi : Tendsto (g ∘ i) atTop (𝓝 b) := hg.comp hi.tendsto_atTop
  obtain ⟨j, hj, hgj⟩ := (tendstoInMeasure_of_tendsto_Lp hgi).exists_seq_tendsto_ae
  filter_upwards [hfi, hgj, ae_all_iff.mpr h] with q hfa hgb hq
  have hLa := (L q).continuous.continuousAt.tendsto.comp (hfa.comp hj.tendsto_atTop)
  exact tendsto_nhds_unique hgb (hLa.congr (fun n => (hq (i (j n))).symm))


private theorem dense_range_of_subtype_image
    {C A : Type*} [TopologicalSpace A] {Y : Set A}
    (f : C → A) (g : C → Y) (hg : ∀ c, (g c).val = f c)
    (hY : Y = closure (Set.range f)) : DenseRange g := by
  intro y
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have himage : Subtype.val '' Set.range g = Set.range f := by
    ext z
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, (hg c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨g c, ⟨c, rfl⟩, hg c⟩
  rw [himage]
  change y.val ∈ closure (Set.range f)
  rw [← hY]
  exact y.property

private def transport_linear
    {C V : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : C ≃ₗ[ℝ] V) (U : V ≃ₗᵢ[ℝ] V) : C →L[ℝ] C := by
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_surjective f.toLinearMap f.surjective
  exact (f.symm.toLinearMap.toContinuousLinearMap).comp
    (U.toContinuousLinearEquiv.toContinuousLinearMap.comp f.toLinearMap.toContinuousLinearMap)

private theorem transport_linear_eval
    {C V : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : C ≃ₗ[ℝ] V) (U : V ≃ₗᵢ[ℝ] V) (z : C) :
    f (transport_linear f U z) = U (f z) := by
  change f (f.symm (U (f z))) = U (f z)
  exact f.apply_symm_apply _



private theorem extend_pointwise_relation_from_core
    {P V X Y C : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace X] [TopologicalSpace Y]
    {μ : Measure P} {core : C → X} (hd : DenseRange core)
    {out : Y → Lp V 2 μ} (hout : Continuous out)
    {F : X → Y} (hF : Continuous F) {α : X → X} (hα : Continuous α)
    (L : P → V →L[ℝ] V)
    (h : ∀ c, ∀ᵐ q ∂μ, out (F (α (core c))) q = L q (out (F (core c)) q))
    (x : X) : ∀ᵐ q ∂μ, out (F (α x)) q = L q (out (F x) q) := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp (hd x)
  have hu' (n : ℕ) : ∃ c, core c = u n := hu n
  choose c hc using hu'
  have hcx : Tendsto (core ∘ c) atTop (𝓝 x) := hux.congr (fun n => (hc n).symm)
  have hf := ((hout.comp hF).tendsto x).comp hcx
  have hg := ((hout.comp (hF.comp hα)).tendsto x).comp hcx
  exact pointwise_linear_relation_survives_Lp_limits hf hg L (fun n => h (c n))

private theorem kernel_iff_of_pointwise_linear_relation
    {P V Y : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Zero Y] {μ : Measure P} {out : Y → Lp V 2 μ}
    (hout : Function.Injective out) (hzero : out 0 = 0)
    (L : P → V →L[ℝ] V) (hL : ∀ q, Function.Injective (L q)) {x y : Y}
    (h : ∀ᵐ q ∂μ, out y q = L q (out x q)) : y = 0 ↔ x = 0 := by
  have hz := Lp.coeFn_zero (E := V) (p := (2 : ℝ≥0∞)) (μ := μ)
  constructor
  · intro hy
    apply hout
    rw [hzero]
    apply Lp.ext
    filter_upwards [h, hz] with q hq h0
    change (0 : Lp V 2 μ) q = 0 at h0
    rw [hy, hzero, h0] at hq
    rw [h0]
    apply hL q
    rw [map_zero, ← hq]
  · intro hx
    apply hout
    rw [hzero]
    apply Lp.ext
    filter_upwards [h, hz] with q hq h0
    change (0 : Lp V 2 μ) q = 0 at h0
    rw [hq, hx, hzero, h0, map_zero]


private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  (let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    let EM := ASDWeightedGauge.EndModel;
    let EF := ASDWeightedGauge.EndFiber E;
    ∀ a : P,
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EF a).symmL ℝ q)) ∧
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EF a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EF q).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    ∀ ζ : Tensor 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : Tan q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ (region false) then Real.smoothTransition (readTime false q-2) else 0;
      let cR : Tensor 0 := fun q => χ q • ζ q;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
        (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
        let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
          ⟨x.val,by
            change x.val ∈ Native p k
            rw [← hX p k]
            exact x.property⟩;
        let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Sob := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
        let Ah := X 1 s;
        let Xh := WithLp 2 (X 0 (s+1) × ℝ);
        ∀ (q₀ : P) (A : S.Solution) (aRef : Tensor 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
            (fun _ => 1) A.val aRef →
          CovariantSobolev.SmoothTensor ad aRef →
          ∀ A_smooth : ASDConfiguration.SmoothSU2Connection E,
            A_smooth.val.val = ASDAdjoint.addToConnection E Aref aRef →
          let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g μ Aref S.nativeEnd s;
          let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ s
            J S.reference Dref S.nativeEnd (fun _ => 1);
          let Stab := {u : S.Gauge // inter u A.val A.val};
          let origPhys := fun (v : S.Configuration) (T : Tensor 1) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1) v T;
          let SameChart := fun (e : Ah → Sob 1 s) (read : Ah → Tensor 1) (incl : Ah → S.Configuration) =>
            (∀ x, (e x).val = x.val) ∧
            (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s
              S.weight (e x) (read x)) ∧
            (∀ x, origPhys (incl x) (aRef + read x));
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
          let Ac := ASDAdjoint.addToConnection E Aref aRef;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J Ac,
            let Yh := X 0 (s-1);
            let dStarCore := fun (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T) =>
              originalScalarMetricTrace E g
                (fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q);
            let eval := fun (T : Tensor 0) =>
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
                (fun _ => 1) (fun q : P => (S.weight q)⁻¹ • T q) 0;
            ∃ tab : Stab → (Ah ≃L[ℝ] Ah),
              ∀ (e : Ah → Sob 1 s) (read : Ah → Tensor 1) (incl : Ah → S.Configuration),
                SameChart e read incl →
                (∀ (h : Stab) (x : Ah), inter h.val (incl x) (incl (tab h x))) ∧
                ∀ (gauge : Ah →L[ℝ] Yh),
                  (∀ (x : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
                    Phys 1 s x T →
                    (fun q : P => (gauge x).val.ofLp 0 q) =ᵐ[μ] eval (dStarCore T hT)) →
                  (∀ (h : Stab) (x : Ah) (T U : Tensor 0),
                    Phys 0 (s-1) (gauge x) T →
                    Phys 0 (s-1) (gauge (tab h x)) U →
                    ∀ᵐ q ∂μ, ∀ v : E.Fiber q,
                      ASDAdjoint.AdjointFiber.toEnd _ (U q 0) v =
                        (gm h.val).map q
                          (ASDAdjoint.AdjointFiber.toEnd _ (T q 0) (((gm h.val).map q).symm v))) ∧
                  (∀ (h : Stab) (x : Ah), gauge (tab h x) = 0 ↔ gauge x = 0)

theorem the_same_original_high_coulomb_kernel_is_preserved_by_its_actual_stabilizer : expectedType.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off
    hGeom hReg hPos hTan hAdj hEnd region readTime hOpen hDis hRegion hTime Tensor ζ hζ hζPar χ cR
    Jet Native Core coreJet X hX enc Phys s Sob Ah Xh q₀ A aRef hRef hRefSmooth A_smooth hAsmooth
    gm inter Stab origPhys SameChart hWeight Ac DA Yh dStarCore eval
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  have hSmoothStab :=
    (OriginalASDWeakStabilizerRecoversItsSmoothParallelLine.the_original_weak_stabilizer_is_the_same_smooth_parallel_gauge_and_line
      S hGeom hTan (fun a => (hEnd a).1) A_smooth A.val aRef ⟨hRef,hRefSmooth⟩ hAsmooth).1
  have h95 :=
    OriginalASDStabilizerActsOnTheSameCoulombChart.the_original_stabilizer_group_acts_on_the_same_actual_coulomb_chart
      S hGeom hReg hPos hTan hAdj hEnd region readTime hOpen hDis hRegion hTime
      ζ hζ hζPar X hX q₀ A aRef hRef hRefSmooth A_smooth hAsmooth
  obtain ⟨one, inverseExists⟩ := h95
  obtain ⟨inv, multiplicationExists⟩ := inverseExists
  obtain ⟨mul, actionExists⟩ := multiplicationExists
  obtain ⟨tab, h95_props⟩ := actionExists
  refine ⟨tab, ?_⟩
  intro e read incl hChart
  have hChartAct := h95_props.2.2.2.2.2.2.2.2.2 e read incl hChart
  clear h95_props one inv mul
  refine ⟨hChartAct.2.2, ?_⟩
  intro gauge hGauge

  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  let b := ASDDomains.coefficientBasis
  let V := ASDAdjoint.Fiber E
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q b
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    coefficient_readout E J g T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = coeff T q :=
    zero_jet_is_coefficient E J g Dref.val T q
  have phys (p k : ℕ) (x : X p k) (T : Tensor p) :
      Phys p k x T ↔ coeff T =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) := Iff.rfl
  have chartPhys (x : Ah) : Phys 1 s x (read x) := by
    have he : e x = enc 1 s x := Subtype.ext (hChart.1 x)
    simpa only [he] using hChart.2.1 x
  have samePhys {p k : ℕ} {x : X p k} {T U : Tensor p}
      (hT : Phys p k x T) (hU : Phys p k x U) : ∀ᵐ q ∂μ, T q = U q := by
    have ht := (phys p k x T).mp hT
    have hu := (phys p k x U).mp hU
    filter_upwards [ht.trans hu.symm] with q hq
    exact (originalTensorReadout_bijective E J g q p).1
      ((coeff_eq T q).symm.trans (hq.trans (coeff_eq U q)))

  have nativeClosure : (X 1 s : Set (Jet 1 s)) = closure (Set.range (coreJet 1 s)) :=
    hX 1 s
  let core (a : Core 1 s) : Ah := ⟨coreJet 1 s a, by
    change coreJet 1 s a ∈ (X 1 s : Set (Jet 1 s))
    rw [nativeClosure]
    exact subset_closure (mem_range_self a)⟩
  have dense : DenseRange core :=
    dense_range_of_subtype_image (coreJet 1 s) core (fun _ => rfl) nativeClosure
  let physicalCore (a : Core 1 s) : Tensor 1 := fun q => S.weight q • a.val.val q
  have physicalCore_realizes (a : Core 1 s) : Phys 1 s (core a) (physicalCore a) := by
    apply (phys 1 s _ _).mpr
    have hread : (fun q => (coreJet 1 s a).ofLp 0 q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 :=
      (a.val.property.2 0).coeFn_toLp
    filter_upwards [hread] with q hq
    have hr := hq.trans ((jet_zero a.val.val q).trans (coeff_eq a.val.val q))
    calc
      coeff (physicalCore a) q = readLin 1 q (S.weight q • a.val.val q) :=
        coeff_eq (physicalCore a) q
      _ = S.weight q • readLin 1 q (a.val.val q) := map_smul (readLin 1 q) _ _
      _ = S.weight q • (coreJet 1 s a).ofLp 0 q :=
        congrArg (fun v : Val 1 => S.weight q • v) hr.symm
  have physicalCore_smooth (a : Core 1 s) : CovariantSobolev.SmoothTensor ad (physicalCore a) :=
    smooth_smul_fun E J S.weight hWeight a.val.val a.val.property.1

  let fiber (h : Stab) (q : P) := conjAdjointFiber E (gm h.val) q
  have core_transport (h : Stab) (a : Core 1 s) :
      Phys 1 s (tab h (core a)) (conjAdjointTensor E (gm h.val) (physicalCore a)) := by
    let T := physicalCore a
    let U := conjAdjointTensor E (gm h.val) T
    have hSame := samePhys (chartPhys (core a)) (physicalCore_realizes a)
    have heq : ∀ᵐ q ∂μ, read (tab h (core a)) q = U q := by
      filter_upwards [hSame, hChartAct.2.1 h (core a)] with q hq hAct
      apply one_form_slot_conjugation E (gm h.val) T (read (tab h (core a))) q
      intro v t
      have hSlot := hAct v t
      rw [hq] at hSlot
      exact hSlot
    apply (phys 1 s _ _).mpr
    filter_upwards [heq, (phys 1 s _ _).mp (chartPhys (tab h (core a)))] with q hq hr
    exact (coeff_eq U q).trans
      ((congrArg (readLin 1 q) hq.symm).trans ((coeff_eq (read (tab h (core a))) q).symm.trans hr))


  let decode (q : P) : Val 0 ≃ₗ[ℝ] V q :=
    (pointTensorOfReadout E J g q 0).trans (continuousMultilinearCurryFin0 ℝ (Model 4) (V q)).toLinearEquiv
  have decode_read (q : P) (T : Tensor 0) : decode q (coeff T q) = T q 0 := by
    calc
      decode q (coeff T q) = decode q (readLin 0 q (T q)) := congrArg (decode q) (coeff_eq T q)
      _ = T q 0 := by
        change (pointTensorOfReadout E J g q 0 (readLin 0 q (T q))) 0 = T q 0
        exact congrArg
          (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q) (V q) => f 0)
          (pointTensor_readout E J g q 0 (T q))
  let out (y : Yh) : Lp (Val 0) 2 μ := y.val.ofLp 0
  let op (h : Stab) (q : P) : Val 0 →L[ℝ] Val 0 := transport_linear (decode q) (fiber h q)
  have op_eval (h : Stab) (q : P) (v : Val 0) :
      decode q (op h q v) = fiber h q (decode q v) :=
    transport_linear_eval (decode q) (fiber h q) v
  have op_injective (h : Stab) (q : P) : Function.Injective (op h q) := by
    intro v w hw
    apply (decode q).injective
    apply (fiber h q).injective
    simpa only [op_eval] using congrArg (decode q) hw

  have out_eval (x : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (hTx : Phys 1 s x T) :
      ∀ᵐ q ∂μ, decode q (out (gauge x) q) = (S.weight q)⁻¹ • dStarCore T hT q 0 := by
    filter_upwards [hGauge x T hT hTx] with q hq
    change out (gauge x) q = CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1)
      (fun p => (S.weight p)⁻¹ • dStarCore T hT p) 0 q at hq
    let scaled : Tensor 0 := fun p => (S.weight p)⁻¹ • dStarCore T hT p
    have hr : out (gauge x) q = coeff scaled q := hq.trans (jet_zero scaled q)
    exact (congrArg (decode q) hr).trans (decode_read q scaled)
  have onCore (h : Stab) (a : Core 1 s) :
      ∀ᵐ q ∂μ, out (gauge (tab h (core a))) q = op h q (out (gauge (core a)) q) := by
    obtain ⟨hS, hSame, hPar⟩ := hSmoothStab h.val h.property
    have hSame' : ASDWeightedGauge.ContinuousGauge.ofSmooth E hS = gm h.val := hSame
    let T := physicalCore a
    let U := conjAdjointTensor E (gm h.val) T
    have hT : CovariantSobolev.SmoothTensor ad T := physicalCore_smooth a
    have hU : CovariantSobolev.SmoothTensor ad U := by
      have hs := smooth_conjugate_one_form S hS T hT
      rwa [hSame'] at hs
    have trace_for (c : ASDWeightedGauge.ContinuousGauge E)
        (hc : c = ASDWeightedGauge.ContinuousGauge.ofSmooth E hS)
        (hcT : CovariantSobolev.SmoothTensor ad (conjAdjointTensor E c T)) (q : P) :
        dStarCore (conjAdjointTensor E c T) hcT q 0 =
          conjAdjointFiber E c q (dStarCore T hT q 0) := by
      subst c
      exact metric_trace_conjugate E J g A_smooth Ac DA hAsmooth hS hPar T hT hcT q
    have hTrace (q : P) : dStarCore U hU q 0 = fiber h q (dStarCore T hT q 0) :=
      trace_for _ hSame'.symm hU q
    filter_upwards [out_eval (core a) T hT (physicalCore_realizes a),
      out_eval (tab h (core a)) U hU (core_transport h a)] with q ht hu
    apply (decode q).injective
    calc
      decode q (out (gauge (tab h (core a))) q) =
          (S.weight q)⁻¹ • dStarCore U hU q 0 := hu
      _ = (S.weight q)⁻¹ • fiber h q (dStarCore T hT q 0) :=
        congrArg (fun v : V q => (S.weight q)⁻¹ • v) (hTrace q)
      _ = fiber h q ((S.weight q)⁻¹ • dStarCore T hT q 0) := (map_smul (fiber h q) _ _).symm
      _ = fiber h q (decode q (out (gauge (core a)) q)) := congrArg (fiber h q) ht.symm
      _ = decode q (op h q (out (gauge (core a)) q)) := (op_eval h q _).symm

  have out_cont : Continuous out :=
    ((PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (s - 1 + 1))).comp Yh.subtypeL).continuous
  have whole (h : Stab) (x : Ah) :
      ∀ᵐ q ∂μ, out (gauge (tab h x)) q = op h q (out (gauge x) q) := by
    exact extend_pointwise_relation_from_core dense out_cont gauge.continuous
      (tab h).continuous (op h) (onCore h) x

  refine ⟨?_, ?_⟩
  · intro h x T U hT hU
    filter_upwards [whole h x, (phys 0 (s-1) _ _).mp hT, (phys 0 (s-1) _ _).mp hU] with q hq ht hu
    have ht' : T q 0 = S.weight q • decode q (out (gauge x) q) :=
      (decode_read q T).symm.trans
        ((congrArg (decode q) ht).trans (map_smul (decode q) _ _))
    have hu' : U q 0 = S.weight q • decode q (out (gauge (tab h x)) q) :=
      (decode_read q U).symm.trans
        ((congrArg (decode q) hu).trans (map_smul (decode q) _ _))
    have hc : decode q (out (gauge (tab h x)) q) = fiber h q (decode q (out (gauge x) q)) :=
      (congrArg (decode q) hq).trans (op_eval h q _)
    have hv : U q 0 = fiber h q (T q 0) := by
      calc
        U q 0 = S.weight q • decode q (out (gauge (tab h x)) q) := hu'
        _ = S.weight q • fiber h q (decode q (out (gauge x) q)) :=
          congrArg (fun v : V q => S.weight q • v) hc
        _ = fiber h q (S.weight q • decode q (out (gauge x) q)) :=
          (map_smul (fiber h q) _ _).symm
        _ = fiber h q (T q 0) := congrArg (fiber h q) ht'.symm
    intro t
    exact (congrArg (fun v : V q => ASDAdjoint.AdjointFiber.toEnd _ v t) hv).trans
      (conjAdjointFiber_toEnd E (gm h.val) q (T q 0) t)
  · intro h x
    have inj : Function.Injective out := by
      intro y z hyz
      have he : enc 0 (s-1) y = enc 0 (s-1) z :=
        AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 0 (s-1)
          hGeom.volume hyz
      apply Subtype.ext
      exact congrArg (fun a : Sob 0 (s - 1) => a.val) he
    have oz : out 0 = 0 := rfl
    exact kernel_iff_of_pointwise_linear_relation inj oz (op h) (op_injective h) (whole h x)

end KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
