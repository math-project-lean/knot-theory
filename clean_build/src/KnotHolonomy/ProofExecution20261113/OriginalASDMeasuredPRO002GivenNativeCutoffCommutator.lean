import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreCommutatorFactorization

noncomputable section
open Set Function Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped Topology Manifold ContDiff BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNativeCutoffCommutator
universe u v

/-- The published native cutoff theorem accepts the supplied MX and MY.
Transport its one actual compact sharp read through the supplied sourceIndex
and IX. Its same commutator factors through that physical read into the same
IY target. The resulting single D is suitable for both local gluing rows. -/
theorem same_given_native_cutoff_has_one_sharp_physical_commutator
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let D := S.nativeAdjoint
    let phi := S.weight
    let F := EuclideanSpace ℝ (Fin 12)
    let H := Lp F 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore E J S.atlas g mu S.reference D 1
    let jet := ASDDomains.jetMap E J S.atlas g mu S.reference.val.val D 1 1
    let CG := ASDLinearization.CoreGraph E J S.atlas g mu S.reference D 1 phi
    let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) p 0
    let NV := WithLp 2 (Z 0 × Z 2)
    0 < nu → S.GeometryConditions →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi → (∀ q, 0 < phi q) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
      (value : X →L[ℝ] H)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → F →ₗᵢ[ℝ] NV),
      (SX : Set XT) = ASDLinearization.SourceSet E J S.atlas g mu S.reference D 1 →
      (∀ x : X, (fun q => value x q) =ᵐ[mu] fun q =>
        (WithLp.toLp 2 (fun i : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm i)) : F)) →
      (∀ f : H, (fun q => (WithLp.toLp 2
        ((IY f : YT).ofLp.1.ofLp (0 : Fin 1) q,
          (IY f : YT).ofLp.2.ofLp (0 : Fin 1) q) : NV))
          =ᵐ[mu] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor E 1) (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes E J S.atlas g mu S.reference D 1 phi a SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
      (∀ b : Core, ∃ y : YT, (jet b,y) ∈ CG a) →
    ∀ (Kc : Set (Completion.Ambient disk)), IsCompact Kc →
      let B : Set P := (fun q : P => q.val) ⁻¹' Kc
      MeasurableSet B →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
      (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) →
      let dchi : (q : P) → TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
        fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) chi q
      (∀ q ∉ B, dchi q = 0) →
    ∀ bound : ℝ, 0 ≤ bound →
      (∀ q (i : Fin 4), ‖dchi q ((CFCMetricReadout.originalMetricONB g q i).val)‖ ≤ bound) →
    ∀ (MX : X →L[ℝ] X) (MY : H →L[ℝ] H),
      (∀ (b : Core) (x : X), (IX x : XT) = jet b →
        ∃ bchi : Core, bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (MX x) : XT) = jet bchi) →
      (∀ y : H, (fun q => MY y q) =ᵐ[mu] fun q => chi q • y q) →
      ∃ (Jsharp : X →L[ℝ] H) (Dcut : H →L[ℝ] H),
        IsCompactOperator Jsharp ∧
        (∀ x : X, (fun q => Jsharp x q) =ᵐ[mu] B.indicator (fun q => value x q)) ∧
        Pref.comp MX = MY.comp Pref + Dcut.comp Jsharp ∧
        IsCompactOperator (Pref.comp MX - MY.comp Pref) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu E J g D phi F H XT YT Core jet CG Z NV hnu hGeom hphi hpos
    X _ _ SX TY IX IY value sourceIndex targetFrame hSX hValue hIY
    a Pref hPref hCore Kc hKc B hB chi hchi hRange dchi hSupport bound hbound hDerivative
    MX MY hMX hMY
  let PN : SX →L[ℝ] TY :=
    IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)
  let MXN : SX →L[ℝ] SX :=
    IX.toContinuousLinearMap.comp (MX.comp IX.symm.toContinuousLinearMap)
  let MYN : TY →L[ℝ] TY :=
    IY.toContinuousLinearMap.comp (MY.comp IY.symm.toContinuousLinearMap)
  let nativeRead (y : TY) (q : P) : NV := WithLp.toLp 2
    (y.val.ofLp.1.ofLp (0 : Fin 1) q,y.val.ofLp.2.ofLp (0 : Fin 1) q)
  have hMXN (b : Core) (x : SX) (hx : x.val = jet b) :
      ∃ bchi : Core, bchi.val.val = (fun q => chi q • b.val.val q) ∧
        (MXN x).val = jet bchi := by
    obtain ⟨bchi,hbchi,hm⟩ := hMX b (IX.symm x) (by simpa only [IX.apply_symm_apply] using hx)
    exact ⟨bchi,hbchi,hm⟩
  have hMYN (y : TY) : nativeRead (MYN y) =ᵐ[mu]
      fun q => chi q • nativeRead y q := by
    filter_upwards [hIY (MY (IY.symm y)),hMY (IY.symm y),hIY (IY.symm y)]
      with q h1 h2 h3
    change nativeRead (IY (MY (IY.symm y))) q = chi q • nativeRead y q
    change nativeRead (IY (MY (IY.symm y))) q = targetFrame q (MY (IY.symm y) q) at h1
    change nativeRead (IY (IY.symm y)) q = targetFrame q (IY.symm y q) at h3
    rw [IY.apply_symm_apply] at h3
    rw [h1,h2,map_smul,← h3]
  obtain ⟨coeff,JK,Kmap,liftY,DN,_hCoeff,_hMeas,_hOff,_hCoeffBound,
      hCompactJK,hJK,_hKmap,hLift,_hLiftRead,hDN,hFactor,_hCompactDN,_hDNRead⟩ :=
    OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows.the_same_original_frozen_graph_cutoff_has_the_actual_compact_commutator
      S hFrame hnu hGeom hphi hpos a SX TY PN hSX hPref hCore Kc hKc hB
        chi hchi hRange hSupport bound hbound hDerivative MXN MYN hMXN hMYN
  let e : Z 1 ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
  let readIndex : Z 1 →L[ℝ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  let Jsharp : X →L[ℝ] H :=
    (readIndex.compLpL 2 mu).comp (JK.comp IX.toContinuousLinearMap)
  have hCompact : IsCompactOperator Jsharp :=
    (hCompactJK.comp_clm IX.toContinuousLinearMap).clm_comp (readIndex.compLpL 2 mu)
  have hSharp (x : X) : (fun q => Jsharp x q) =ᵐ[mu]
      B.indicator (fun q => value x q) := by
    filter_upwards [readIndex.coeFn_compLpL (p := 2) (μ := mu) (JK (IX x)),
      hJK (IX x),hValue x] with q h1 h2 h3
    change (readIndex.compLpL 2 mu (JK (IX x))) q = _
    rw [h1,h2]
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq,Set.indicator_of_mem hq,h3]
      rfl
    · rw [Set.indicator_of_notMem hq,Set.indicator_of_notMem hq,map_zero]
  let C : X →L[ℝ] H := Pref.comp MX - MY.comp Pref
  have hNativeC (x : X) : DN (IX x) = IY (C x) := by
    rw [hDN]
    change IY (Pref (IX.symm (IX (MX (IX.symm (IX x)))))) -
      IY (MY (IY.symm (IY (Pref (IX.symm (IX x)))))) = IY (C x)
    simp only [IX.symm_apply_apply,IY.symm_apply_apply]
    exact (map_sub IY (Pref (MX x)) (MY (Pref x))).symm
  have hJKBound (x : X) : ‖JK (IX x)‖ ≤ ‖Jsharp x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [readIndex.coeFn_compLpL (p := 2) (μ := mu) (JK (IX x))] with q hq
    change ‖JK (IX x) q‖ ≤ ‖readIndex.compLpL 2 mu (JK (IX x)) q‖
    rw [hq]
    exact le_of_eq (e.norm_map (JK (IX x) q)).symm
  have hDNnorm (x : X) : ‖DN (IX x)‖ = ‖Kmap (JK (IX x))‖ := by
    have hf := DFunLike.congr_fun hFactor (IX x)
    change liftY (DN (IX x)) = Kmap (JK (IX x)) at hf
    have hLiftZero : liftY (0 : TY) = 0 := map_zero liftY
    have hNorm : ∀ y : TY, ‖liftY y‖ = ‖y‖ := hLift.norm_map_of_map_zero hLiftZero
    exact (hNorm (DN (IX x))).symm.trans (congrArg norm hf)
  let b := ‖IY.symm.toContinuousLinearMap‖ * ‖Kmap‖
  have hIYNonneg : (0 : ℝ) ≤ ‖IY.symm.toContinuousLinearMap‖ :=
    norm_nonneg IY.symm.toContinuousLinearMap
  have hKNonneg : (0 : ℝ) ≤ ‖Kmap‖ := norm_nonneg Kmap
  have hb : 0 ≤ b := mul_nonneg hIYNonneg hKNonneg
  have hBound (x : X) : ‖C x‖ ≤ b * ‖Jsharp x‖ := by
    calc
      ‖C x‖ = ‖IY.symm (DN (IX x))‖ := by rw [hNativeC,IY.symm_apply_apply]
      _ ≤ ‖IY.symm.toContinuousLinearMap‖ * ‖DN (IX x)‖ :=
        IY.symm.toContinuousLinearMap.le_opNorm _
      _ = ‖IY.symm.toContinuousLinearMap‖ * ‖Kmap (JK (IX x))‖ := by rw [hDNnorm]
      _ ≤ ‖IY.symm.toContinuousLinearMap‖ * (‖Kmap‖ * ‖JK (IX x)‖) :=
        mul_le_mul_of_nonneg_left (Kmap.le_opNorm _) hIYNonneg
      _ ≤ ‖IY.symm.toContinuousLinearMap‖ * (‖Kmap‖ * ‖Jsharp x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hJKBound x) hKNonneg) hIYNonneg
      _ = b * ‖Jsharp x‖ := (mul_assoc _ _ _).symm
  obtain ⟨Dcut,_hNorm,hDcut,_⟩ :=
    OriginalASDRegularSourcePRO002CoreCommutatorFactorization.same_dense_core_bound_factors_through_the_actual_hilbert_read
        Set.univ dense_univ Jsharp C b hb (fun x _ => hBound x)
  refine ⟨Jsharp,Dcut,hCompact,hSharp,?_,?_⟩
  · rw [hDcut]
    dsimp only [C]
    abel
  · change IsCompactOperator C
    rw [← hDcut]
    exact hCompact.clm_comp Dcut

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNativeCutoffCommutator
