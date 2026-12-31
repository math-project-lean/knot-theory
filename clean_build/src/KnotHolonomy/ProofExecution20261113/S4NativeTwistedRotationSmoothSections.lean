import KnotHolonomy.ProofExecution20261113.S4TwistedSmoothTensorFrameGerm
import KnotHolonomy.ProofExecution20261113.S4NativeSpinLift
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothSections

private abbrev Sphere := S4StereographicMetric.S4

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B566:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem coordinate_tmul_smooth :
    ContDiff ℝ ∞ (fun z : H2 × ASDSectors.SU2Model =>
      (z.1 ⊗ₜ[ℂ] z.2 : TensorModel)) := by
  let T := TensorProduct.mkL ℂ H2 ASDSectors.SU2Model
  have h : ContDiff ℂ ∞ (fun z : H2 × ASDSectors.SU2Model => T z.1 z.2) :=
    T.isBoundedBilinearMap.contDiff
  exact h.restrict_scalars ℝ

private theorem coordinate_smul_smooth :
    ContDiff ℝ ∞ (fun z : ℂ × TensorModel => z.1 • z.2) := by
  have h : ContDiff ℂ ∞ (fun z : ℂ × TensorModel => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  exact h.restrict_scalars ℝ

run_cmd recordBoundary "MODEL_TENSOR_SMOOTH"

run_cmd recordBoundary "PLUS_BEGIN"

theorem original_twisted_plus_action_preserves_smooth_sections :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let F := ASDSectors.SU2Model;
    ∀ (d : ∀ p : S4, E.Fiber p →L[ℂ] E.Fiber (R p))
      (L : ∀ p : S4, TwistedPlus E p →ₗ[ℂ] TwistedPlus E (R p)),
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q : Bundle.TotalSpace F E.Fiber => Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)) →
      (∀ (p : S4) (z : NativePlus p) (s : E.Fiber p),
        L p (z ⊗ₜ[ℂ] s) = (S4NativeSpinLift.liftPlus θ p z) ⊗ₜ[ℂ] (d p s)) →
      ∀ (σ : ∀ p : S4, TwistedPlus E p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p))) := by
  classical
  dsimp only
  intro E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d L hd hL σ hσ
  let _ : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let F := ASDSectors.SU2Model
  let D : Bundle.TotalSpace F E.Fiber → Bundle.TotalSpace F E.Fiber :=
    fun q => Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)
  have hR : ContMDiff (𝓡 4) (𝓡 4) ∞ R :=
    RoundS4CyclicGeometry.sphereRotate_smooth θ
  intro p
  obtain ⟨s, t, hs, ht, hFrame⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedPlusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hGerm, -⟩ := hFrame σ hσ
  let a := R p
  let eS := plusChart a
  let eF := fundamentalChart E a
  let S (i : Fin 2) : Sphere → Bundle.TotalSpace H2 NativePlus :=
    S4NativeSpinLift.totalPlus θ ∘ fun q => Bundle.TotalSpace.mk' H2 q (s i q)
  let V (j : Fin 2) : Sphere → Bundle.TotalSpace F E.Fiber :=
    D ∘ fun q => Bundle.TotalSpace.mk' F q (t j q)
  have hsRot (i : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞ (S i) :=
    (S4NativeSpinLift.total_smooth θ).1.comp (hs i)
  have htRot (j : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (V j) :=
    hd.comp (ht j)
  have hp : R p ∈ plusBase E a a := plus_base_cover E a
  have hsMem (i : Fin 2) : S i p ∈ eS.source := by
    rw [eS.mem_source]
    exact hp.1
  have htMem (j : Fin 2) : V j p ∈ eF.source := by
    rw [eF.mem_source]
    exact hp.2
  have hsCoord (i : Fin 2) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (fun q => (eS (S i q)).2) p :=
    ((eS.contMDiffAt_iff (hsMem i)).mp (hsRot i p)).2
  have htCoord (j : Fin 2) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ (fun q => (eF (V j q)).2) p :=
    ((eF.contMDiffAt_iff (htMem j)).mp (htRot j p)).2
  let coord (q : Sphere) : TensorModel :=
    ∑ ij : Fin 2 × Fin 2, f ij q • ((eS (S ij.1 q)).2 ⊗ₜ[ℂ] (eF (V ij.2 q)).2)
  have hCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord p := by
    apply contMDiffAt_finsetSum
    intro ij _
    have hPair := (hsCoord ij.1).prodMk_space (htCoord ij.2)
    have hTensor := coordinate_tmul_smooth.contMDiff.contMDiffAt.comp p hPair
    have hScaled := coordinate_smul_smooth.contMDiff.contMDiffAt.comp p
      ((hf ij p).prodMk_space hTensor)
    simpa only [Function.comp_def] using hScaled
  have he : plusPretrivialization E a a ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, a), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  let _ : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  let w (q : Sphere) : Bundle.TotalSpace TensorModel (TwistedPlus E) :=
    Bundle.TotalSpace.mk' TensorModel (R q) (L q (σ q))
  have hWmem : w p ∈ e.source := by
    rw [e.mem_source]
    exact hp
  refine (e.contMDiffAt_iff hWmem).mpr ⟨hR p, ?_⟩
  apply hCoord.congr_of_eventuallyEq
  have hStay : ∀ᶠ q in 𝓝 p, R q ∈ plusBase E a a :=
    hR.continuous.continuousAt.eventually ((plus_base_open E a a).mem_nhds hp)
  filter_upwards [hStay, hGerm] with q hq hqσ
  change ((plusPretrivialization E a a) (w q)).2 = coord q
  have hValue := congrArg Prod.snd
    (congrFun (plus_pretrivialization_values E a a).1 (w q))
  change ((plusPretrivialization E a a) (w q)).2 =
    (if h : R q ∈ plusBase E a a then plusEquiv E a a (R q) h (L q (σ q)) else 0) at hValue
  rw [dite_eq_left hq] at hValue
  rw [hValue]
  simp only [hqσ, map_sum, map_smul, hL, plus_equiv_tmul]
  rfl

run_cmd recordBoundary "PLUS_DONE"

run_cmd recordBoundary "MINUS_BEGIN"

theorem original_twisted_minus_action_preserves_smooth_sections :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let F := ASDSectors.SU2Model;
    ∀ (d : ∀ p : S4, E.Fiber p →L[ℂ] E.Fiber (R p))
      (L : ∀ p : S4, TwistedMinus E p →ₗ[ℂ] TwistedMinus E (R p)),
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q : Bundle.TotalSpace F E.Fiber => Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)) →
      (∀ (p : S4) (z : NativeMinus p) (s : E.Fiber p),
        L p (z ⊗ₜ[ℂ] s) = (S4NativeSpinLift.liftMinus θ p z) ⊗ₜ[ℂ] (d p s)) →
      ∀ (σ : ∀ p : S4, TwistedMinus E p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p))) := by
  classical
  dsimp only
  intro E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d L hd hL σ hσ
  let _ : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let F := ASDSectors.SU2Model
  let D : Bundle.TotalSpace F E.Fiber → Bundle.TotalSpace F E.Fiber :=
    fun q => Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)
  have hR : ContMDiff (𝓡 4) (𝓡 4) ∞ R :=
    RoundS4CyclicGeometry.sphereRotate_smooth θ
  intro p
  obtain ⟨s, t, hs, ht, hFrame⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedMinusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hGerm, -⟩ := hFrame σ hσ
  let a := R p
  let eS := minusChart a
  let eF := fundamentalChart E a
  let S (i : Fin 2) : Sphere → Bundle.TotalSpace H2 NativeMinus :=
    S4NativeSpinLift.totalMinus θ ∘ fun q => Bundle.TotalSpace.mk' H2 q (s i q)
  let V (j : Fin 2) : Sphere → Bundle.TotalSpace F E.Fiber :=
    D ∘ fun q => Bundle.TotalSpace.mk' F q (t j q)
  have hsRot (i : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞ (S i) :=
    (S4NativeSpinLift.total_smooth θ).2.comp (hs i)
  have htRot (j : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (V j) :=
    hd.comp (ht j)
  have hp : R p ∈ minusBase E a a := minus_base_cover E a
  have hsMem (i : Fin 2) : S i p ∈ eS.source := by
    rw [eS.mem_source]
    exact hp.1
  have htMem (j : Fin 2) : V j p ∈ eF.source := by
    rw [eF.mem_source]
    exact hp.2
  have hsCoord (i : Fin 2) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (fun q => (eS (S i q)).2) p :=
    ((eS.contMDiffAt_iff (hsMem i)).mp (hsRot i p)).2
  have htCoord (j : Fin 2) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ (fun q => (eF (V j q)).2) p :=
    ((eF.contMDiffAt_iff (htMem j)).mp (htRot j p)).2
  let coord (q : Sphere) : TensorModel :=
    ∑ ij : Fin 2 × Fin 2, f ij q • ((eS (S ij.1 q)).2 ⊗ₜ[ℂ] (eF (V ij.2 q)).2)
  have hCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord p := by
    apply contMDiffAt_finsetSum
    intro ij _
    have hPair := (hsCoord ij.1).prodMk_space (htCoord ij.2)
    have hTensor := coordinate_tmul_smooth.contMDiff.contMDiffAt.comp p hPair
    have hScaled := coordinate_smul_smooth.contMDiff.contMDiffAt.comp p
      ((hf ij p).prodMk_space hTensor)
    simpa only [Function.comp_def] using hScaled
  have he : minusPretrivialization E a a ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, a), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  let _ : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  let w (q : Sphere) : Bundle.TotalSpace TensorModel (TwistedMinus E) :=
    Bundle.TotalSpace.mk' TensorModel (R q) (L q (σ q))
  have hWmem : w p ∈ e.source := by
    rw [e.mem_source]
    exact hp
  refine (e.contMDiffAt_iff hWmem).mpr ⟨hR p, ?_⟩
  apply hCoord.congr_of_eventuallyEq
  have hStay : ∀ᶠ q in 𝓝 p, R q ∈ minusBase E a a :=
    hR.continuous.continuousAt.eventually ((minus_base_open E a a).mem_nhds hp)
  filter_upwards [hStay, hGerm] with q hq hqσ
  change ((minusPretrivialization E a a) (w q)).2 = coord q
  have hValue := congrArg Prod.snd
    (congrFun (minus_pretrivialization_values E a a).1 (w q))
  change ((minusPretrivialization E a a) (w q)).2 =
    (if h : R q ∈ minusBase E a a then minusEquiv E a a (R q) h (L q (σ q)) else 0) at hValue
  rw [dite_eq_left hq] at hValue
  rw [hValue]
  simp only [hqσ, map_sum, map_smul, hL, minus_equiv_tmul]
  rfl

run_cmd recordBoundary "MINUS_DONE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothSections
