import KnotHolonomy.ProofExecution20261113.S4OriginalSpinRotationCovariant
import KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothSections
import KnotHolonomy.ProofExecution20261113.S4TwistedSmoothTensorFrameGerm
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped Bundle

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4OriginalTwistedConnectionRotationCovariance

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  let message := s!"B572:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_711cf43c218e_B572_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B572" then
    IO.FS.withFile "B572_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  Lean.logInfo m!"{message}"

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev rotate := RoundS4CyclicGeometry.sphereRotate
private abbrev F := ASDSectors.SU2Model
private abbrev FrameIndex := Fin 2 × Fin 2

private theorem rotate_cancel (θ : ℝ) (p : Sphere) : rotate θ (rotate (-θ) p) = p := by
  change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
  rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]

private theorem rotate_cancel_left (θ : ℝ) (p : Sphere) : rotate (-θ) (rotate θ p) = p := by
  simpa only [neg_neg] using rotate_cancel (-θ) p

private theorem totalSpace_mk_cast {V : Sphere → Type u}
    (q : Bundle.TotalSpace TensorModel V) (p : Sphere) (h : q.proj = p) :
    Bundle.TotalSpace.mk' TensorModel p (h ▸ q.snd) = q := by
  cases q
  cases h
  rfl

run_cmd recordBoundary "INVERSE_CAST_READY"

private theorem rebase_total {V : Sphere → Type u}
    [∀ p, TopologicalSpace (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    (g : Sphere → Bundle.TotalSpace TensorModel V)
    (hg : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ g)
    (hbase : ∀ q : Sphere, (g q).proj = q) :
    ∃ σ : (q : Sphere) → V q,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) ∧
      (∀ q, Bundle.TotalSpace.mk' TensorModel q (σ q) = g q) := by
  let σ (q : Sphere) := hbase q ▸ (g q).snd
  have hσ (q : Sphere) : Bundle.TotalSpace.mk' TensorModel q (σ q) = g q :=
    totalSpace_mk_cast (g q) q (hbase q)
  refine ⟨σ, ?_, hσ⟩
  rw [funext hσ]
  exact hg

run_cmd recordBoundary "GENERIC_REBASE"

private theorem rebase_over_inverse {V : Sphere → Type u}
    [∀ p, TopologicalSpace (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    (R Q : Sphere → Sphere) (hL : Function.LeftInverse Q R) (hR : Function.RightInverse Q R)
    (hQ : ContMDiff (𝓡 4) (𝓡 4) ∞ Q)
    (τ : (p : Sphere) → V (R p))
    (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p => Bundle.TotalSpace.mk' TensorModel (R p) (τ p))) :
    ∃ σ : (p : Sphere) → V p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (σ p)) ∧
      (∀ p, σ (R p) = τ p) := by
  let g' (p : Sphere) : Bundle.TotalSpace TensorModel V :=
    Bundle.TotalSpace.mk' TensorModel (R p) (τ p)
  let g : Sphere → Bundle.TotalSpace TensorModel V := g' ∘ Q
  have hg : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ g := hτ.comp hQ
  have hbase (q : Sphere) : (g q).proj = q := hR q
  obtain ⟨σ, hs, hσ⟩ := rebase_total g hg hbase
  refine ⟨σ, hs, fun p => ?_⟩
  have htotal : Bundle.TotalSpace.mk' TensorModel (R p) (σ (R p)) =
      Bundle.TotalSpace.mk' TensorModel (R p) (τ p) :=
    (hσ (R p)).trans (congrArg g' (hL p))
  exact Bundle.TotalSpace.mk_injective (R p) htotal

run_cmd recordBoundary "INVERSE_REBASE_READY"

private theorem rotated_coefficient_derivative
    (θ : ℝ) (f : Sphere → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (f ∘ rotate (-θ)) (rotate θ p)
      (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) = mvfderiv (𝓡 4) f p v := by
  have hfR : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f ∘ rotate (-θ)) :=
    hf.comp (RoundS4CyclicGeometry.sphereRotate_smooth (-θ))
  have hfun : (f ∘ rotate (-θ)) ∘ rotate θ = f :=
    funext fun q => congrArg f (rotate_cancel_left θ q)
  have hRAt := (RoundS4CyclicGeometry.sphereRotate_smooth θ).mdifferentiableAt
    (x := p) (by simp)
  have hfRAt := hfR.mdifferentiableAt (x := rotate θ p) (by simp)
  have h := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓡 4)
    (f := rotate θ) (g := f ∘ rotate (-θ)) p hfRAt hRAt v
  rw [hfun] at h
  exact h.symm

run_cmd recordBoundary "INVERSE_SECTION_AND_COEFFICIENT"

private theorem transport_germ
    (R Q : Sphere → Sphere) (hInv : Function.RightInverse Q R)
    (p : Sphere) (hQ : Tendsto Q (𝓝 (R p)) (𝓝 p))
    (P P' : Sphere → Prop) (hP : ∀ᶠ x in 𝓝 p, P x)
    (hTransfer : ∀ r, P r → P' (R r)) :
    ∀ᶠ x in 𝓝 (R p), P' x := by
  filter_upwards [hQ.eventually hP] with q hq
  exact (congrArg P' (hInv q)).mp (hTransfer (Q q) hq)

run_cmd recordBoundary "TRANSPORT_GERM"

private theorem covariant_germ_sum {V : Sphere → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    [VectorBundle ℝ TensorModel V] [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (σ : (p : Sphere) → V p) (g : FrameIndex → (p : Sphere) → V p)
    (p : Sphere) (v : TangentSpace (𝓡 4) p)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)))
    (hg : ∀ i, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)))
    (hGerm : ∀ᶠ q in 𝓝 p, σ q = ∑ i : FrameIndex, g i q) :
    D σ p v = ∑ i : FrameIndex, D (g i) p v := by
  classical
  have hSmooth (t : Finset FrameIndex) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (∑ i ∈ t, g i q)) p :=
    ContMDiffAt.sum_section (s := t) (fun i _ => hg i p)
  have hSum (t : Finset FrameIndex) :
      D (fun q => ∑ i ∈ t, g i q) p = ∑ i ∈ t, D (g i) p := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change D (0 : (q : Sphere) → V q) p = 0
      exact D.isCovariantDerivativeOnUniv.zero
    | @insert i t hi ih =>
      have heq : (fun q => ∑ j ∈ insert i t, g j q) = g i + (fun q => ∑ j ∈ t, g j q) :=
        funext fun q => Finset.sum_insert hi
      rw [heq, D.isCovariantDerivativeOnUniv.add ((hg i).mdifferentiableAt (by simp))
        ((hSmooth t).mdifferentiableAt (by simp)), ih, Finset.sum_insert hi]
  have hG := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hσ.mdifferentiableAt (by simp))
    ((hSmooth Finset.univ).mdifferentiableAt (by simp)) Filter.univ_mem hGerm
  rw [hG, hSum Finset.univ]
  simp only [sum_apply]

run_cmd recordBoundary "COVARIANT_GERM_SUM"

private theorem model_tensor_smooth :
    ContDiff ℝ ∞ (fun z : H2 × F => (z.1 ⊗ₜ[ℂ] z.2 : TensorModel)) := by
  let B := TensorProduct.mkL ℂ H2 F
  have h : ContDiff ℂ ∞ (fun z : H2 × F => B z.1 z.2) :=
    B.isBoundedBilinearMap.contDiff
  exact h.restrict_scalars ℝ

private theorem model_complex_smul_smooth :
    ContDiff ℝ ∞ (fun z : ℂ × TensorModel => z.1 • z.2) := by
  have h : ContDiff ℂ ∞ (fun z : ℂ × TensorModel => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  exact h.restrict_scalars ℝ

private theorem model_weighted_tensor_smooth
    (f : Sphere → ℂ) (s : Sphere → H2) (t : Sphere → F) (p : Sphere)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p)
    (hs : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ s p)
    (ht : ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ t p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => f q • (s q ⊗ₜ[ℂ] t q)) p := by
  have hPair : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2 × F) ∞ (fun q => (s q, t q)) p :=
    hs.prodMk_space ht
  have hTensor : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => s q ⊗ₜ[ℂ] t q) p := by
    simpa only [Function.comp_def] using model_tensor_smooth.contMDiff.contMDiffAt.comp p hPair
  have hScalePair : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × TensorModel) ∞
      (fun q => (f q, s q ⊗ₜ[ℂ] t q)) p := hf.prodMk_space hTensor
  simpa only [Function.comp_def] using model_complex_smul_smooth.contMDiff.contMDiffAt.comp p hScalePair

run_cmd recordBoundary "MODEL_WEIGHTED_TENSOR"

private theorem plus_weighted_tensor_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (f : Sphere → ℂ) (s : (p : Sphere) → NativePlus p) (t : (p : Sphere) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun p => Bundle.TotalSpace.mk' H2 p (s p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun p => Bundle.TotalSpace.mk' F p (t p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (f p • (s p ⊗ₜ[ℂ] t p))) := by
  classical
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let _ : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro f s t hf hs ht p
  let eS := plusChart p
  let eF := fundamentalChart E p
  have hp : p ∈ plusBase E p p := plus_base_cover E p
  have hsCoord := (eS.contMDiffAt_section_iff hp.1).mp (hs p)
  have htCoord := (eF.contMDiffAt_section_iff hp.2).mp (ht p)
  have he : plusPretrivialization E p p ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(p, p), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  let _ : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hCoord := model_weighted_tensor_smooth f
    (fun p => (eS (Bundle.TotalSpace.mk' H2 p (s p))).2)
    (fun p => (eF (Bundle.TotalSpace.mk' F p (t p))).2) p (hf p) hsCoord htCoord
  apply hCoord.congr_of_eventuallyEq
  filter_upwards [(plus_base_open E p p).mem_nhds hp] with q hq
  let w : Bundle.TotalSpace TensorModel (TwistedPlus E) :=
    Bundle.TotalSpace.mk' TensorModel q (f q • (s q ⊗ₜ[ℂ] t q))
  change ((plusPretrivialization E p p) w).2 = _
  have hValue := congrArg Prod.snd
    (congrFun (plus_pretrivialization_values E p p).1 w)
  change ((plusPretrivialization E p p) w).2 =
    (if h : q ∈ plusBase E p p then plusEquiv E p p q h (f q • (s q ⊗ₜ[ℂ] t q)) else 0) at hValue
  rw [dite_eq_left hq] at hValue
  rw [hValue, map_smul, plus_equiv_tmul]

run_cmd recordBoundary "PLUS_WEIGHTED_TENSOR"

private theorem minus_weighted_tensor_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (f : Sphere → ℂ) (s : (p : Sphere) → NativeMinus p) (t : (p : Sphere) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun p => Bundle.TotalSpace.mk' H2 p (s p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun p => Bundle.TotalSpace.mk' F p (t p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (f p • (s p ⊗ₜ[ℂ] t p))) := by
  classical
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let _ : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro f s t hf hs ht p
  let eS := minusChart p
  let eF := fundamentalChart E p
  have hp : p ∈ minusBase E p p := minus_base_cover E p
  have hsCoord := (eS.contMDiffAt_section_iff hp.1).mp (hs p)
  have htCoord := (eF.contMDiffAt_section_iff hp.2).mp (ht p)
  have he : minusPretrivialization E p p ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(p, p), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  let _ : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hCoord := model_weighted_tensor_smooth f
    (fun p => (eS (Bundle.TotalSpace.mk' H2 p (s p))).2)
    (fun p => (eF (Bundle.TotalSpace.mk' F p (t p))).2) p (hf p) hsCoord htCoord
  apply hCoord.congr_of_eventuallyEq
  filter_upwards [(minus_base_open E p p).mem_nhds hp] with q hq
  let w : Bundle.TotalSpace TensorModel (TwistedMinus E) :=
    Bundle.TotalSpace.mk' TensorModel q (f q • (s q ⊗ₜ[ℂ] t q))
  change ((minusPretrivialization E p p) w).2 = _
  have hValue := congrArg Prod.snd
    (congrFun (minus_pretrivialization_values E p p).1 w)
  change ((minusPretrivialization E p p) w).2 =
    (if h : q ∈ minusBase E p p then minusEquiv E p p q h (f q • (s q ⊗ₜ[ℂ] t q)) else 0) at hValue
  rw [dite_eq_left hq] at hValue
  rw [hValue, map_smul, minus_equiv_tmul]

run_cmd recordBoundary "MINUS_WEIGHTED_TENSOR"

run_cmd recordBoundary "PLUS_BEGIN"

set_option maxHeartbeats 700000 in
theorem original_plus_twisted_rotation_preserves_same_tensor_connection :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (θ : ℝ),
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
    let dR := fun p : S4 => mfderiv (𝓡 4) (𝓡 4) R p;
    let SmoothFund := fun t : (p : S4) → E.Fiber p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' F p (t p));
    let SmoothTw := fun s : (p : S4) → TwistedPlus E p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
    ∀ (d : (p : S4) → E.Fiber p →L[ℂ] E.Fiber (R p))
      (L : (p : S4) → TwistedPlus E p →ₗ[ℂ] TwistedPlus E (R p)),
      (∀ (f : S4 → ℂ) (t : (p : S4) → E.Fiber p),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothFund t →
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A (fun x => f x • t x) p v =
            f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) →
      (∀ (t : (p : S4) → E.Fiber p), SmoothFund t →
        ∃ tR : (p : S4) → E.Fiber p,
          SmoothFund tR ∧ (∀ p : S4, tR (R p) = d p (t p)) ∧
          (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            A tR (R p) (dR p v) = d p (A t p v))) →
      (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
        L p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
      ∀ (σ : (p : S4) → TwistedPlus E p), SmoothTw σ →
        ∃ σR : (p : S4) → TwistedPlus E p,
          SmoothTw σR ∧ (∀ p : S4, σR (R p) = L p (σ p)) ∧
          (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            S4TwistedCovariantDerivative.tensorConnectionPlus E A σR (R p) (dR p v) =
              L p (S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p v)) := by
  classical
  dsimp only
  intro E A θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let _ : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro d L hLeib hd hFund hL σ hσ
  let R := rotate θ
  let ρ := rotate (-θ)
  let dR (p : Sphere) := mfderiv (𝓡 4) (𝓡 4) R p
  let C : CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E) :=
    S4TwistedCovariantDerivative.tensorConnectionPlus E A
  have hPush : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p))) :=
    S4NativeTwistedRotationSmoothSections.original_twisted_plus_action_preserves_smooth_sections
      E θ d L hd hL σ hσ
  obtain ⟨σR, hσR, hSlide⟩ :=
    rebase_over_inverse R ρ (rotate_cancel_left θ) (rotate_cancel θ)
      (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)) (fun p => L p (σ p)) hPush
  refine ⟨σR, hσR, hSlide, ?_⟩
  intro p v
  change C σR (R p) (dR p v) = L p (C σ p v)
  obtain ⟨s, t, hs, ht, hFrame⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedPlusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hgerm, -⟩ := hFrame σ hσ
  choose sR hsV hsD using fun i : Fin 2 =>
    S4OriginalSpinRotationCovariant.original_spin_rotation_preserves_native_plus_connection θ
      (⟨s i, hs i⟩ : ContMDiffSection (𝓡 4) H2 ∞ NativePlus)
  have hsValue (i : Fin 2) (q : Sphere) :
      sR i (R q) = S4NativeSpinLift.liftPlus θ q (s i q) := hsV i q
  choose tR htR htV htD using fun j : Fin 2 => hFund (t j) (ht j)
  let fR (ij : FrameIndex) : Sphere → ℂ := f ij ∘ ρ
  let k (ij : FrameIndex) (q : Sphere) : TwistedPlus E q := s ij.1 q ⊗ₜ[ℂ] t ij.2 q
  let kR (ij : FrameIndex) (q : Sphere) : TwistedPlus E q := sR ij.1 q ⊗ₜ[ℂ] tR ij.2 q
  let g (ij : FrameIndex) (q : Sphere) : TwistedPlus E q := f ij q • k ij q
  let gR (ij : FrameIndex) (q : Sphere) : TwistedPlus E q := fR ij q • kR ij q
  have hfR (ij : FrameIndex) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fR ij) :=
    (hf ij).comp (RoundS4CyclicGeometry.sphereRotate_smooth (-θ))
  have hfV (ij : FrameIndex) (q : Sphere) : fR ij (R q) = f ij q :=
    congrArg (f ij) (rotate_cancel_left θ q)
  have hg (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (g ij q)) :=
    plus_weighted_tensor_smooth E (f ij) (s ij.1) (t ij.2) (hf ij) (hs ij.1) (ht ij.2)
  have hgR (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (gR ij q)) :=
    plus_weighted_tensor_smooth E (fR ij) (sR ij.1) (tR ij.2) (hfR ij)
      (sR ij.1).contMDiff (htR ij.2)
  have hk (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (k ij q)) := by
    simpa only [one_smul] using
      plus_weighted_tensor_smooth E (fun _ => (1 : ℂ)) (s ij.1) (t ij.2)
        contMDiff_const (hs ij.1) (ht ij.2)
  have hkR (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (kR ij q)) := by
    simpa only [one_smul] using
      plus_weighted_tensor_smooth E (fun _ => (1 : ℂ)) (sR ij.1) (tR ij.2)
        contMDiff_const (sR ij.1).contMDiff (htR ij.2)
  have hkV (ij : FrameIndex) (q : Sphere) : kR ij (R q) = L q (k ij q) := by
    dsimp only [kR, k]
    rw [hsValue ij.1, htV ij.2, hL]
  have hkD (ij : FrameIndex) : C (kR ij) (R p) (dR p v) = L p (C (k ij) p v) := by
    let D := S4NativeSpinCovariantDerivative.spinConnectionPlus
    have hsrc : C (k ij) p v =
        (D (s ij.1) p v) ⊗ₜ[ℂ] (t ij.2 p) + (s ij.1 p) ⊗ₜ[ℂ] (A (t ij.2) p v) :=
      S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.1 E A hLeib
        Set.univ isOpen_univ (s ij.1) (t ij.2) (hs ij.1).contMDiffOn (ht ij.2).contMDiffOn
        p (Set.mem_univ p) v
    have htgt : C (kR ij) (R p) (dR p v) =
        (D (fun q => sR ij.1 q) (R p) (dR p v)) ⊗ₜ[ℂ] (tR ij.2 (R p)) +
          (sR ij.1 (R p)) ⊗ₜ[ℂ] (A (tR ij.2) (R p) (dR p v)) :=
      S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.1 E A hLeib
        Set.univ isOpen_univ (sR ij.1) (tR ij.2) (sR ij.1).contMDiff.contMDiffOn
        (htR ij.2).contMDiffOn (R p) (Set.mem_univ (R p)) (dR p v)
    have hSpin : D (fun q => sR ij.1 q) (R p) (dR p v) =
        S4NativeSpinLift.liftPlus θ p (D (s ij.1) p v) := hsD ij.1 p v
    have hFundDeriv : A (tR ij.2) (R p) (dR p v) = d p (A (t ij.2) p v) := htD ij.2 p v
    rw [hsrc, htgt, map_add, hL, hL, hSpin, hFundDeriv, hsValue ij.1, htV ij.2]
  have hgD (ij : FrameIndex) : C (gR ij) (R p) (dR p v) = L p (C (g ij) p v) := by
    have hsrc : C (g ij) p v =
        f ij p • C (k ij) p v + (mvfderiv (𝓡 4) (f ij) p v) • k ij p :=
      (S4TwistedCovariantDerivative.tensor_connection_local_laws.1).2 E A (k ij) (f ij) p
        ((hk ij).mdifferentiableAt (by simp)) ((hf ij).mdifferentiableAt (by simp)) v
    have htgt : C (gR ij) (R p) (dR p v) =
        fR ij (R p) • C (kR ij) (R p) (dR p v) +
          (mvfderiv (𝓡 4) (fR ij) (R p) (dR p v)) • kR ij (R p) :=
      (S4TwistedCovariantDerivative.tensor_connection_local_laws.1).2 E A (kR ij) (fR ij) (R p)
        ((hkR ij).mdifferentiableAt (by simp)) ((hfR ij).mdifferentiableAt (by simp)) (dR p v)
    have hDiff : mvfderiv (𝓡 4) (fR ij) (R p) (dR p v) = mvfderiv (𝓡 4) (f ij) p v :=
      rotated_coefficient_derivative θ (f ij) (hf ij) p v
    simp only [hsrc, htgt, hfV, hDiff, hkD, hkV, map_add, map_smul]
  have hTransfer (r : Sphere) (hr : σ r = ∑ ij : FrameIndex, g ij r) :
      σR (R r) = ∑ ij : FrameIndex, gR ij (R r) := by
    rw [hSlide r, hr, map_sum]
    apply Finset.sum_congr rfl
    intro ij _
    change L r (f ij r • k ij r) = fR ij (R r) • kR ij (R r)
    rw [map_smul, hfV, hkV]
  have hPull : Tendsto ρ (𝓝 (R p)) (𝓝 p) := by
    have hc : ContinuousAt ρ (R p) :=
      (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)).continuous.continuousAt
    simpa only [ContinuousAt, R, ρ, rotate_cancel_left] using hc
  have hgermR : ∀ᶠ q in 𝓝 (R p), σR q = ∑ ij : FrameIndex, gR ij q :=
    transport_germ R ρ (rotate_cancel θ) p hPull
      (fun q => σ q = ∑ ij : FrameIndex, g ij q)
      (fun q => σR q = ∑ ij : FrameIndex, gR ij q) hgerm hTransfer
  calc
    C σR (R p) (dR p v) = ∑ ij : FrameIndex, C (gR ij) (R p) (dR p v) :=
      covariant_germ_sum C σR gR (R p) (dR p v) hσR hgR hgermR
    _ = ∑ ij : FrameIndex, L p (C (g ij) p v) :=
      Finset.sum_congr rfl fun ij _ => hgD ij
    _ = L p (∑ ij : FrameIndex, C (g ij) p v) := (map_sum (L p) _ _).symm
    _ = L p (C σ p v) := congrArg (L p) (covariant_germ_sum C σ g p v hσ hg hgerm).symm

run_cmd recordBoundary "PLUS_DONE"

run_cmd recordBoundary "MINUS_BEGIN"

set_option maxHeartbeats 700000 in
theorem original_minus_twisted_rotation_preserves_same_tensor_connection :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (θ : ℝ),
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
    let dR := fun p : S4 => mfderiv (𝓡 4) (𝓡 4) R p;
    let SmoothFund := fun t : (p : S4) → E.Fiber p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' F p (t p));
    let SmoothTw := fun s : (p : S4) → TwistedMinus E p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
    ∀ (d : (p : S4) → E.Fiber p →L[ℂ] E.Fiber (R p))
      (L : (p : S4) → TwistedMinus E p →ₗ[ℂ] TwistedMinus E (R p)),
      (∀ (f : S4 → ℂ) (t : (p : S4) → E.Fiber p),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothFund t →
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A (fun x => f x • t x) p v =
            f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) →
      (∀ (t : (p : S4) → E.Fiber p), SmoothFund t →
        ∃ tR : (p : S4) → E.Fiber p,
          SmoothFund tR ∧ (∀ p : S4, tR (R p) = d p (t p)) ∧
          (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            A tR (R p) (dR p v) = d p (A t p v))) →
      (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
        L p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
      ∀ (σ : (p : S4) → TwistedMinus E p), SmoothTw σ →
        ∃ σR : (p : S4) → TwistedMinus E p,
          SmoothTw σR ∧ (∀ p : S4, σR (R p) = L p (σ p)) ∧
          (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            S4TwistedCovariantDerivative.tensorConnectionMinus E A σR (R p) (dR p v) =
              L p (S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p v)) := by
  classical
  dsimp only
  intro E A θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let _ : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro d L hLeib hd hFund hL σ hσ
  let R := rotate θ
  let ρ := rotate (-θ)
  let dR (p : Sphere) := mfderiv (𝓡 4) (𝓡 4) R p
  let C : CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E) :=
    S4TwistedCovariantDerivative.tensorConnectionMinus E A
  have hPush : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p))) :=
    S4NativeTwistedRotationSmoothSections.original_twisted_minus_action_preserves_smooth_sections
      E θ d L hd hL σ hσ
  obtain ⟨σR, hσR, hSlide⟩ :=
    rebase_over_inverse R ρ (rotate_cancel_left θ) (rotate_cancel θ)
      (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)) (fun p => L p (σ p)) hPush
  refine ⟨σR, hσR, hSlide, ?_⟩
  intro p v
  change C σR (R p) (dR p v) = L p (C σ p v)
  obtain ⟨s, t, hs, ht, hFrame⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedMinusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hgerm, -⟩ := hFrame σ hσ
  choose sR hsV hsD using fun i : Fin 2 =>
    S4OriginalSpinRotationCovariant.original_spin_rotation_preserves_native_minus_connection θ
      (⟨s i, hs i⟩ : ContMDiffSection (𝓡 4) H2 ∞ NativeMinus)
  have hsValue (i : Fin 2) (q : Sphere) :
      sR i (R q) = S4NativeSpinLift.liftMinus θ q (s i q) := hsV i q
  choose tR htR htV htD using fun j : Fin 2 => hFund (t j) (ht j)
  let fR (ij : FrameIndex) : Sphere → ℂ := f ij ∘ ρ
  let k (ij : FrameIndex) (q : Sphere) : TwistedMinus E q := s ij.1 q ⊗ₜ[ℂ] t ij.2 q
  let kR (ij : FrameIndex) (q : Sphere) : TwistedMinus E q := sR ij.1 q ⊗ₜ[ℂ] tR ij.2 q
  let g (ij : FrameIndex) (q : Sphere) : TwistedMinus E q := f ij q • k ij q
  let gR (ij : FrameIndex) (q : Sphere) : TwistedMinus E q := fR ij q • kR ij q
  have hfR (ij : FrameIndex) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fR ij) :=
    (hf ij).comp (RoundS4CyclicGeometry.sphereRotate_smooth (-θ))
  have hfV (ij : FrameIndex) (q : Sphere) : fR ij (R q) = f ij q :=
    congrArg (f ij) (rotate_cancel_left θ q)
  have hg (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (g ij q)) :=
    minus_weighted_tensor_smooth E (f ij) (s ij.1) (t ij.2) (hf ij) (hs ij.1) (ht ij.2)
  have hgR (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (gR ij q)) :=
    minus_weighted_tensor_smooth E (fR ij) (sR ij.1) (tR ij.2) (hfR ij)
      (sR ij.1).contMDiff (htR ij.2)
  have hk (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (k ij q)) := by
    simpa only [one_smul] using
      minus_weighted_tensor_smooth E (fun _ => (1 : ℂ)) (s ij.1) (t ij.2)
        contMDiff_const (hs ij.1) (ht ij.2)
  have hkR (ij : FrameIndex) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (kR ij q)) := by
    simpa only [one_smul] using
      minus_weighted_tensor_smooth E (fun _ => (1 : ℂ)) (sR ij.1) (tR ij.2)
        contMDiff_const (sR ij.1).contMDiff (htR ij.2)
  have hkV (ij : FrameIndex) (q : Sphere) : kR ij (R q) = L q (k ij q) := by
    dsimp only [kR, k]
    rw [hsValue ij.1, htV ij.2, hL]
  have hkD (ij : FrameIndex) : C (kR ij) (R p) (dR p v) = L p (C (k ij) p v) := by
    let D := S4NativeSpinCovariantDerivative.spinConnectionMinus
    have hsrc : C (k ij) p v =
        (D (s ij.1) p v) ⊗ₜ[ℂ] (t ij.2 p) + (s ij.1 p) ⊗ₜ[ℂ] (A (t ij.2) p v) :=
      S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.2 E A hLeib
        Set.univ isOpen_univ (s ij.1) (t ij.2) (hs ij.1).contMDiffOn (ht ij.2).contMDiffOn
        p (Set.mem_univ p) v
    have htgt : C (kR ij) (R p) (dR p v) =
        (D (fun q => sR ij.1 q) (R p) (dR p v)) ⊗ₜ[ℂ] (tR ij.2 (R p)) +
          (sR ij.1 (R p)) ⊗ₜ[ℂ] (A (tR ij.2) (R p) (dR p v)) :=
      S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.2 E A hLeib
        Set.univ isOpen_univ (sR ij.1) (tR ij.2) (sR ij.1).contMDiff.contMDiffOn
        (htR ij.2).contMDiffOn (R p) (Set.mem_univ (R p)) (dR p v)
    have hSpin : D (fun q => sR ij.1 q) (R p) (dR p v) =
        S4NativeSpinLift.liftMinus θ p (D (s ij.1) p v) := hsD ij.1 p v
    have hFundDeriv : A (tR ij.2) (R p) (dR p v) = d p (A (t ij.2) p v) := htD ij.2 p v
    rw [hsrc, htgt, map_add, hL, hL, hSpin, hFundDeriv, hsValue ij.1, htV ij.2]
  have hgD (ij : FrameIndex) : C (gR ij) (R p) (dR p v) = L p (C (g ij) p v) := by
    have hsrc : C (g ij) p v =
        f ij p • C (k ij) p v + (mvfderiv (𝓡 4) (f ij) p v) • k ij p :=
      (S4TwistedCovariantDerivative.tensor_connection_local_laws.2).2 E A (k ij) (f ij) p
        ((hk ij).mdifferentiableAt (by simp)) ((hf ij).mdifferentiableAt (by simp)) v
    have htgt : C (gR ij) (R p) (dR p v) =
        fR ij (R p) • C (kR ij) (R p) (dR p v) +
          (mvfderiv (𝓡 4) (fR ij) (R p) (dR p v)) • kR ij (R p) :=
      (S4TwistedCovariantDerivative.tensor_connection_local_laws.2).2 E A (kR ij) (fR ij) (R p)
        ((hkR ij).mdifferentiableAt (by simp)) ((hfR ij).mdifferentiableAt (by simp)) (dR p v)
    have hDiff : mvfderiv (𝓡 4) (fR ij) (R p) (dR p v) = mvfderiv (𝓡 4) (f ij) p v :=
      rotated_coefficient_derivative θ (f ij) (hf ij) p v
    simp only [hsrc, htgt, hfV, hDiff, hkD, hkV, map_add, map_smul]
  have hTransfer (r : Sphere) (hr : σ r = ∑ ij : FrameIndex, g ij r) :
      σR (R r) = ∑ ij : FrameIndex, gR ij (R r) := by
    rw [hSlide r, hr, map_sum]
    apply Finset.sum_congr rfl
    intro ij _
    change L r (f ij r • k ij r) = fR ij (R r) • kR ij (R r)
    rw [map_smul, hfV, hkV]
  have hPull : Tendsto ρ (𝓝 (R p)) (𝓝 p) := by
    have hc : ContinuousAt ρ (R p) :=
      (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)).continuous.continuousAt
    simpa only [ContinuousAt, R, ρ, rotate_cancel_left] using hc
  have hgermR : ∀ᶠ q in 𝓝 (R p), σR q = ∑ ij : FrameIndex, gR ij q :=
    transport_germ R ρ (rotate_cancel θ) p hPull
      (fun q => σ q = ∑ ij : FrameIndex, g ij q)
      (fun q => σR q = ∑ ij : FrameIndex, gR ij q) hgerm hTransfer
  calc
    C σR (R p) (dR p v) = ∑ ij : FrameIndex, C (gR ij) (R p) (dR p v) :=
      covariant_germ_sum C σR gR (R p) (dR p v) hσR hgR hgermR
    _ = ∑ ij : FrameIndex, L p (C (g ij) p v) :=
      Finset.sum_congr rfl fun ij _ => hgD ij
    _ = L p (∑ ij : FrameIndex, C (g ij) p v) := (map_sum (L p) _ _).symm
    _ = L p (C σ p v) := congrArg (L p) (covariant_germ_sum C σ g p v hσ hg hgerm).symm

run_cmd recordBoundary "MINUS_DONE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalTwistedConnectionRotationCovariance
