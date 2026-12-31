import KnotHolonomy.ProofExecution20261113.S4TwistedSmoothTensorFrameGerm
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity

noncomputable section
open Set Function Filter Bundle Manifold Module Topology InnerProductSpace
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate Bundle

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B217:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7c505a85264f_B217_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B217" then
    IO.FS.withFile "B217_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4TwistedPlusHermitianPairingSmooth

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4StereographicMetric

private abbrev S4 := S4StereographicMetric.S4

universe u

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "BEGIN"

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

private theorem nativePlus_ambient_smooth (s : (q : S4) → NativePlus q)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ (fun q => (s q : H4)) := by
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
    (S4NativeSpinBundles.nativePlus_embedding_smooth.comp hs).snd

private theorem nativePlus_inner_smooth (s t : (q : S4) → NativePlus q)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)))
    (ht : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (t q))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => inner ℂ (s q) (t q)) := by
  change ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞
    (fun q => inner ℂ (s q : H4) (t q : H4))
  have hInner : ContDiff ℝ ∞ (fun z : H4 × H4 => inner ℂ z.1 z.2) := contDiff_inner
  exact hInner.contMDiff.comp ((nativePlus_ambient_smooth s hs).prodMk_space
    (nativePlus_ambient_smooth t ht))

run_cmd recordBoundary "SPIN_INNER_SMOOTH_DONE"

private theorem gauge_mul_I_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (t : (q : S4) → E.Fiber q) (p : S4)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (Complex.I • t q)) p := by
  rw [Bundle.contMDiffAt_section] at ht ⊢
  let e := trivializationAt SU2Model E.Fiber p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.Fiber p
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => Complex.I • (e ⟨q, t q⟩).2) p :=
    (contDiff_const_smul (𝕜 := ℝ) (F := SU2Model) Complex.I).contMDiff.contMDiffAt.comp p ht
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.linear ℂ hq).2 Complex.I (t q)

-- Polarize the squared norm of the actual sections in the actual Hermitian metric.
private theorem gauge_inner_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (s t : (q : S4) → E.Fiber q) (p : S4)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => inner ℂ (s q) (t q)) p := by
  let tI : (q : S4) → E.Fiber q := fun q => Complex.I • t q
  have htI : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (tI q)) p :=
    gauge_mul_I_smooth_at E t p ht
  have normSq (r : (q : S4) → E.Fiber q)
      (hr : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (r q)) p) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => ((‖r q‖ ^ 2 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (E.normSquare_smooth.contMDiffAt.comp p hr)
  have h1 := normSq (s + t) (hs.add_section ht)
  have h2 := normSq (s - t) (hs.sub_section ht)
  have h3 := normSq (s - tI) (hs.sub_section htI)
  have h4 := normSq (s + tI) (hs.add_section htI)
  have hpol : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => (((‖s q + t q‖ ^ 2 : ℝ) : ℂ) - ((‖s q - t q‖ ^ 2 : ℝ) : ℂ) +
        (((‖s q - Complex.I • t q‖ ^ 2 : ℝ) : ℂ) -
          ((‖s q + Complex.I • t q‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4) p :=
    ((h1.sub h2).add ((h3.sub h4).mul contMDiffAt_const)).div_const 4
  apply hpol.congr_of_eventuallyEq
  filter_upwards with q
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (s q) (t q)
  rw [hI] at h
  push_cast at h ⊢
  exact h

run_cmd recordBoundary "GAUGE_INNER_SMOOTH_DONE"

private abbrev FrameIndex := Fin 2 × Fin 2

private theorem tensor_frame_pairing
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (s : Fin 2 → V) (t : Fin 2 → W) (f g : FrameIndex → ℂ) :
    inner ℂ (∑ ij : FrameIndex, f ij • (s ij.1 ⊗ₜ[ℂ] t ij.2))
      (∑ kl : FrameIndex, g kl • (s kl.1 ⊗ₜ[ℂ] t kl.2)) =
      ∑ ij : FrameIndex, ∑ kl : FrameIndex,
        conj (f ij) * g kl * inner ℂ (s ij.1) (s kl.1) * inner ℂ (t ij.2) (t kl.2) := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro ij _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro kl _
  let v : V ⊗[ℂ] W := s ij.1 ⊗ₜ[ℂ] t ij.2
  let w : V ⊗[ℂ] W := s kl.1 ⊗ₜ[ℂ] t kl.2
  change inner ℂ (f ij • v) (g kl • w) = _
  have hInner : inner ℂ v w = inner ℂ (s ij.1) (s kl.1) * inner ℂ (t ij.2) (t kl.2) :=
    TensorProduct.inner_tmul ℂ _ _ _ _
  rw [inner_smul_left (𝕜 := ℂ) v (g kl • w) (f ij),
    inner_smul_right (𝕜 := ℂ) v w (g kl), hInner]
  ring

private theorem conjugate_smooth_at (f : S4 → ℂ) (p : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => conj (f q)) p :=
  Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp p hf

run_cmd recordBoundary "TENSOR_PAIRING_ALGEBRA_DONE"

theorem twistedPlus_inner_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ τ : (p : S4) → TwistedPlus E p),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) →
ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p : S4 => inner ℂ (σ p) (τ p)) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ τ hσ hτ p
  obtain ⟨s, t, hs, ht, hFrame⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedPlusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hσGerm, _⟩ := hFrame σ hσ
  obtain ⟨g, hg, hτGerm, _⟩ := hFrame τ hτ
  let term (ij kl : FrameIndex) (q : S4) : ℂ :=
    conj (f ij q) * g kl q * inner ℂ (s ij.1 q) (s kl.1 q) * inner ℂ (t ij.2 q) (t kl.2 q)
  have hTerm (ij kl : FrameIndex) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (term ij kl) p := by
    have hSpin := nativePlus_inner_smooth (s ij.1) (s kl.1) (hs ij.1) (hs kl.1)
    have hGauge := gauge_inner_smooth_at E (t ij.2) (t kl.2) p
      (ht ij.2).contMDiffAt (ht kl.2).contMDiffAt
    exact (((conjugate_smooth_at (f ij) p (hf ij).contMDiffAt).mul
      (hg kl).contMDiffAt).mul hSpin.contMDiffAt).mul hGauge
  have hSum : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => ∑ ij : FrameIndex, ∑ kl : FrameIndex, term ij kl q) p := by
    apply contMDiffAt_finsetSum
    intro ij _
    apply contMDiffAt_finsetSum
    intro kl _
    exact hTerm ij kl
  apply hSum.congr_of_eventuallyEq
  filter_upwards [hσGerm, hτGerm] with q hσq hτq
  rw [hσq, hτq]
  exact tensor_frame_pairing (fun i => s i q) (fun j => t j q)
    (fun ij => f ij q) (fun kl => g kl q)

run_cmd recordBoundary "WHOLE_SMOOTH_DONE"

end KnotHolonomy.ProofExecution20261113.S4TwistedPlusHermitianPairingSmooth

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "SOURCE_EOF"
