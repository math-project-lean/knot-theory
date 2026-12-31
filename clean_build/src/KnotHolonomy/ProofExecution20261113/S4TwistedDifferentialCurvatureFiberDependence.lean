import KnotHolonomy.ProofExecution20261113.S4TwistedSmoothTensorFrameGerm
import KnotHolonomy.ProofExecution20261113.S4TwistedDifferentialCurvatureLinearity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDifferentialCurvatureFiberDependence

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4StereographicMetric
open S4TwistedSmoothTensorFrameGerm S4TwistedDifferentialCurvatureLinearity

private abbrev S4 := S4StereographicMetric.S4

universe u

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B191:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7587e3fa8cab_B191_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B191" then
    IO.FS.withFile "B191_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "TENSOR_CHARTS_BEGIN"

-- The native-to-model charts are the actual chosen spin and fundamental
-- charts used by the B160 tensor-bundle smoothness proof.
private theorem plus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (plusChart a).baseSet) (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (plusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := plusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativePlus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem minus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (minusChart a).baseSet) (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (minusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := minusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativeMinus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))


private theorem fundamental_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (q : S4) → E.Fiber q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hpoint : (⟨p, σ p⟩ : TotalSpace ASDSectors.SU2Model E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))


private theorem plus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (s : NativePlus p) (t : E.Fiber p) :
    ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((plusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    plus_equiv_tmul E a b p hp s t

private theorem minus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (s : NativeMinus p) (t : E.Fiber p) :
    ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((minusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    minus_equiv_tmul E a b p hp s t


private theorem plus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(plus_base_open E a b).mem_nhds hp] with q hq
  rw [plus_tensor_coordinate_tmul E a b q hq]
  rw [(plusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

private theorem minus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(minus_base_open E a b).mem_nhds hp] with q hq
  rw [minus_tensor_coordinate_tmul E a b q hq]
  rw [(minusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]



set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := plus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  let B := (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    simpa [B] using ((B.contDiff.contMDiff.contMDiffAt.comp p hf).clm_apply hg)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [plus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := minus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  let B := (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    simpa [B] using ((B.contDiff.contMDiff.contMDiffAt.comp p hf).clm_apply hg)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [minus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq

run_cmd recordBoundary "COMPLEX_SMUL_BEGIN"

set_option backward.isDefEq.respectTransparency true in
private theorem smooth_complex_smul_section
    {W : S4 → Type*} [∀ q, AddCommMonoid (W q)] [∀ q, Module ℂ (W q)]
    [∀ q, TopologicalSpace (W q)] [TopologicalSpace (Bundle.TotalSpace TensorModel W)]
    [FiberBundle TensorModel W] [VectorBundle ℂ TensorModel W]
    (f : S4 → ℂ) (s : (q : S4) → W q)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q ((f • s) q)) := by
  intro q
  let e := trivializationAt TensorModel W q
  let coord (t : (x : S4) → W x) (x : S4) : TensorModel :=
    (e (Bundle.TotalSpace.mk' TensorModel x (t x))).2
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel W q
  have hsCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ (coord s) q :=
    (Bundle.contMDiffAt_section (IB := 𝓡 4) (F := TensorModel) (s := s) q).mp (hs q)
  have hPair : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × TensorModel) ∞ (fun x => (f x, coord s x)) q :=
    hf.contMDiffAt.prodMk_space hsCoord
  have hMul : ContMDiffAt 𝓘(ℝ, ℂ × TensorModel) 𝓘(ℝ, TensorModel) ∞
      (fun v : ℂ × TensorModel => v.1 • v.2) (f q, coord s q) :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := TensorModel)).contMDiff.contMDiffAt
  have hProduct : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ (fun x => f x • coord s x) q :=
    hMul.comp q hPair
  letI : e.IsLinear ℂ := inferInstanceAs ((trivializationAt TensorModel W q).IsLinear ℂ)
  have hEq : coord (f • s) =ᶠ[𝓝 q] (fun x => f x • coord s x) := by
    filter_upwards [e.open_baseSet.mem_nhds he] with x hx
    exact (e.linear ℂ hx).2 (f x) (s x)
  exact (Bundle.contMDiffAt_section (IB := 𝓡 4) (F := TensorModel) (s := f • s) q).mpr
    (hProduct.congr_of_eventuallyEq hEq)

run_cmd recordBoundary "PLUS_INPUT_BEGIN"

theorem twistedPlusDifferentialCurvature_eq_of_section_value :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) →
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) →
∀ (σ τ : (q : S4) → TwistedPlus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
∀ (p : S4), σ p = τ p →
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let R := fun (s : (q : S4) → TwistedPlus E q) =>
  D (fun q : S4 => D s q (Y q)) p (X p) -
  D (fun q : S4 => D s q (X q)) p (Y p) -
  D s p (VectorField.mlieBracket (𝓡 4) X Y p);
R σ = R τ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  dsimp only
  intro hA hC X Y hX hY σ τ hσ hτ p hp
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let Smooth (s : (q : S4) → TwistedPlus E q) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))
  let dir (V : (q : S4) → TangentSpace (𝓡 4) q)
      (s : (q : S4) → TwistedPlus E q) : (q : S4) → TwistedPlus E q :=
    fun q => D s q (V q)
  let bracket := VectorField.mlieBracket (𝓡 4) X Y p
  let R (s : (q : S4) → TwistedPlus E q) :=
    dir X (dir Y s) p - dir Y (dir X s) p - D s p bracket
  have hDiff (s : (q : S4) → TwistedPlus E q) (hs : Smooth s) (q : S4) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun x : S4 => Bundle.TotalSpace.mk' TensorModel x (s x)) q :=
    ContMDiff.mdifferentiableAt hs (by simp)
  have hDir (V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4)))
      (s : (q : S4) → TwistedPlus E q) (hs : Smooth s) : Smooth (dir V s) := by
    have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q)) Set.univ := by
      simpa using ContMDiff.contMDiffOn (s := Set.univ) hs
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hC s hsOn)
    exact hJet.clm_bundle_apply hV
  have hConnectionGerm (s t : (q : S4) → TwistedPlus E q)
      (hs : Smooth s) (ht : Smooth t) {q : S4} (h : ∀ᶠ x in 𝓝 q, s x = t x) :
      D s q = D t q :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hDiff s hs q) (hDiff t ht q) Filter.univ_mem h
  have hGerm (s t : (q : S4) → TwistedPlus E q)
      (hs : Smooth s) (ht : Smooth t) (h : ∀ᶠ q in 𝓝 p, s q = t q) :
      R s = R t := by
    have hNearby : ∀ᶠ q in 𝓝 p, D s q = D t q := by
      filter_upwards [h.eventually_nhds] with q hq
      exact hConnectionGerm s t hs ht hq
    have hDirectional (V : (q : S4) → TangentSpace (𝓡 4) q) :
        ∀ᶠ q in 𝓝 p, dir V s q = dir V t q := by
      filter_upwards [hNearby] with q hq
      exact congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] TwistedPlus E q => L (V q)) hq
    have hx : D (dir Y s) p = D (dir Y t) p :=
      hConnectionGerm _ _ (hDir Y hY s hs) (hDir Y hY t ht) (hDirectional Y)
    have hy : D (dir X s) p = D (dir X t) p :=
      hConnectionGerm _ _ (hDir X hX s hs) (hDir X hX t ht) (hDirectional X)
    have hb : D s p = D t p := hConnectionGerm s t hs ht h
    change D (dir Y s) p (X p) - D (dir X s) p (Y p) - D s p bracket =
      D (dir Y t) p (X p) - D (dir X t) p (Y p) - D t p bracket
    rw [hx, hy, hb]
  have hOne : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => (1 : ℂ)) := contMDiff_const
  have hAdd (s t : (q : S4) → TwistedPlus E q) (hs : Smooth s) (ht : Smooth t) :
      R (s + t) = R s + R t :=
    (twistedPlusDifferentialCurvature_section_linear E A hA hC X Y hX hY
      s t hs ht (fun _ => 1) hOne p).1
  have hScale (f : S4 → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
      (s : (q : S4) → TwistedPlus E q) (hs : Smooth s) :
      R (f • s) = f p • R s :=
    (twistedPlusDifferentialCurvature_section_linear E A hA hC X Y hX hY s s hs hs f hf p).2
  obtain ⟨s, t, hs, ht, hExpansion⟩ := twistedPlusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hfGerm, hfAt⟩ := hExpansion σ hσ
  obtain ⟨g, hg, hgGerm, hgAt⟩ := hExpansion τ hτ
  have hCoefficient (ij : Fin 2 × Fin 2) : f ij p = g ij p := by
    rw [hfAt ij, hgAt ij, hp]
  let frame (ij : Fin 2 × Fin 2) (q : S4) : TwistedPlus E q :=
    s ij.1 q ⊗ₜ[ℂ] t ij.2 q
  have hFrame (ij : Fin 2 × Fin 2) : Smooth (frame ij) := by
    intro q
    exact plus_tensor_section_smooth_at E q q q (plus_base_cover E q)
      (s ij.1) (t ij.2) (hs ij.1).contMDiffAt (ht ij.2).contMDiffAt
  let fTerm (ij : Fin 2 × Fin 2) := f ij • frame ij
  let gTerm (ij : Fin 2 × Fin 2) := g ij • frame ij
  have hfTerm (ij : Fin 2 × Fin 2) : Smooth (fTerm ij) :=
    smooth_complex_smul_section (f ij) (frame ij) (hf ij) (hFrame ij)
  have hgTerm (ij : Fin 2 × Fin 2) : Smooth (gTerm ij) :=
    smooth_complex_smul_section (g ij) (frame ij) (hg ij) (hFrame ij)
  have hTerm (ij : Fin 2 × Fin 2) : R (fTerm ij) = R (gTerm ij) :=
    (hScale (f ij) (hf ij) (frame ij) (hFrame ij)).trans
      ((congrArg (fun c : ℂ => c • R (frame ij)) (hCoefficient ij)).trans
        (hScale (g ij) (hg ij) (frame ij) (hFrame ij)).symm)
  let sumSection (k : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q)
      (I : Finset (Fin 2 × Fin 2)) (q : S4) := ∑ ij ∈ I, k ij q
  have hSumSmooth (k : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q)
      (hk : ∀ ij, Smooth (k ij)) (I : Finset (Fin 2 × Fin 2)) : Smooth (sumSection k I) :=
    ContMDiff.sum_section (s := I) (fun ij _ => hk ij)
  have hInsert (k : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q)
      (ij : Fin 2 × Fin 2) (I : Finset (Fin 2 × Fin 2)) (hi : ij ∉ I) :
      sumSection k (insert ij I) = k ij + sumSection k I := by
    funext q
    exact Finset.sum_insert hi
  have hSums (I : Finset (Fin 2 × Fin 2)) : R (sumSection fTerm I) = R (sumSection gTerm I) := by
    induction I using Finset.induction_on with
    | empty => simp only [sumSection, Finset.sum_empty]
    | @insert ij I hi ih =>
      rw [hInsert fTerm ij I hi, hInsert gTerm ij I hi]
      rw [hAdd _ _ (hfTerm ij) (hSumSmooth fTerm hfTerm I),
        hAdd _ _ (hgTerm ij) (hSumSmooth gTerm hgTerm I), hTerm ij, ih]
  change R σ = R τ
  exact (hGerm σ (sumSection fTerm Finset.univ) hσ (hSumSmooth fTerm hfTerm Finset.univ) hfGerm).trans
    ((hSums Finset.univ).trans
      (hGerm τ (sumSection gTerm Finset.univ) hτ (hSumSmooth gTerm hgTerm Finset.univ) hgGerm).symm)

run_cmd recordBoundary "MINUS_INPUT_BEGIN"

theorem twistedMinusDifferentialCurvature_eq_of_section_value :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) →
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) →
∀ (σ τ : (q : S4) → TwistedMinus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
∀ (p : S4), σ p = τ p →
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let R := fun (s : (q : S4) → TwistedMinus E q) =>
  D (fun q : S4 => D s q (Y q)) p (X p) -
  D (fun q : S4 => D s q (X q)) p (Y p) -
  D s p (VectorField.mlieBracket (𝓡 4) X Y p);
R σ = R τ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  dsimp only
  intro hA hC X Y hX hY σ τ hσ hτ p hp
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let Smooth (s : (q : S4) → TwistedMinus E q) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))
  let dir (V : (q : S4) → TangentSpace (𝓡 4) q)
      (s : (q : S4) → TwistedMinus E q) : (q : S4) → TwistedMinus E q :=
    fun q => D s q (V q)
  let bracket := VectorField.mlieBracket (𝓡 4) X Y p
  let R (s : (q : S4) → TwistedMinus E q) :=
    dir X (dir Y s) p - dir Y (dir X s) p - D s p bracket
  have hDiff (s : (q : S4) → TwistedMinus E q) (hs : Smooth s) (q : S4) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun x : S4 => Bundle.TotalSpace.mk' TensorModel x (s x)) q :=
    ContMDiff.mdifferentiableAt hs (by simp)
  have hDir (V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4)))
      (s : (q : S4) → TwistedMinus E q) (hs : Smooth s) : Smooth (dir V s) := by
    have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q)) Set.univ := by
      simpa using ContMDiff.contMDiffOn (s := Set.univ) hs
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2 E A hA hC s hsOn)
    exact hJet.clm_bundle_apply hV
  have hConnectionGerm (s t : (q : S4) → TwistedMinus E q)
      (hs : Smooth s) (ht : Smooth t) {q : S4} (h : ∀ᶠ x in 𝓝 q, s x = t x) :
      D s q = D t q :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hDiff s hs q) (hDiff t ht q) Filter.univ_mem h
  have hGerm (s t : (q : S4) → TwistedMinus E q)
      (hs : Smooth s) (ht : Smooth t) (h : ∀ᶠ q in 𝓝 p, s q = t q) :
      R s = R t := by
    have hNearby : ∀ᶠ q in 𝓝 p, D s q = D t q := by
      filter_upwards [h.eventually_nhds] with q hq
      exact hConnectionGerm s t hs ht hq
    have hDirectional (V : (q : S4) → TangentSpace (𝓡 4) q) :
        ∀ᶠ q in 𝓝 p, dir V s q = dir V t q := by
      filter_upwards [hNearby] with q hq
      exact congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] TwistedMinus E q => L (V q)) hq
    have hx : D (dir Y s) p = D (dir Y t) p :=
      hConnectionGerm _ _ (hDir Y hY s hs) (hDir Y hY t ht) (hDirectional Y)
    have hy : D (dir X s) p = D (dir X t) p :=
      hConnectionGerm _ _ (hDir X hX s hs) (hDir X hX t ht) (hDirectional X)
    have hb : D s p = D t p := hConnectionGerm s t hs ht h
    change D (dir Y s) p (X p) - D (dir X s) p (Y p) - D s p bracket =
      D (dir Y t) p (X p) - D (dir X t) p (Y p) - D t p bracket
    rw [hx, hy, hb]
  have hOne : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => (1 : ℂ)) := contMDiff_const
  have hAdd (s t : (q : S4) → TwistedMinus E q) (hs : Smooth s) (ht : Smooth t) :
      R (s + t) = R s + R t :=
    (twistedMinusDifferentialCurvature_section_linear E A hA hC X Y hX hY
      s t hs ht (fun _ => 1) hOne p).1
  have hScale (f : S4 → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
      (s : (q : S4) → TwistedMinus E q) (hs : Smooth s) :
      R (f • s) = f p • R s :=
    (twistedMinusDifferentialCurvature_section_linear E A hA hC X Y hX hY s s hs hs f hf p).2
  obtain ⟨s, t, hs, ht, hExpansion⟩ := twistedMinusSmoothTensorFrameGerm E p
  obtain ⟨f, hf, hfGerm, hfAt⟩ := hExpansion σ hσ
  obtain ⟨g, hg, hgGerm, hgAt⟩ := hExpansion τ hτ
  have hCoefficient (ij : Fin 2 × Fin 2) : f ij p = g ij p := by
    rw [hfAt ij, hgAt ij, hp]
  let frame (ij : Fin 2 × Fin 2) (q : S4) : TwistedMinus E q :=
    s ij.1 q ⊗ₜ[ℂ] t ij.2 q
  have hFrame (ij : Fin 2 × Fin 2) : Smooth (frame ij) := by
    intro q
    exact minus_tensor_section_smooth_at E q q q (minus_base_cover E q)
      (s ij.1) (t ij.2) (hs ij.1).contMDiffAt (ht ij.2).contMDiffAt
  let fTerm (ij : Fin 2 × Fin 2) := f ij • frame ij
  let gTerm (ij : Fin 2 × Fin 2) := g ij • frame ij
  have hfTerm (ij : Fin 2 × Fin 2) : Smooth (fTerm ij) :=
    smooth_complex_smul_section (f ij) (frame ij) (hf ij) (hFrame ij)
  have hgTerm (ij : Fin 2 × Fin 2) : Smooth (gTerm ij) :=
    smooth_complex_smul_section (g ij) (frame ij) (hg ij) (hFrame ij)
  have hTerm (ij : Fin 2 × Fin 2) : R (fTerm ij) = R (gTerm ij) :=
    (hScale (f ij) (hf ij) (frame ij) (hFrame ij)).trans
      ((congrArg (fun c : ℂ => c • R (frame ij)) (hCoefficient ij)).trans
        (hScale (g ij) (hg ij) (frame ij) (hFrame ij)).symm)
  let sumSection (k : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q)
      (I : Finset (Fin 2 × Fin 2)) (q : S4) := ∑ ij ∈ I, k ij q
  have hSumSmooth (k : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q)
      (hk : ∀ ij, Smooth (k ij)) (I : Finset (Fin 2 × Fin 2)) : Smooth (sumSection k I) :=
    ContMDiff.sum_section (s := I) (fun ij _ => hk ij)
  have hInsert (k : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q)
      (ij : Fin 2 × Fin 2) (I : Finset (Fin 2 × Fin 2)) (hi : ij ∉ I) :
      sumSection k (insert ij I) = k ij + sumSection k I := by
    funext q
    exact Finset.sum_insert hi
  have hSums (I : Finset (Fin 2 × Fin 2)) : R (sumSection fTerm I) = R (sumSection gTerm I) := by
    induction I using Finset.induction_on with
    | empty => simp only [sumSection, Finset.sum_empty]
    | @insert ij I hi ih =>
      rw [hInsert fTerm ij I hi, hInsert gTerm ij I hi]
      rw [hAdd _ _ (hfTerm ij) (hSumSmooth fTerm hfTerm I),
        hAdd _ _ (hgTerm ij) (hSumSmooth gTerm hgTerm I), hTerm ij, ih]
  change R σ = R τ
  exact (hGerm σ (sumSection fTerm Finset.univ) hσ (hSumSmooth fTerm hfTerm Finset.univ) hfGerm).trans
    ((hSums Finset.univ).trans
      (hGerm τ (sumSection gTerm Finset.univ) hτ (hSumSmooth gTerm hgTerm Finset.univ) hgGerm).symm)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedDifferentialCurvatureFiberDependence

-- Restore the same fiber dictionaries for the appended whole-type checks.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
