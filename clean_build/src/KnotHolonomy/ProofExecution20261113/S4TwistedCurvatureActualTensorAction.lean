import KnotHolonomy.ProofExecution20261113.S4TwistedDecomposableCurvature
import KnotHolonomy.ProofExecution20261113.S4TwistedDifferentialCurvatureFiberDependence
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantCurvature
import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

namespace KnotHolonomy.ProofExecution20261113.S4TwistedCurvatureActualTensorAction

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric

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
  let message := s!"B196:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d96ce9342e75_B196_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B196" then
    IO.FS.withFile "B196_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "TENSOR_SMOOTHNESS_BEGIN"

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
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dite_eq_left hp] using
    plus_equiv_tmul E a b p hp s t

private theorem minus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (s : NativeMinus p) (t : E.Fiber p) :
    ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((minusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dite_eq_left hp] using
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

private theorem tensor_action_on_factors {U V U' V' : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid U'] [AddCommMonoid V']
    [Module ℂ U] [Module ℂ V] [Module ℂ U'] [Module ℂ V']
    (i : U →ₗ[ℂ] U') (j : V →ₗ[ℂ] V') (spin : U' →ₗ[ℂ] U') (gauge : V' →ₗ[ℂ] V')
    (s Rs : U) (t Rt : V) (hs : i Rs = spin (i s)) (ht : j Rt = gauge (j t)) :
    TensorProduct.map i j ((Rs ⊗ₜ[ℂ] t) + (s ⊗ₜ[ℂ] Rt)) =
      ((TensorProduct.map spin LinearMap.id + TensorProduct.map LinearMap.id gauge) :
        (U' ⊗[ℂ] V') →ₗ[ℂ] (U' ⊗[ℂ] V')) (TensorProduct.map i j (s ⊗ₜ[ℂ] t)) := by
  simp only [map_add, TensorProduct.map_tmul, LinearMap.add_apply, LinearMap.id_apply, hs, ht]

run_cmd recordBoundary "PLUS_ACTUAL_ACTION_BEGIN"

theorem twistedPlusCurvature_actual_tensor_action :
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
∀ (X Y : S4NativeGlobalCurvature.SmoothField)
  (σ : (q : S4) → TwistedPlus E q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)))
  (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let bracket := _root_.VectorField.mlieBracket (𝓡 4)
  (fun q : S4 => X q) (fun q : S4 => Y q) p;
let R := D (fun q : S4 => D σ q (Y q)) p (X p) -
  D (fun q : S4 => D σ q (X q)) p (Y p) - D σ p bracket;
let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
let embed : TwistedPlus E p →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ;
let γX := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
let γY := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (Y q);
let F := mvfderiv (𝓡 4) γY p (X p) - mvfderiv (𝓡 4) γX p (Y p) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p bracket +
  γX p * γY p - γY p * γX p;
let spin : H4 →ₗ[ℂ] H4 := Matrix.toEuclideanLin
  (S4ChiralCurvatureSelector.finiteCurvature p (X p) (Y p));
let gauge := (S4NativeSpinBundles.matrixActionComplex F).toLinearMap;
embed R =
  ((TensorProduct.map spin LinearMap.id + TensorProduct.map LinearMap.id gauge) :
    (H4 ⊗[ℂ] ASDSectors.SU2Model) →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model)) (embed (σ p)) := by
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
  intro hA hC X Y σ hσ a p hp
  let x : (q : S4) → TangentSpace (𝓡 4) q := fun q => X q
  let y : (q : S4) → TangentSpace (𝓡 4) q := fun q => Y q
  have hx : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => (⟨q, x q⟩ : TangentBundle (𝓡 4) S4)) := X.contMDiff
  have hy : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => (⟨q, y q⟩ : TangentBundle (𝓡 4) S4)) := Y.contMDiff
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let S := S4NativeSpinCovariantDerivative.spinConnectionPlus
  let bracket := _root_.VectorField.mlieBracket (𝓡 4) x y p
  let R (s : (q : S4) → TwistedPlus E q) :=
    D (fun q : S4 => D s q (y q)) p (x p) -
      D (fun q : S4 => D s q (x q)) p (y p) - D s p bracket
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap
  let incl := (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype
  let embed : TwistedPlus E p →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map incl φ
  let γX := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (x q)
  let γY := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (y q)
  let F := mvfderiv (𝓡 4) γY p (x p) - mvfderiv (𝓡 4) γX p (y p) -
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p bracket +
    γX p * γY p - γY p * γX p
  let spin : H4 →ₗ[ℂ] H4 := Matrix.toEuclideanLin
    (S4ChiralCurvatureSelector.finiteCurvature p (x p) (y p))
  let gauge := (S4NativeSpinBundles.matrixActionComplex F).toLinearMap
  let action : (H4 ⊗[ℂ] ASDSectors.SU2Model) →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map spin LinearMap.id + TensorProduct.map LinearMap.id gauge
  let Smooth (s : (q : S4) → TwistedPlus E q) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))
  have hOne : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => (1 : ℂ)) := contMDiff_const
  have hAdd (s t : (q : S4) → TwistedPlus E q) (hs : Smooth s) (ht : Smooth t) :
      R (s + t) = R s + R t :=
    (S4TwistedDifferentialCurvatureLinearity.twistedPlusDifferentialCurvature_section_linear
      E A hA hC x y hx hy s t hs ht (fun _ => 1) hOne p).1
  have hScale (c : ℂ) (s : (q : S4) → TwistedPlus E q) (hs : Smooth s) :
      R (fun q => c • s q) = c • R s :=
    (S4TwistedDifferentialCurvatureLinearity.twistedPlusDifferentialCurvature_section_linear
      E A hA hC x y hx hy s s hs hs (fun _ => c) contMDiff_const p).2
  obtain ⟨s, t, hs, ht, hExpansion⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedPlusSmoothTensorFrameGerm E p
  obtain ⟨coefficients, _, hGerm, hAt⟩ := hExpansion σ hσ
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let coefficient (ij : Fin 2 × Fin 2) : ℂ :=
    b.coord ij (plusEquiv E p p p (plus_base_cover E p) (σ p))
  have hCoefficient (ij : Fin 2 × Fin 2) : coefficients ij p = coefficient ij := hAt ij
  let frame (ij : Fin 2 × Fin 2) (q : S4) : TwistedPlus E q :=
    s ij.1 q ⊗ₜ[ℂ] t ij.2 q
  have hFrame (ij : Fin 2 × Fin 2) : Smooth (frame ij) := by
    intro q
    exact plus_tensor_section_smooth_at E q q q (plus_base_cover E q)
      (s ij.1) (t ij.2) (hs ij.1).contMDiffAt (ht ij.2).contMDiffAt
  have hFrameAction (ij : Fin 2 × Fin 2) :
      embed (R (frame ij)) = action (embed (frame ij p)) := by
    let sj := s ij.1
    let tj := t ij.2
    let Rs := S (fun q : S4 => S sj q (y q)) p (x p) -
      S (fun q : S4 => S sj q (x q)) p (y p) - S sj p bracket
    let Rt := A (fun q : S4 => A tj q (y q)) p (x p) -
      A (fun q : S4 => A tj q (x q)) p (y p) - A tj p bracket
    have hSplit : R (frame ij) = (Rs ⊗ₜ[ℂ] tj p) + (sj p ⊗ₜ[ℂ] Rt) :=
      S4TwistedDecomposableCurvature.twistedPlusCurvature_actual_decomposable E A hA hC
        x y hx hy sj tj (hs ij.1) (ht ij.2) p
    let spinSection : S4NativeGlobalCurvature.SecPlus := ⟨sj, hs ij.1⟩
    have hSpin : incl Rs = spin (incl (sj p)) :=
      S4NativeSpinCovariantCurvature.spinConnectionPlusCurvature_finite X Y spinSection p
    have hGauge : φ Rt = gauge (φ (tj p)) :=
      S4FundamentalGaugeCoordinateCurvature.fundamental_gauge_cartan_coordinate
        E A hA hC a p hp X Y tj (ht ij.2)
    rw [hSplit]
    exact tensor_action_on_factors incl φ spin gauge (sj p) Rs (tj p) Rt hSpin hGauge
  let term (ij : Fin 2 × Fin 2) (q : S4) : TwistedPlus E q := coefficient ij • frame ij q
  have hTerm (ij : Fin 2 × Fin 2) : Smooth (term ij) :=
    smooth_complex_smul_section (fun _ => coefficient ij) (frame ij) contMDiff_const (hFrame ij)
  have hTermAction (ij : Fin 2 × Fin 2) :
      embed (R (term ij)) = action (embed (term ij p)) := by
    change embed (R (fun q => coefficient ij • frame ij q)) =
      action (embed (coefficient ij • frame ij p))
    rw [hScale _ _ (hFrame ij)]
    simp only [map_smul, hFrameAction ij]
  have hZero : R (fun q : S4 => (0 : TwistedPlus E q)) = 0 := by
    simpa only [zero_smul] using hScale (0 : ℂ) (frame (0, 0)) (hFrame (0, 0))
  let sumSection (I : Finset (Fin 2 × Fin 2)) (q : S4) := ∑ ij ∈ I, term ij q
  have hSumSmooth (I : Finset (Fin 2 × Fin 2)) : Smooth (sumSection I) :=
    ContMDiff.sum_section (s := I) (fun ij _ => hTerm ij)
  have hInsert (ij : Fin 2 × Fin 2) (I : Finset (Fin 2 × Fin 2)) (hi : ij ∉ I) :
      sumSection (insert ij I) = term ij + sumSection I := by
    funext q
    exact Finset.sum_insert hi
  have hSumAction (I : Finset (Fin 2 × Fin 2)) :
      embed (R (sumSection I)) = action (embed (sumSection I p)) := by
    induction I using Finset.induction_on with
    | empty => simp only [sumSection, Finset.sum_empty, hZero, map_zero]
    | @insert ij I hi ih =>
      rw [hInsert ij I hi, hAdd _ _ (hTerm ij) (hSumSmooth I)]
      simp only [Pi.add_apply, map_add]
      rw [hTermAction ij, ih]
  have hpExpansion : σ p = ∑ ij : Fin 2 × Fin 2, coefficients ij p • frame ij p := by
    have hAtPoint : p ∈ {q : S4 | σ q = ∑ ij : Fin 2 × Fin 2, coefficients ij q • frame ij q} :=
      mem_of_mem_nhds hGerm
    exact hAtPoint
  have hPoint : σ p = sumSection Finset.univ p := by
    simpa only [sumSection, term, hCoefficient] using hpExpansion
  have hCurvature : R σ = R (sumSection Finset.univ) :=
    S4TwistedDifferentialCurvatureFiberDependence.twistedPlusDifferentialCurvature_eq_of_section_value
      E A hA hC x y hx hy σ (sumSection Finset.univ) hσ (hSumSmooth Finset.univ) p hPoint
  change embed (R σ) = action (embed (σ p))
  rw [hCurvature, hPoint]
  exact hSumAction Finset.univ

run_cmd recordBoundary "MINUS_ACTUAL_ACTION_BEGIN"

theorem twistedMinusCurvature_actual_tensor_action :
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
∀ (X Y : S4NativeGlobalCurvature.SmoothField)
  (σ : (q : S4) → TwistedMinus E q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)))
  (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let bracket := _root_.VectorField.mlieBracket (𝓡 4)
  (fun q : S4 => X q) (fun q : S4 => Y q) p;
let R := D (fun q : S4 => D σ q (Y q)) p (X p) -
  D (fun q : S4 => D σ q (X q)) p (Y p) - D σ p bracket;
let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
let embed : TwistedMinus E p →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ;
let γX := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
let γY := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (Y q);
let F := mvfderiv (𝓡 4) γY p (X p) - mvfderiv (𝓡 4) γX p (Y p) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p bracket +
  γX p * γY p - γY p * γX p;
let spin : H4 →ₗ[ℂ] H4 := Matrix.toEuclideanLin
  (S4ChiralCurvatureSelector.finiteCurvature p (X p) (Y p));
let gauge := (S4NativeSpinBundles.matrixActionComplex F).toLinearMap;
embed R =
  ((TensorProduct.map spin LinearMap.id + TensorProduct.map LinearMap.id gauge) :
    (H4 ⊗[ℂ] ASDSectors.SU2Model) →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model)) (embed (σ p)) := by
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
  intro hA hC X Y σ hσ a p hp
  let x : (q : S4) → TangentSpace (𝓡 4) q := fun q => X q
  let y : (q : S4) → TangentSpace (𝓡 4) q := fun q => Y q
  have hx : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => (⟨q, x q⟩ : TangentBundle (𝓡 4) S4)) := X.contMDiff
  have hy : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => (⟨q, y q⟩ : TangentBundle (𝓡 4) S4)) := Y.contMDiff
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let S := S4NativeSpinCovariantDerivative.spinConnectionMinus
  let bracket := _root_.VectorField.mlieBracket (𝓡 4) x y p
  let R (s : (q : S4) → TwistedMinus E q) :=
    D (fun q : S4 => D s q (y q)) p (x p) -
      D (fun q : S4 => D s q (x q)) p (y p) - D s p bracket
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap
  let incl := (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype
  let embed : TwistedMinus E p →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map incl φ
  let γX := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (x q)
  let γY := fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (y q)
  let F := mvfderiv (𝓡 4) γY p (x p) - mvfderiv (𝓡 4) γX p (y p) -
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p bracket +
    γX p * γY p - γY p * γX p
  let spin : H4 →ₗ[ℂ] H4 := Matrix.toEuclideanLin
    (S4ChiralCurvatureSelector.finiteCurvature p (x p) (y p))
  let gauge := (S4NativeSpinBundles.matrixActionComplex F).toLinearMap
  let action : (H4 ⊗[ℂ] ASDSectors.SU2Model) →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map spin LinearMap.id + TensorProduct.map LinearMap.id gauge
  let Smooth (s : (q : S4) → TwistedMinus E q) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))
  have hOne : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => (1 : ℂ)) := contMDiff_const
  have hAdd (s t : (q : S4) → TwistedMinus E q) (hs : Smooth s) (ht : Smooth t) :
      R (s + t) = R s + R t :=
    (S4TwistedDifferentialCurvatureLinearity.twistedMinusDifferentialCurvature_section_linear
      E A hA hC x y hx hy s t hs ht (fun _ => 1) hOne p).1
  have hScale (c : ℂ) (s : (q : S4) → TwistedMinus E q) (hs : Smooth s) :
      R (fun q => c • s q) = c • R s :=
    (S4TwistedDifferentialCurvatureLinearity.twistedMinusDifferentialCurvature_section_linear
      E A hA hC x y hx hy s s hs hs (fun _ => c) contMDiff_const p).2
  obtain ⟨s, t, hs, ht, hExpansion⟩ :=
    S4TwistedSmoothTensorFrameGerm.twistedMinusSmoothTensorFrameGerm E p
  obtain ⟨coefficients, _, hGerm, hAt⟩ := hExpansion σ hσ
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let coefficient (ij : Fin 2 × Fin 2) : ℂ :=
    b.coord ij (minusEquiv E p p p (minus_base_cover E p) (σ p))
  have hCoefficient (ij : Fin 2 × Fin 2) : coefficients ij p = coefficient ij := hAt ij
  let frame (ij : Fin 2 × Fin 2) (q : S4) : TwistedMinus E q :=
    s ij.1 q ⊗ₜ[ℂ] t ij.2 q
  have hFrame (ij : Fin 2 × Fin 2) : Smooth (frame ij) := by
    intro q
    exact minus_tensor_section_smooth_at E q q q (minus_base_cover E q)
      (s ij.1) (t ij.2) (hs ij.1).contMDiffAt (ht ij.2).contMDiffAt
  have hFrameAction (ij : Fin 2 × Fin 2) :
      embed (R (frame ij)) = action (embed (frame ij p)) := by
    let sj := s ij.1
    let tj := t ij.2
    let Rs := S (fun q : S4 => S sj q (y q)) p (x p) -
      S (fun q : S4 => S sj q (x q)) p (y p) - S sj p bracket
    let Rt := A (fun q : S4 => A tj q (y q)) p (x p) -
      A (fun q : S4 => A tj q (x q)) p (y p) - A tj p bracket
    have hSplit : R (frame ij) = (Rs ⊗ₜ[ℂ] tj p) + (sj p ⊗ₜ[ℂ] Rt) :=
      S4TwistedDecomposableCurvature.twistedMinusCurvature_actual_decomposable E A hA hC
        x y hx hy sj tj (hs ij.1) (ht ij.2) p
    let spinSection : S4NativeGlobalCurvature.SecMinus := ⟨sj, hs ij.1⟩
    have hSpin : incl Rs = spin (incl (sj p)) :=
      S4NativeSpinCovariantCurvature.spinConnectionMinusCurvature_finite X Y spinSection p
    have hGauge : φ Rt = gauge (φ (tj p)) :=
      S4FundamentalGaugeCoordinateCurvature.fundamental_gauge_cartan_coordinate
        E A hA hC a p hp X Y tj (ht ij.2)
    rw [hSplit]
    exact tensor_action_on_factors incl φ spin gauge (sj p) Rs (tj p) Rt hSpin hGauge
  let term (ij : Fin 2 × Fin 2) (q : S4) : TwistedMinus E q := coefficient ij • frame ij q
  have hTerm (ij : Fin 2 × Fin 2) : Smooth (term ij) :=
    smooth_complex_smul_section (fun _ => coefficient ij) (frame ij) contMDiff_const (hFrame ij)
  have hTermAction (ij : Fin 2 × Fin 2) :
      embed (R (term ij)) = action (embed (term ij p)) := by
    change embed (R (fun q => coefficient ij • frame ij q)) =
      action (embed (coefficient ij • frame ij p))
    rw [hScale _ _ (hFrame ij)]
    simp only [map_smul, hFrameAction ij]
  have hZero : R (fun q : S4 => (0 : TwistedMinus E q)) = 0 := by
    simpa only [zero_smul] using hScale (0 : ℂ) (frame (0, 0)) (hFrame (0, 0))
  let sumSection (I : Finset (Fin 2 × Fin 2)) (q : S4) := ∑ ij ∈ I, term ij q
  have hSumSmooth (I : Finset (Fin 2 × Fin 2)) : Smooth (sumSection I) :=
    ContMDiff.sum_section (s := I) (fun ij _ => hTerm ij)
  have hInsert (ij : Fin 2 × Fin 2) (I : Finset (Fin 2 × Fin 2)) (hi : ij ∉ I) :
      sumSection (insert ij I) = term ij + sumSection I := by
    funext q
    exact Finset.sum_insert hi
  have hSumAction (I : Finset (Fin 2 × Fin 2)) :
      embed (R (sumSection I)) = action (embed (sumSection I p)) := by
    induction I using Finset.induction_on with
    | empty => simp only [sumSection, Finset.sum_empty, hZero, map_zero]
    | @insert ij I hi ih =>
      rw [hInsert ij I hi, hAdd _ _ (hTerm ij) (hSumSmooth I)]
      simp only [Pi.add_apply, map_add]
      rw [hTermAction ij, ih]
  have hpExpansion : σ p = ∑ ij : Fin 2 × Fin 2, coefficients ij p • frame ij p := by
    have hAtPoint : p ∈ {q : S4 | σ q = ∑ ij : Fin 2 × Fin 2, coefficients ij q • frame ij q} :=
      mem_of_mem_nhds hGerm
    exact hAtPoint
  have hPoint : σ p = sumSection Finset.univ p := by
    simpa only [sumSection, term, hCoefficient] using hpExpansion
  have hCurvature : R σ = R (sumSection Finset.univ) :=
    S4TwistedDifferentialCurvatureFiberDependence.twistedMinusDifferentialCurvature_eq_of_section_value
      E A hA hC x y hx hy σ (sumSection Finset.univ) hσ (hSumSmooth Finset.univ) p hPoint
  change embed (R σ) = action (embed (σ p))
  rw [hCurvature, hPoint]
  exact hSumAction Finset.univ

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedCurvatureActualTensorAction

-- Keep these exact fiber dictionaries available to the appended whole-type checks.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
