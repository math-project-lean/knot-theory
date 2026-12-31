import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import Mathlib.Geometry.Manifold.VectorField.LieBracket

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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B188:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_14a01d78f1c3_B188_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B188" then
    IO.FS.withFile "B188_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDecomposableCurvature

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedCovariantDerivative S4StereographicMetric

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

-- The two mixed products appear once in each order of differentiation.
private theorem tensor_commutator_algebra
    {L R : Type*} [AddCommGroup L] [AddCommGroup R] [Module ℂ L] [Module ℂ R]
    (s sx sy sxy syx sb : L) (t tx ty txy tyx tb : R) :
    ((sxy ⊗ₜ[ℂ] t + sy ⊗ₜ[ℂ] tx) + (sx ⊗ₜ[ℂ] ty + s ⊗ₜ[ℂ] txy)) -
      ((syx ⊗ₜ[ℂ] t + sx ⊗ₜ[ℂ] ty) + (sy ⊗ₜ[ℂ] tx + s ⊗ₜ[ℂ] tyx)) -
      (sb ⊗ₜ[ℂ] t + s ⊗ₜ[ℂ] tb) =
    ((sxy - syx - sb) ⊗ₜ[ℂ] t) + (s ⊗ₜ[ℂ] (txy - tyx - tb)) := by
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

run_cmd recordBoundary "POINTWISE_ALGEBRA_DONE"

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

run_cmd recordBoundary "TENSOR_SMOOTH_CHARTS_DONE"

private abbrev GaugeLeibniz (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) : Prop :=
    ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p

private abbrev SmoothDirection (Y : (q : S4) → TangentSpace (𝓡 4) q) : Prop :=
  ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4))

private abbrev SmoothGauge (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (t : (q : S4) → E.Fiber q) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q))

private theorem gauge_derivative_smooth
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (Y : (q : S4) → TangentSpace (𝓡 4) q) (hY : SmoothDirection Y)
    (t : (q : S4) → E.Fiber q) (ht : SmoothGauge E t) :
    SmoothGauge E (fun q => A t q (Y q)) := by
  have htOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) Set.univ := by
    simpa using ht.contMDiffOn
  have hHom := contMDiffOn_univ.mp (hA.contMDiff.contMDiff (σ := t) htOn)
  exact hHom.clm_bundle_apply hY

run_cmd recordBoundary "GAUGE_DERIVATIVE_SMOOTH_DONE"

private abbrev SmoothPlus (s : (q : S4) → NativePlus q) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q))

private theorem plus_derivative_smooth
    (Y : (q : S4) → TangentSpace (𝓡 4) q) (hY : SmoothDirection Y)
    (s : (q : S4) → NativePlus q) (hs : SmoothPlus s) :
    SmoothPlus (fun q => S4NativeSpinCovariantDerivative.spinConnectionPlus s q (Y q)) := by
  have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) Set.univ := by
    simpa using hs.contMDiffOn
  have hS := S4NativeSpinCovariantDerivativeSmooth.native_spin_covariant_smooth.1
  have hHom := contMDiffOn_univ.mp (hS.contMDiff.contMDiff (σ := s) hsOn)
  exact hHom.clm_bundle_apply hY

run_cmd recordBoundary "PLUS_SPIN_DERIVATIVE_SMOOTH_DONE"

private theorem plus_product_at
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hC : GaugeLeibniz E A)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : SmoothPlus s) (ht : SmoothGauge E t)
    (p : S4) (v : TangentSpace (𝓡 4) p) :
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    tensorConnectionPlus E A (fun q => s q ⊗ₜ[ℂ] t q) p v =
      (S4NativeSpinCovariantDerivative.spinConnectionPlus s p v ⊗ₜ[ℂ] t p) +
        (s p ⊗ₜ[ℂ] A t p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  exact tensor_connection_actual_decomposable.1 E A hC Set.univ isOpen_univ s t
    hs.contMDiffOn ht.contMDiffOn p (Set.mem_univ p) v

run_cmd recordBoundary "PLUS_SECOND_PRODUCT_BEGIN"

private theorem plus_second_product
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : GaugeLeibniz E A)
    (Y : (q : S4) → TangentSpace (𝓡 4) q) (hY : SmoothDirection Y)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : SmoothPlus s) (ht : SmoothGauge E t)
    (p : S4) (v : TangentSpace (𝓡 4) p) :
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let D := tensorConnectionPlus E A;
    let S := S4NativeSpinCovariantDerivative.spinConnectionPlus;
    let sy := fun q : S4 => S s q (Y q);
    let ty := fun q : S4 => A t q (Y q);
    let σ := fun q : S4 => s q ⊗ₜ[ℂ] t q;
    D (fun q : S4 => D σ q (Y q)) p v =
      ((S sy p v ⊗ₜ[ℂ] t p) + (sy p ⊗ₜ[ℂ] A t p v)) +
        ((S s p v ⊗ₜ[ℂ] ty p) + (s p ⊗ₜ[ℂ] A ty p v)) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let D := tensorConnectionPlus E A
  let S := S4NativeSpinCovariantDerivative.spinConnectionPlus
  let sy : (q : S4) → NativePlus q := fun q => S s q (Y q)
  let ty : (q : S4) → E.Fiber q := fun q => A t q (Y q)
  let σ : (q : S4) → TwistedPlus E q := fun q => s q ⊗ₜ[ℂ] t q
  let σ₁ : (q : S4) → TwistedPlus E q := fun q => sy q ⊗ₜ[ℂ] t q
  let σ₂ : (q : S4) → TwistedPlus E q := fun q => s q ⊗ₜ[ℂ] ty q
  have hsy : SmoothPlus sy := plus_derivative_smooth Y hY s hs
  have hty : SmoothGauge E ty := gauge_derivative_smooth E A hA Y hY t ht
  have hσ₁ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ₁ q)) p :=
    plus_tensor_section_smooth_at E p p p (plus_base_cover E p) sy t
      hsy.contMDiffAt ht.contMDiffAt
  have hσ₂ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ₂ q)) p :=
    plus_tensor_section_smooth_at E p p p (plus_base_cover E p) s ty
      hs.contMDiffAt hty.contMDiffAt
  have hSection : (fun q : S4 => D σ q (Y q)) = σ₁ + σ₂ := by
    funext q
    exact plus_product_at E A hC s t hs ht q (Y q)
  have hAdd : D (σ₁ + σ₂) p = D σ₁ p + D σ₂ p :=
    D.isCovariantDerivativeOnUniv.add (hσ₁.mdifferentiableAt (by simp))
      (hσ₂.mdifferentiableAt (by simp)) (Set.mem_univ p)
  have hFirst := plus_product_at E A hC sy t hsy ht p v
  have hSecond := plus_product_at E A hC s ty hs hty p v
  change D (fun q : S4 => D σ q (Y q)) p v =
    ((S sy p v ⊗ₜ[ℂ] t p) + (sy p ⊗ₜ[ℂ] A t p v)) +
      ((S s p v ⊗ₜ[ℂ] ty p) + (s p ⊗ₜ[ℂ] A ty p v))
  calc
    _ = D (σ₁ + σ₂) p v := congrArg (fun τ => D τ p v) hSection
    _ = D σ₁ p v + D σ₂ p v := congrArg (fun L => L v) hAdd
    _ = _ := congrArg₂ (fun (x y : TwistedPlus E p) => x + y) hFirst hSecond

run_cmd recordBoundary "PLUS_SECOND_PRODUCT_DONE"

theorem twistedPlusCurvature_actual_decomposable :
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
∀ (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
∀ (p : S4),
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let S := S4NativeSpinCovariantDerivative.spinConnectionPlus;
let B := VectorField.mlieBracket (𝓡 4) X Y p;
let σ := fun q : S4 => s q ⊗ₜ[ℂ] t q;
let Rspin := S (fun q : S4 => S s q (Y q)) p (X p) -
  S (fun q : S4 => S s q (X q)) p (Y p) - S s p B;
let Rgauge := A (fun q : S4 => A t q (Y q)) p (X p) -
  A (fun q : S4 => A t q (X q)) p (Y p) - A t p B;
D (fun q : S4 => D σ q (Y q)) p (X p) -
  D (fun q : S4 => D σ q (X q)) p (Y p) - D σ p B =
(Rspin ⊗ₜ[ℂ] t p) + (s p ⊗ₜ[ℂ] Rgauge) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC X Y hX hY s t hs ht p
  let S := S4NativeSpinCovariantDerivative.spinConnectionPlus
  let B := VectorField.mlieBracket (𝓡 4) X Y p
  let sx : (q : S4) → NativePlus q := fun q => S s q (X q)
  let sy : (q : S4) → NativePlus q := fun q => S s q (Y q)
  let tx : (q : S4) → E.Fiber q := fun q => A t q (X q)
  let ty : (q : S4) → E.Fiber q := fun q => A t q (Y q)
  have hXY := plus_second_product E A hA hC Y hY s t hs ht p (X p)
  have hYX := plus_second_product E A hA hC X hX s t hs ht p (Y p)
  have hB := plus_product_at E A hC s t hs ht p B
  let sub : TwistedPlus E p → TwistedPlus E p → TwistedPlus E p := fun x y => x - y
  have hExpansion := congrArg₂ sub (congrArg₂ sub hXY hYX) hB
  have hCancel := tensor_commutator_algebra (s p) (sx p) (sy p)
    (S sy p (X p)) (S sx p (Y p)) (S s p B)
    (t p) (tx p) (ty p) (A ty p (X p)) (A tx p (Y p)) (A t p B)
  exact hExpansion.trans hCancel

run_cmd recordBoundary "PLUS_WHOLE_DONE"

private abbrev SmoothMinus (s : (q : S4) → NativeMinus q) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q))

private theorem minus_derivative_smooth
    (Y : (q : S4) → TangentSpace (𝓡 4) q) (hY : SmoothDirection Y)
    (s : (q : S4) → NativeMinus q) (hs : SmoothMinus s) :
    SmoothMinus (fun q => S4NativeSpinCovariantDerivative.spinConnectionMinus s q (Y q)) := by
  have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) Set.univ := by
    simpa using hs.contMDiffOn
  have hS := S4NativeSpinCovariantDerivativeSmooth.native_spin_covariant_smooth.2
  have hHom := contMDiffOn_univ.mp (hS.contMDiff.contMDiff (σ := s) hsOn)
  exact hHom.clm_bundle_apply hY

run_cmd recordBoundary "MINUS_SPIN_DERIVATIVE_SMOOTH_DONE"

private theorem minus_product_at
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hC : GaugeLeibniz E A)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : SmoothMinus s) (ht : SmoothGauge E t)
    (p : S4) (v : TangentSpace (𝓡 4) p) :
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    tensorConnectionMinus E A (fun q => s q ⊗ₜ[ℂ] t q) p v =
      (S4NativeSpinCovariantDerivative.spinConnectionMinus s p v ⊗ₜ[ℂ] t p) +
        (s p ⊗ₜ[ℂ] A t p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  exact tensor_connection_actual_decomposable.2 E A hC Set.univ isOpen_univ s t
    hs.contMDiffOn ht.contMDiffOn p (Set.mem_univ p) v

run_cmd recordBoundary "MINUS_SECOND_PRODUCT_BEGIN"

private theorem minus_second_product
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : GaugeLeibniz E A)
    (Y : (q : S4) → TangentSpace (𝓡 4) q) (hY : SmoothDirection Y)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : SmoothMinus s) (ht : SmoothGauge E t)
    (p : S4) (v : TangentSpace (𝓡 4) p) :
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let D := tensorConnectionMinus E A;
    let S := S4NativeSpinCovariantDerivative.spinConnectionMinus;
    let sy := fun q : S4 => S s q (Y q);
    let ty := fun q : S4 => A t q (Y q);
    let σ := fun q : S4 => s q ⊗ₜ[ℂ] t q;
    D (fun q : S4 => D σ q (Y q)) p v =
      ((S sy p v ⊗ₜ[ℂ] t p) + (sy p ⊗ₜ[ℂ] A t p v)) +
        ((S s p v ⊗ₜ[ℂ] ty p) + (s p ⊗ₜ[ℂ] A ty p v)) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let D := tensorConnectionMinus E A
  let S := S4NativeSpinCovariantDerivative.spinConnectionMinus
  let sy : (q : S4) → NativeMinus q := fun q => S s q (Y q)
  let ty : (q : S4) → E.Fiber q := fun q => A t q (Y q)
  let σ : (q : S4) → TwistedMinus E q := fun q => s q ⊗ₜ[ℂ] t q
  let σ₁ : (q : S4) → TwistedMinus E q := fun q => sy q ⊗ₜ[ℂ] t q
  let σ₂ : (q : S4) → TwistedMinus E q := fun q => s q ⊗ₜ[ℂ] ty q
  have hsy : SmoothMinus sy := minus_derivative_smooth Y hY s hs
  have hty : SmoothGauge E ty := gauge_derivative_smooth E A hA Y hY t ht
  have hσ₁ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ₁ q)) p :=
    minus_tensor_section_smooth_at E p p p (minus_base_cover E p) sy t
      hsy.contMDiffAt ht.contMDiffAt
  have hσ₂ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ₂ q)) p :=
    minus_tensor_section_smooth_at E p p p (minus_base_cover E p) s ty
      hs.contMDiffAt hty.contMDiffAt
  have hSection : (fun q : S4 => D σ q (Y q)) = σ₁ + σ₂ := by
    funext q
    exact minus_product_at E A hC s t hs ht q (Y q)
  have hAdd : D (σ₁ + σ₂) p = D σ₁ p + D σ₂ p :=
    D.isCovariantDerivativeOnUniv.add (hσ₁.mdifferentiableAt (by simp))
      (hσ₂.mdifferentiableAt (by simp)) (Set.mem_univ p)
  have hFirst := minus_product_at E A hC sy t hsy ht p v
  have hSecond := minus_product_at E A hC s ty hs hty p v
  change D (fun q : S4 => D σ q (Y q)) p v =
    ((S sy p v ⊗ₜ[ℂ] t p) + (sy p ⊗ₜ[ℂ] A t p v)) +
      ((S s p v ⊗ₜ[ℂ] ty p) + (s p ⊗ₜ[ℂ] A ty p v))
  calc
    _ = D (σ₁ + σ₂) p v := congrArg (fun τ => D τ p v) hSection
    _ = D σ₁ p v + D σ₂ p v := congrArg (fun L => L v) hAdd
    _ = _ := congrArg₂ (fun (x y : TwistedMinus E p) => x + y) hFirst hSecond

run_cmd recordBoundary "MINUS_SECOND_PRODUCT_DONE"

theorem twistedMinusCurvature_actual_decomposable :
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
∀ (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
∀ (p : S4),
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let S := S4NativeSpinCovariantDerivative.spinConnectionMinus;
let B := VectorField.mlieBracket (𝓡 4) X Y p;
let σ := fun q : S4 => s q ⊗ₜ[ℂ] t q;
let Rspin := S (fun q : S4 => S s q (Y q)) p (X p) -
  S (fun q : S4 => S s q (X q)) p (Y p) - S s p B;
let Rgauge := A (fun q : S4 => A t q (Y q)) p (X p) -
  A (fun q : S4 => A t q (X q)) p (Y p) - A t p B;
D (fun q : S4 => D σ q (Y q)) p (X p) -
  D (fun q : S4 => D σ q (X q)) p (Y p) - D σ p B =
(Rspin ⊗ₜ[ℂ] t p) + (s p ⊗ₜ[ℂ] Rgauge) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC X Y hX hY s t hs ht p
  let S := S4NativeSpinCovariantDerivative.spinConnectionMinus
  let B := VectorField.mlieBracket (𝓡 4) X Y p
  let sx : (q : S4) → NativeMinus q := fun q => S s q (X q)
  let sy : (q : S4) → NativeMinus q := fun q => S s q (Y q)
  let tx : (q : S4) → E.Fiber q := fun q => A t q (X q)
  let ty : (q : S4) → E.Fiber q := fun q => A t q (Y q)
  have hXY := minus_second_product E A hA hC Y hY s t hs ht p (X p)
  have hYX := minus_second_product E A hA hC X hX s t hs ht p (Y p)
  have hB := minus_product_at E A hC s t hs ht p B
  let sub : TwistedMinus E p → TwistedMinus E p → TwistedMinus E p := fun x y => x - y
  have hExpansion := congrArg₂ sub (congrArg₂ sub hXY hYX) hB
  have hCancel := tensor_commutator_algebra (s p) (sx p) (sy p)
    (S sy p (X p)) (S sx p (Y p)) (S s p B)
    (t p) (tx p) (ty p) (A ty p (X p)) (A tx p (Y p)) (A t p B)
  exact hExpansion.trans hCancel

run_cmd recordBoundary "MINUS_WHOLE_DONE"

end KnotHolonomy.ProofExecution20261113.S4TwistedDecomposableCurvature

-- Keep the exact B159 dictionaries for the generated whole-type checks.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "EXPECTED_DICTIONARIES_READY"

run_cmd recordBoundary "SOURCE_EOF"
