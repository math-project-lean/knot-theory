import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeSpinUnitaryColumnsNamespaced
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns

open Set Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev SpinModel := _root_.KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H2

private def recordBoundary (stage : String) : IO Unit := do
  let cwd ← IO.Process.getCurrentDir
  let stamp ← IO.monoMsNow
  let message := s!"B227:{stage}:NOT_PASS {stamp}"
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9c392c7b0a78_B227_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B227" then
    IO.FS.withFile "B227_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let e ← IO.getStderr
  e.putStrLn message
  e.flush

run_cmd recordBoundary "TENSOR_COLUMNS_BEGIN"

private theorem orthonormalBasis_of_reconstruction {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v : Fin 2 → F) (hv : Orthonormal ℂ v)
    (hRepr : ∀ z : F, (∑ i : Fin 2, inner ℂ (v i) z • v i) = z) :
    ∃ b : OrthonormalBasis (Fin 2) ℂ F, (⇑b : Fin 2 → F) = v := by
  have hSpan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro z _
    rw [← hRepr z]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨OrthonormalBasis.mk hv hSpan, OrthonormalBasis.coe_mk hv hSpan⟩

run_cmd recordBoundary "ORTHONORMAL_RECONSTRUCTION_END"

private theorem tensor_columns_of_reconstruction {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : Fin 2 → F) (t : Fin 2 → G)
    (hs : Orthonormal ℂ s)
    (hsRepr : ∀ z : F, (∑ i : Fin 2, inner ℂ (s i) z • s i) = z)
    (ht : Orthonormal ℂ t)
    (htRepr : ∀ z : G, (∑ i : Fin 2, inner ℂ (t i) z • t i) = z) :
    let c := fun ij : Fin 2 × Fin 2 => s ij.1 ⊗ₜ[ℂ] t ij.2
    Orthonormal ℂ c ∧ ∀ z : F ⊗[ℂ] G,
      (∑ ij : Fin 2 × Fin 2, inner ℂ (c ij) z • c ij) = z ∧
      (∑ ij : Fin 2 × Fin 2, ‖inner ℂ (c ij) z‖ ^ 2) = ‖z‖ ^ 2 := by
  obtain ⟨bS, hbS⟩ := orthonormalBasis_of_reconstruction s hs hsRepr
  obtain ⟨bT, hbT⟩ := orthonormalBasis_of_reconstruction t ht htRepr
  let b := bS.tensorProduct bT
  have hColumns (ij : Fin 2 × Fin 2) : b ij = s ij.1 ⊗ₜ[ℂ] t ij.2 := by
    change bS.tensorProduct bT ij = _
    rw [OrthonormalBasis.tensorProduct_apply', congrFun hbS ij.1, congrFun hbT ij.2]
  have hFamily : (⇑b : Fin 2 × Fin 2 → F ⊗[ℂ] G) =
      (fun ij : Fin 2 × Fin 2 => s ij.1 ⊗ₜ[ℂ] t ij.2) := funext hColumns
  refine ⟨hFamily ▸ b.orthonormal, ?_⟩
  intro z
  exact ⟨by simpa only [hColumns] using b.sum_repr' z,
    by simpa only [hColumns] using b.sum_sq_norm_inner_right z⟩

run_cmd recordBoundary "ORTHONORMAL_TENSOR_COLUMNS_END"

private theorem model_tmul_smooth_at (f : S4 → SpinModel) (g : S4 → ASDSectors.SU2Model) (p : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, SpinModel) ∞ f p)
    (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞ g p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ (fun q => f q ⊗ₜ[ℂ] g q) p := by
  let B : SpinModel →L[ℝ] ASDSectors.SU2Model →L[ℝ] TensorModel :=
    (TensorProduct.mkL ℂ SpinModel ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hB : ContDiff ℝ ∞ (fun x : SpinModel × ASDSectors.SU2Model => B x.1 x.2) :=
    B.isBoundedBilinearMap.contDiff
  have hPair : ContMDiffAt (𝓡 4) 𝓘(ℝ, SpinModel × ASDSectors.SU2Model) ∞
      (fun q => (f q, g q)) p := hf.prodMk_space hg
  simpa only [Function.comp_def, B, ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
    TensorProduct.mkL_apply_apply] using hB.contMDiff.contMDiffAt.comp p hPair

run_cmd recordBoundary "FIBER_BASIS_AND_MODEL_TMUL"

/-- The actual plus tensor column family on its original chart intersection. -/
theorem twistedPlus_unitary_columns :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4),
    let U := S4LocalTwistedCharts.plusBase E a b;
    let e := S4LocalTwistedCharts.plusChart a;
    let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
    (∀ ij : Fin 2 × Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (c ij p)) U) ∧
    (∀ (p : S4), p ∈ U →
      Orthonormal ℂ (fun ij : Fin 2 × Fin 2 => c ij p) ∧
      ∀ z : TwistedPlus E p,
        (∑ ij : Fin 2 × Fin 2, inner ℂ (c ij p) z • c ij p) = z ∧
        (∑ ij : Fin 2 × Fin 2, ‖inner ℂ (c ij p) z‖ ^ 2) = ‖z‖ ^ 2) := by
  intro E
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
  intro a b
  dsimp only
  let es := plusChart a
  let et := fundamentalChart E b
  let s (i : Fin 2) (p : S4) := es.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i)
  let t := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b
  have hSpin := S4NativeSpinUnitaryColumnsNamespaced.plus_chart_unitary_columns a
  have hGauge := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E b
  constructor
  · intro ij p hp
    have hp' : p ∈ plusBase E a b := hp
    have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SpinModel)) ∞
        (fun q => Bundle.TotalSpace.mk' SpinModel q (s ij.1 q)) p :=
      (hSpin.1 ij.1 p hp'.1).contMDiffAt (es.open_baseSet.mem_nhds hp'.1)
    have ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t ij.2 q)) p :=
      (hGauge.1 ij.2 p hp'.2).contMDiffAt (et.open_baseSet.mem_nhds hp'.2)
    have hsCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, SpinModel) ∞
        (fun q => (es (Bundle.TotalSpace.mk' SpinModel q (s ij.1 q))).2) p :=
      (es.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
        (s := fun q => s ij.1 q) hp'.1).mp hs
    have htCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞
        (fun q => (et (Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t ij.2 q))).2) p :=
      (et.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
        (s := fun q => t ij.2 q) hp'.2).mp ht
    have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
      rw [(plus_realPrebundle_values E).1]
      exact ⟨(a, b), rfl⟩
    let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
    letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
    have hpE : p ∈ e.baseSet := hp'
    apply ContMDiffAt.contMDiffWithinAt
    apply (e.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
      (s := fun q => s ij.1 q ⊗ₜ[ℂ] t ij.2 q) hpE).mpr
    have hProd := model_tmul_smooth_at _ _ p hsCoord htCoord
    apply hProd.congr_of_eventuallyEq
    filter_upwards [(plus_base_open E a b).mem_nhds hp'] with q hq
    change ((plusPretrivialization E a b)
        (Bundle.TotalSpace.mk' TensorModel q (s ij.1 q ⊗ₜ[ℂ] t ij.2 q))).2 =
      (es (Bundle.TotalSpace.mk' SpinModel q (s ij.1 q))).2 ⊗ₜ[ℂ]
        (et (Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t ij.2 q))).2
    classical
    simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hq] using
      plus_equiv_tmul E a b q hq (s ij.1 q) (t ij.2 q)
  · intro p hp
    have hp' : p ∈ plusBase E a b := hp
    obtain ⟨hs, hsRepr⟩ := hSpin.2 p hp'.1
    obtain ⟨ht, htRepr⟩ := hGauge.2 p hp'.2
    exact tensor_columns_of_reconstruction (F := S4NativeSpinBundles.NativePlus p) (G := E.Fiber p)
      (fun i => s i p) (fun i => t i p) hs hsRepr ht htRepr

run_cmd recordBoundary "PLUS_COLUMNS_END"

/-- The actual minus tensor column family on its original chart intersection. -/
theorem twistedMinus_unitary_columns :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4),
    let U := S4LocalTwistedCharts.minusBase E a b;
    let e := S4LocalTwistedCharts.minusChart a;
    let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
    (∀ ij : Fin 2 × Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (c ij p)) U) ∧
    (∀ (p : S4), p ∈ U →
      Orthonormal ℂ (fun ij : Fin 2 × Fin 2 => c ij p) ∧
      ∀ z : TwistedMinus E p,
        (∑ ij : Fin 2 × Fin 2, inner ℂ (c ij p) z • c ij p) = z ∧
        (∑ ij : Fin 2 × Fin 2, ‖inner ℂ (c ij p) z‖ ^ 2) = ‖z‖ ^ 2) := by
  intro E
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
  intro a b
  dsimp only
  let es := minusChart a
  let et := fundamentalChart E b
  let s (i : Fin 2) (p : S4) := es.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i)
  let t := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b
  have hSpin := S4NativeSpinUnitaryColumnsNamespaced.minus_chart_unitary_columns a
  have hGauge := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E b
  constructor
  · intro ij p hp
    have hp' : p ∈ minusBase E a b := hp
    have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SpinModel)) ∞
        (fun q => Bundle.TotalSpace.mk' SpinModel q (s ij.1 q)) p :=
      (hSpin.1 ij.1 p hp'.1).contMDiffAt (es.open_baseSet.mem_nhds hp'.1)
    have ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t ij.2 q)) p :=
      (hGauge.1 ij.2 p hp'.2).contMDiffAt (et.open_baseSet.mem_nhds hp'.2)
    have hsCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, SpinModel) ∞
        (fun q => (es (Bundle.TotalSpace.mk' SpinModel q (s ij.1 q))).2) p :=
      (es.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
        (s := fun q => s ij.1 q) hp'.1).mp hs
    have htCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞
        (fun q => (et (Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t ij.2 q))).2) p :=
      (et.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
        (s := fun q => t ij.2 q) hp'.2).mp ht
    have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
      rw [(minus_realPrebundle_values E).1]
      exact ⟨(a, b), rfl⟩
    let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
    letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
    have hpE : p ∈ e.baseSet := hp'
    apply ContMDiffAt.contMDiffWithinAt
    apply (e.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
      (s := fun q => s ij.1 q ⊗ₜ[ℂ] t ij.2 q) hpE).mpr
    have hProd := model_tmul_smooth_at _ _ p hsCoord htCoord
    apply hProd.congr_of_eventuallyEq
    filter_upwards [(minus_base_open E a b).mem_nhds hp'] with q hq
    change ((minusPretrivialization E a b)
        (Bundle.TotalSpace.mk' TensorModel q (s ij.1 q ⊗ₜ[ℂ] t ij.2 q))).2 =
      (es (Bundle.TotalSpace.mk' SpinModel q (s ij.1 q))).2 ⊗ₜ[ℂ]
        (et (Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t ij.2 q))).2
    classical
    simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hq] using
      minus_equiv_tmul E a b q hq (s ij.1 q) (t ij.2 q)
  · intro p hp
    have hp' : p ∈ minusBase E a b := hp
    obtain ⟨hs, hsRepr⟩ := hSpin.2 p hp'.1
    obtain ⟨ht, htRepr⟩ := hGauge.2 p hp'.2
    exact tensor_columns_of_reconstruction (F := S4NativeSpinBundles.NativeMinus p) (G := E.Fiber p)
      (fun i => s i p) (fun i => t i p) hs hsRepr ht htRepr

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
