import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric

noncomputable section
open Set Bundle Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff _root_.Topology InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothSU2TransitionsBuildTheirNativeSphereBundle

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B842:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_673df2308934_B842_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B842" then
    IO.FS.withFile "B842_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Fiber := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def action : Mat →ₗ[ℂ] (Fiber →L[ℂ] Fiber) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap

private theorem action_value (M : Mat) (v : Fiber) :
    action M v = Matrix.toEuclideanLin M v := rfl

private theorem action_mul (N M : Mat) (v : Fiber) :
    action N (action M v) = action (N * M) v := by
  change WithLp.toLp 2 (N *ᵥ (M *ᵥ WithLp.ofLp v)) = WithLp.toLp 2 ((N*M) *ᵥ WithLp.ofLp v)
  rw [Matrix.mulVec_mulVec]

private theorem action_one (v : Fiber) : action (1 : Mat) v = v := by
  change WithLp.toLp 2 ((1 : Mat) *ᵥ WithLp.ofLp v) = v
  rw [Matrix.one_mulVec]

private theorem action_inner (M : Mat) (hM : M ∈ SU2) (v w : Fiber) :
    inner ℂ (action M v) (action M w) = inner ℂ v w := by
  have hUnit : Mᴴ * M = 1 := (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hM).1)
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  change (M *ᵥ WithLp.ofLp w) ⬝ᵥ star (M *ᵥ WithLp.ofLp v) = WithLp.ofLp w ⬝ᵥ star (WithLp.ofLp v)
  rw [Matrix.star_mulVec,dotProduct_comm,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
    hUnit,Matrix.vecMul_one,dotProduct_comm]

private def matrixUnit (i j : Fin 2) : Mat := fun a b => if a = i ∧ b = j then 1 else 0

private theorem matrix_expand (M : Mat) :
    M = M 0 0 • matrixUnit 0 0 + M 0 1 • matrixUnit 0 1 +
      M 1 0 • matrixUnit 1 0 + M 1 1 • matrixUnit 1 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixUnit]

private def coefficient (i j : Fin 2) : ℂ →L[ℝ] (Fiber →L[ℂ] Fiber) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (action (matrixUnit i j))).restrictScalars ℝ

private theorem action_expand (M : Mat) :
    action M = coefficient 0 0 (M 0 0) + coefficient 0 1 (M 0 1) +
      coefficient 1 0 (M 1 0) + coefficient 1 1 (M 1 1) := by
  conv_lhs => rw [matrix_expand M]
  simp only [map_add,map_smul]
  rfl

private theorem smoothAction {O : Set Sphere} {g : Sphere → Mat}
    (hg : ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g p i j) O) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Fiber →L[ℂ] Fiber) ∞ (fun p => action (g p)) O := by
  have h (i j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fiber →L[ℂ] Fiber) ∞
      (fun p => coefficient i j (g p i j)) O :=
    (coefficient i j).contMDiff.comp_contMDiffOn (hg i j)
  have hFun : (fun p => action (g p)) = fun p => coefficient 0 0 (g p 0 0) +
      coefficient 0 1 (g p 0 1) + coefficient 1 0 (g p 1 0) + coefficient 1 1 (g p 1 1) :=
    funext fun p => action_expand (g p)
  rw [hFun]
  exact (((h 0 0).add (h 0 1)).add (h 1 0)).add (h 1 1)

run_cmd recordBoundary "ACTUAL_COMPLEX_MATRIX_ACTION_AND_ENTRYWISE_SMOOTHNESS"

private def coordinates : Fiber →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := fun i => v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def detAlt : (Fiber) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin 2 → ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ).compLinearMap coordinates

private theorem detAlt_pair (v w : Fiber) :
    detAlt ![v, w] = v 0 * w 1 - v 1 * w 0 := by
  exact Matrix.det_fin_two (Matrix.of (fun i j : Fin 2 => (![v, w] i) j))

private theorem detGram (v w : Fiber) :
    ‖detAlt ![v, w]‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2 := by
  rw [detAlt_pair]
  change ‖v 0 * w 1 - v 1 * w 0‖ ^ 2 =
    ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply', Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem detBoundPair (v w : Fiber) :
    ‖detAlt ![v, w]‖ ≤ ‖v‖ * ‖w‖ := by
  have h := detGram v w
  have hn : 0 ≤ ‖inner ℂ v w‖ ^ 2 := sq_nonneg _
  have hv := norm_nonneg v
  have hw := norm_nonneg w
  have hd := norm_nonneg (detAlt ![v, w])
  have hs : ‖detAlt ![v, w]‖ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    calc
      ‖detAlt ![v, w]‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by linarith
      _ = (‖v‖ * ‖w‖) ^ 2 := by ring
  exact (sq_le_sq₀ hd (mul_nonneg hv hw)).mp hs

private theorem detBound (m : Fin 2 → Fiber) :
    ‖detAlt m‖ ≤ 1 * ∏ i, ‖m i‖ := by
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm]
  simpa [Fin.prod_univ_two] using detBoundPair (m 0) (m 1)

private def modelDet : (Fiber) [⋀^Fin 2]→L[ℂ] ℂ :=
  detAlt.mkContinuous 1 detBound

private theorem modelDet_pair (v w : Fiber) :
    modelDet ![v, w] = v 0 * w 1 - v 1 * w 0 := by
  exact detAlt_pair v w

private theorem modelDet_nonzero : modelDet ≠ 0 := by
  intro h
  let v : Fiber := (WithLp.toLp 2 ![(1 : ℂ), 0])
  let w : Fiber := (WithLp.toLp 2 ![(0 : ℂ), 1])
  have hv := congrArg (fun f : (Fiber) [⋀^Fin 2]→L[ℂ] ℂ => f ![v, w]) h
  simp [modelDet_pair, v, w] at hv

private def columnMatrix (v w : Fiber) : Mat := fun i j => (![v,w] : Fin 2 → Fiber) j i

private theorem columnMatrix_det (v w : Fiber) : (columnMatrix v w).det = modelDet ![v,w] := by
  rw [Matrix.det_fin_two,modelDet_pair]
  change v 0 * w 1 - w 0 * v 1 = _
  ring

private theorem action_det (M : Mat) (hM : M ∈ SU2) (v w : Fiber) :
    modelDet ![action M v,action M w] = modelDet ![v,w] := by
  have hCols : columnMatrix (action M v) (action M w) = M * columnMatrix v w := by
    ext i j
    fin_cases j <;> rfl
  rw [← columnMatrix_det, ← columnMatrix_det, hCols, Matrix.det_mul,
    (Matrix.mem_specialUnitaryGroup_iff.mp hM).2, one_mul]

private theorem modelDet_smooth : ContDiff ℝ ∞ (fun p : Fiber × Fiber => modelDet ![p.1,p.2]) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (EuclideanSpace.proj i : Fiber → ℂ) :=
    ((EuclideanSpace.proj i : Fiber →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have h₁ (i : Fin 2) : ContDiff ℝ ∞ (fun p : Fiber × Fiber => p.1 i) := (h i).comp contDiff_fst
  have h₂ (i : Fin 2) : ContDiff ℝ ∞ (fun p : Fiber × Fiber => p.2 i) := (h i).comp contDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_mul
  have hsub : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hc := hsub.comp ((hm.comp ((h₁ 0).prodMk (h₂ 1))).prodMk (hm.comp ((h₁ 1).prodMk (h₂ 0))))
  rw [show (fun p : Fiber × Fiber => modelDet ![p.1,p.2]) =
    (fun p => p.1 0 * p.2 1 - p.1 1 * p.2 0) from funext fun p => modelDet_pair _ _]
  exact hc

run_cmd recordBoundary "ACTUAL_UNITARY_METRIC_AND_DETERMINANT_POLYNOMIAL"

private def nativeCore {ι : Type u} (U : ι → Set Sphere) (g : ι → ι → Sphere → Mat)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ p, ∃ i, p ∈ U i)
    (hSmooth : ∀ i j a b, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j))
    (hSelf : ∀ i p, p ∈ U i → g i i p = 1)
    (hComp : ∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) :
    VectorBundleCore ℂ Sphere Fiber ι where
  baseSet := U
  isOpen_baseSet := hOpen
  indexAt p := Classical.choose (hCover p)
  mem_baseSet_at p := Classical.choose_spec (hCover p)
  coordChange i j p := action (g i j p)
  coordChange_self i p hp v := by
    rw [hSelf i p hp,action_one]
  continuousOn_coordChange i j := (smoothAction (hSmooth i j)).continuousOn
  coordChange_comp i j k p hp v := by
    rw [action_mul,hComp i j k p hp.1.1 hp.1.2 hp.2]

section SameCore

variable {ι : Type u} (Z : VectorBundleCore ℂ Sphere Fiber ι)

local instance coreNormed (p : Sphere) : NormedAddCommGroup (Z.Fiber p) :=
  inferInstanceAs (NormedAddCommGroup Fiber)

local instance coreHermitian (p : Sphere) : InnerProductSpace ℂ (Z.Fiber p) :=
  inferInstanceAs (InnerProductSpace ℂ Fiber)

local instance coreRealNormed (p : Sphere) : NormedSpace ℝ (Z.Fiber p) :=
  inferInstanceAs (NormedSpace ℝ Fiber)

local instance coreTower (p : Sphere) : IsScalarTower ℝ ℂ (Z.Fiber p) :=
  inferInstanceAs (IsScalarTower ℝ ℂ Fiber)

local instance localTrivLinearReal (i : ι) : (Z.localTriv i).IsLinear ℝ where
  linear p _ := by
    change IsLinearMap ℝ (fun v : Fiber => Z.coordChange (Z.indexAt p) i p v)
    let L := (Z.coordChange (Z.indexAt p) i p).restrictScalars ℝ
    exact ⟨fun v w => L.map_add v w, fun r v => L.map_smul r v⟩

private theorem same_real_coord (i j : ι) (p : Sphere)
    (hp : p ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :
    (Z.localTriv i).coordChangeL ℝ (Z.localTriv j) p =
      (Z.coordChange i j p).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = ((Z.localTriv j) ((Z.localTriv i).toOpenPartialHomeomorph.symm (p,v))).2 :=
      Trivialization.coordChangeL_apply' (R := ℝ) (Z.localTriv i) (Z.localTriv j) hp v
    _ = _ := by
      rw [Z.localTriv_symm_fst,Z.localTriv_apply]
      exact Z.coordChange_comp i (Z.indexAt p) j p ⟨⟨hp.1,Z.mem_baseSet_at p⟩,hp.2⟩ v

local instance coreRealBundle : VectorBundle ℝ Fiber Z.Fiber where
  trivialization_linear' := by
    rintro _ ⟨i,rfl⟩
    exact localTrivLinearReal Z i
  continuousOn_coordChange' := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (ContinuousLinearMap.continuous_restrictScalars ℝ |>.comp_continuousOn
      (Z.continuousOn_coordChange i j)).congr fun p hp => same_real_coord Z i j p hp

private abbrev SmoothChanges : Prop :=
  ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Fiber →L[ℂ] Fiber) ∞ (Z.coordChange i j) (Z.baseSet i ∩ Z.baseSet j)

private theorem coreSmooth (hSmooth : SmoothChanges Z) : ContMDiffVectorBundle ∞ Fiber Z.Fiber (𝓡 4) where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    have h := (ContinuousLinearMap.restrictScalarsL ℂ Fiber Fiber ℝ ℝ).contMDiff.comp_contMDiffOn (hSmooth i j)
    exact h.congr fun p hp => same_real_coord Z i j p hp

private abbrev UnitaryChanges : Prop :=
  ∀ i j p, p ∈ Z.baseSet i ∩ Z.baseSet j → ∀ v w : Fiber,
    inner ℂ (Z.coordChange i j p v) (Z.coordChange i j p w) = inner ℂ v w

private abbrev DeterminantChanges : Prop :=
  ∀ i j p, p ∈ Z.baseSet i ∩ Z.baseSet j → ∀ v w : Fiber,
    modelDet ![Z.coordChange i j p v,Z.coordChange i j p w] = modelDet ![v,w]

run_cmd recordBoundary "ONE_COMPLEX_CORE_SAME_TOTAL_SPACE_REAL_SMOOTH_STRUCTURE"

private theorem chart_norm_sq (hUnitary : UnitaryChanges Z) (i : ι)
    (p : Z.TotalSpace) (hp : p.proj ∈ Z.baseSet i) :
    ‖(Z.localTriv i p).2‖ ^ 2 = ‖p.snd‖ ^ 2 := by
  rw [Z.localTriv_apply]
  let v : Fiber := p.snd
  change ‖Z.coordChange (Z.indexAt p.proj) i p.proj v‖ ^ 2 = ‖v‖ ^ 2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    hUnitary (Z.indexAt p.proj) i p.proj ⟨Z.mem_baseSet_at p.proj,hp⟩ v v]

private theorem chart_det (hDet : DeterminantChanges Z) (i : ι)
    (p : Sphere) (hp : p ∈ Z.baseSet i) (v w : Z.Fiber p) :
    modelDet ![(Z.localTriv i (⟨p,v⟩ : Z.TotalSpace)).2,
      (Z.localTriv i (⟨p,w⟩ : Z.TotalSpace)).2] = modelDet ![v,w] := by
  rw [Z.localTriv_apply,Z.localTriv_apply]
  exact hDet (Z.indexAt p) i p ⟨Z.mem_baseSet_at p,hp⟩ v w

set_option linter.style.haveILetI false in
private theorem chart_projection_smooth [ContMDiffVectorBundle ∞ Fiber Z.Fiber (𝓡 4)]
    (i : ι) (p : Z.TotalSpace) (hp : p.proj ∈ Z.baseSet i) :
    ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Fiber)) 𝓘(ℝ, Fiber) ∞
      (fun q : Z.TotalSpace => (Z.localTriv i q).2) p := by
  let e := Z.localTriv i
  letI : MemTrivializationAtlas e := ⟨⟨i,rfl⟩⟩
  have hMem : p ∈ e.source := hp
  exact ((e.contMDiffOn (IB := 𝓡 4) (n := ∞) p hMem).contMDiffAt (e.open_source.mem_nhds hMem)).snd

private theorem native_norm_smooth [ContMDiffVectorBundle ∞ Fiber Z.Fiber (𝓡 4)]
    (hUnitary : UnitaryChanges Z) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, Fiber)) 𝓘(ℝ, ℝ) ∞
      (fun p : Z.TotalSpace => ‖p.snd‖ ^ 2) := by
  intro p
  let i := Z.indexAt p.proj
  have hp : p.proj ∈ Z.baseSet i := Z.mem_baseSet_at p.proj
  have hMem : p ∈ (Z.localTriv i).source := hp
  have h := (contDiff_norm_sq ℂ).comp_contMDiffAt (chart_projection_smooth Z i p hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [(Z.localTriv i).open_source.mem_nhds hMem] with q hq
  exact (chart_norm_sq Z hUnitary i q hq).symm

private theorem native_det_smooth [ContMDiffVectorBundle ∞ Fiber Z.Fiber (𝓡 4)]
    (hDet : DeterminantChanges Z) (s t : ∀ p, Z.Fiber p)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fiber)) ∞ (fun p => (⟨p,s p⟩ : Z.TotalSpace)))
    (ht : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fiber)) ∞ (fun p => (⟨p,t p⟩ : Z.TotalSpace))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => modelDet ![s p,t p]) := by
  intro p
  let i := Z.indexAt p
  have hp : p ∈ Z.baseSet i := Z.mem_baseSet_at p
  have hs' := (chart_projection_smooth Z i (⟨p,s p⟩ : Z.TotalSpace) hp).comp p (hs p)
  have ht' := (chart_projection_smooth Z i (⟨p,t p⟩ : Z.TotalSpace) hp).comp p (ht p)
  have h := modelDet_smooth.comp_contMDiffAt (hs'.prodMk_space ht')
  apply h.congr_of_eventuallyEq
  filter_upwards [(Z.isOpen_baseSet i).mem_nhds hp] with q hq
  exact (chart_det Z hDet i q hq (s q) (t q)).symm

private def actualBundle (hSmooth : SmoothChanges Z)
    (hUnitary : UnitaryChanges Z) (hDet : DeterminantChanges Z) : ASDSectors.NativeSU2Bundle.{0} Sphere := by
  letI := coreSmooth Z hSmooth
  exact
    { Fiber := Z.Fiber
      normedFiber := coreNormed Z
      hermitianFiber := coreHermitian Z
      realNormedFiber := coreRealNormed Z
      scalarTower := coreTower Z
      totalTopology := Z.toTopologicalSpace
      fiberBundle := Z.fiberBundle
      complexVectorBundle := Z.vectorBundle
      realVectorBundle := coreRealBundle Z
      smoothVectorBundle := coreSmooth Z hSmooth
      normSquare_smooth := native_norm_smooth Z hUnitary
      determinant := fun _ => modelDet
      determinant_nonzero := fun _ => modelDet_nonzero
      determinant_normalized := fun _ => detGram
      determinant_smooth := native_det_smooth Z hDet }

run_cmd recordBoundary "SAME_NATIVE_NORM_AND_DETERMINANT_SMOOTH_IN_ACTIVE_CHARTS"

private theorem localTrivLinearComplex (i : ι) : (Z.localTriv i).IsLinear ℂ where
  linear p _ := by
    change IsLinearMap ℂ (fun v : Fiber => Z.coordChange (Z.indexAt p) i p v)
    let L := Z.coordChange (Z.indexAt p) i p
    exact ⟨fun v w => L.map_add v w, fun c v => L.map_smul c v⟩

private theorem bundle_has_charts (hSmooth : SmoothChanges Z)
    (hUnitary : UnitaryChanges Z) (hDet : DeterminantChanges Z) :
    ∃ (E : ASDSectors.NativeSU2Bundle.{0} Sphere)
      (e : ι → Trivialization Fiber (Bundle.TotalSpace.proj : Bundle.TotalSpace Fiber E.Fiber → Sphere)),
      (∀ i, (e i).baseSet = Z.baseSet i ∧ MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ) ∧
      (∀ i p, p ∈ Z.baseSet i → ∀ v w : Fiber,
        inner ℂ ((e i).symm p v) ((e i).symm p w) = inner ℂ v w ∧
        E.determinant p ![(e i).symm p v,(e i).symm p w] = v 0 * w 1 - v 1 * w 0) ∧
      (∀ i j p, p ∈ Z.baseSet i ∩ Z.baseSet j → ∀ v : Fiber,
        ((e j) (⟨p,(e i).symm p v⟩ : Bundle.TotalSpace Fiber E.Fiber)).2 = Z.coordChange i j p v) := by
  refine ⟨actualBundle Z hSmooth hUnitary hDet,Z.localTriv,fun i => ⟨rfl, ⟨⟨i,rfl⟩⟩,localTrivLinearComplex Z i⟩,?_,?_⟩
  · intro i p hp v w
    change inner ℂ ((Z.localTriv i).symm p v) ((Z.localTriv i).symm p w) = inner ℂ v w ∧
      modelDet ![(Z.localTriv i).symm p v,(Z.localTriv i).symm p w] = v 0 * w 1 - v 1 * w 0
    rw [Z.localTriv_symm_apply i hp,Z.localTriv_symm_apply i hp]
    exact ⟨hUnitary i (Z.indexAt p) p ⟨hp,Z.mem_baseSet_at p⟩ v w,
      (hDet i (Z.indexAt p) p ⟨hp,Z.mem_baseSet_at p⟩ v w).trans (modelDet_pair v w)⟩
  · intro i j p hp v
    change (Z.localTriv j (⟨p,(Z.localTriv i).symm p v⟩ : Z.TotalSpace)).2 = Z.coordChange i j p v
    rw [Z.localTriv_symm_apply i hp.1,Z.localTriv_apply]
    exact Z.coordChange_comp i (Z.indexAt p) j p ⟨⟨hp.1,Z.mem_baseSet_at p⟩,hp.2⟩ v

end SameCore

theorem the_original_smooth_SU2_transitions_build_their_native_sphere_bundle :
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K),
  (∀ i, IsOpen (U i)) → (∀ p : S, ∃ i, p ∈ U i) →
  (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) →
  (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ G) →
  (∀ i p, p ∈ U i → g i i p = 1) →
  (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) →
  ∃ (E : ASDSectors.NativeSU2Bundle.{0} S)
    (e : ι → Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E.Fiber → S)),
    (∀ i, (e i).baseSet = U i ∧ MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ) ∧
    (∀ i p, p ∈ U i → ∀ v w : F,
      inner ℂ ((e i).symm p v) ((e i).symm p w) = inner ℂ v w ∧
      E.determinant p ![(e i).symm p v, (e i).symm p w] = v 0 * w 1 - v 1 * w 0) ∧
    (∀ i j (p : S), p ∈ U i ∩ U j → ∀ v : F,
      ((e j) (⟨p, (e i).symm p v⟩ : Bundle.TotalSpace F E.Fiber)).2 =
        Matrix.toEuclideanLin (g i j p) v) := by
  intro S F K G ι U g hOpen hCover hSmooth hGroup hSelf hComp
  let Z := nativeCore U g hOpen hCover hSmooth hSelf hComp
  have hSm : SmoothChanges Z := fun i j => smoothAction (hSmooth i j)
  have hU : UnitaryChanges Z := fun i j p hp => action_inner (g i j p) (hGroup i j p hp)
  have hD : DeterminantChanges Z := fun i j p hp => action_det (g i j p) (hGroup i j p hp)
  exact bundle_has_charts Z hSm hU hD

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSmoothSU2TransitionsBuildTheirNativeSphereBundle
