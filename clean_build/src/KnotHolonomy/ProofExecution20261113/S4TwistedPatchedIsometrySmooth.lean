import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedPatchedFiberIsometries
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped Topology
open Set Bundle Manifold Module Function Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedPatchedIsometrySmooth

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B232:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9174fce168ce_B232_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B232" then
    IO.FS.withFile "B232_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev BlockIndex := Fin 2 × Fin 2
private abbrev BlockModel := EuclideanSpace ℂ BlockIndex
private abbrev PatchedModel (n : ℕ) := EuclideanSpace ℂ (Fin n × BlockIndex)

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

private theorem weight_zero_near (r : S4 → ℝ) (p : S4) (hp : p ∉ tsupport r) :
    ∀ᶠ q in 𝓝 p, r q = 0 := by
  filter_upwards [(isClosed_tsupport r).isOpen_compl.mem_nhds hp] with q hq
  exact image_eq_zero_of_notMem_tsupport hq

private def blockProjection (n : ℕ) (i : Fin n) : PatchedModel n →L[ℝ] BlockModel :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : BlockIndex => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      (fun j : BlockIndex => (EuclideanSpace.proj (𝕜 := ℂ) (i, j)).restrictScalars ℝ))

private theorem blockProjection_apply (n : ℕ) (i : Fin n) (y : PatchedModel n) (j : BlockIndex) :
    blockProjection n i y j = y (i, j) := rfl

private theorem weighted_block_smooth (n : ℕ) (i : Fin n) (r : S4 → ℝ)
    (hr : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ r) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, PatchedModel n)) ((𝓡 4).prod 𝓘(ℝ, BlockModel)) ∞
      (fun y : S4 × PatchedModel n => (y.1, r y.1 • blockProjection n i y.2)) := by
  exact contMDiff_fst.prodMk ((hr.comp contMDiff_fst).smul
    ((blockProjection n i).contDiff.contMDiff.comp contMDiff_snd))

run_cmd recordBoundary "REAL_BLOCK_MAP_END"

section BundleProofs

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]

private theorem patched_forward_smooth (n : ℕ) (ρ : Fin n → S4 → ℝ) (U : Fin n → Set S4)
    (hρ : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hsupp : ∀ i, tsupport (ρ i) ⊆ U i) (hU : ∀ i, IsOpen (U i))
    (c : Fin n → BlockIndex → (p : S4) → V p)
    (hlocal : ∀ i, ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, BlockModel) ∞
      (fun q : Bundle.TotalSpace TensorModel V =>
        WithLp.toLp 2 (fun j : BlockIndex => inner ℂ (c i j q.proj) q.snd))
      (Bundle.TotalSpace.proj ⁻¹' U i))
    (A : (p : S4) → V p → PatchedModel n)
    (hA : ∀ (p : S4) (v : V p) (k : Fin n × BlockIndex),
      A p v k = (ρ k.1 p : ℂ) * inner ℂ (c k.1 k.2 p) v) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, PatchedModel n) ∞
      (fun q : Bundle.TotalSpace TensorModel V => A q.proj q.snd) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × BlockIndex => ℂ)).symm
  let f (q : Bundle.TotalSpace TensorModel V) (k : Fin n × BlockIndex) : ℂ :=
    (ρ k.1 q.proj : ℂ) * inner ℂ (c k.1 k.2 q.proj) q.snd
  have hProj : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (𝓡 4) ∞
      (Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4) :=
    Bundle.contMDiff_proj V
  have hF : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, (Fin n × BlockIndex) → ℂ) ∞ f := by
    apply contMDiff_pi_space.2
    intro k q
    by_cases hq : q.proj ∈ U k.1
    · have hq' : q ∈ (Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4) ⁻¹' U k.1 := hq
      have hOpen : IsOpen ((Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4) ⁻¹'
          U k.1) := (hU k.1).preimage hProj.continuous
      have hLoc := (hlocal k.1 q hq').contMDiffAt (hOpen.mem_nhds hq')
      let ev : BlockModel →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) k.2).restrictScalars ℝ
      have hEval : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, ℂ) ∞
          (fun q : Bundle.TotalSpace TensorModel V => inner ℂ (c k.1 k.2 q.proj) q.snd) q :=
        ev.contDiff.contMDiff.contMDiffAt.comp q hLoc
      have hWeight : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, ℂ) ∞
          (fun q : Bundle.TotalSpace TensorModel V => (ρ k.1 q.proj : ℂ)) q :=
        Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp q
          ((hρ k.1).comp hProj).contMDiffAt
      exact hWeight.mul hEval
    · have hz : ∀ᶠ g in 𝓝 q, ρ k.1 (g : Bundle.TotalSpace TensorModel V).proj = 0 :=
        hProj.continuous.continuousAt.eventually (weight_zero_near _ _ (fun h => hq (hsupp k.1 h)))
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hz] with g hg
      simp only [f, hg, Complex.ofReal_zero, zero_mul]
  have heq : (fun q : Bundle.TotalSpace TensorModel V => A q.proj q.snd) = e ∘ f := by
    funext q
    apply WithLp.ofLp_injective 2
    funext k
    exact hA q.proj q.snd k
  rw [heq]
  exact e.toContinuousLinearMap.contDiff.contMDiff.comp hF

run_cmd recordBoundary "WEIGHTED_FORWARD_END"

variable [∀ p, NormedSpace ℝ (V p)] [VectorBundle ℝ TensorModel V]

private theorem patched_inverse_smooth (n : ℕ) (ρ : Fin n → S4 → ℝ) (U : Fin n → Set S4)
    (hρ : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hsupp : ∀ i, tsupport (ρ i) ⊆ U i) (hU : ∀ i, IsOpen (U i))
    (c : Fin n → BlockIndex → (p : S4) → V p)
    (hlocal : ∀ i, ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, BlockModel))
      ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun b : S4 × BlockModel => Bundle.TotalSpace.mk' TensorModel b.1
        (∑ j : BlockIndex, b.2 j • c i j b.1))
      (U i ×ˢ (Set.univ : Set BlockModel)))
    (B : (p : S4) → PatchedModel n → V p)
    (hB : ∀ (p : S4) (y : PatchedModel n), B p y = ∑ k : Fin n × BlockIndex,
      ((ρ k.1 p : ℂ) * y k) • c k.1 k.2 p) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, PatchedModel n)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × PatchedModel n => Bundle.TotalSpace.mk' TensorModel y.1 (B y.1 y.2)) := by
  let f (i : Fin n) (y : S4 × PatchedModel n) : V y.1 :=
    ∑ j : BlockIndex, ((ρ i y.1 : ℂ) * y.2 (i, j)) • c i j y.1
  have hProj : ContMDiff ((𝓡 4).prod 𝓘(ℝ, PatchedModel n)) (𝓡 4) ∞
      (@Prod.fst S4 (PatchedModel n)) := contMDiff_fst
  have hPiece (i : Fin n) :
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, PatchedModel n)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × PatchedModel n => Bundle.TotalSpace.mk' TensorModel y.1 (f i y)) := by
    intro y
    by_cases hy : y.1 ∈ U i
    · let g (z : S4 × PatchedModel n) : S4 × BlockModel :=
        (z.1, ρ i z.1 • blockProjection n i z.2)
      have hg : ContMDiff ((𝓡 4).prod 𝓘(ℝ, PatchedModel n))
          ((𝓡 4).prod 𝓘(ℝ, BlockModel)) ∞ g := weighted_block_smooth n i (ρ i) (hρ i)
      have hy' : g y ∈ U i ×ˢ (Set.univ : Set BlockModel) := ⟨hy, Set.mem_univ _⟩
      have hOpen : IsOpen (U i ×ˢ (Set.univ : Set BlockModel)) := (hU i).prod isOpen_univ
      have hComp := ((hlocal i (g y) hy').contMDiffAt (hOpen.mem_nhds hy')).comp y hg.contMDiffAt
      simpa only [Function.comp_def, g, f, PiLp.smul_apply, blockProjection_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] using! hComp
    · have hZero : ContMDiff ((𝓡 4).prod 𝓘(ℝ, PatchedModel n))
          ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun z : S4 × PatchedModel n => Bundle.TotalSpace.mk' TensorModel z.1 (0 : V z.1)) :=
        (Bundle.contMDiff_zeroSection (E := V) (F := TensorModel) (𝕜 := ℝ)
          (IB := 𝓡 4) (n := ∞)).comp hProj
      have hz : ∀ᶠ z in 𝓝 y, ρ i (z : S4 × PatchedModel n).1 = 0 :=
        hProj.continuous.continuousAt.eventually (weight_zero_near _ _ (fun h => hy (hsupp i h)))
      apply hZero.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hz] with z hz
      simp only [f, hz, Complex.ofReal_zero, zero_mul, zero_smul, Finset.sum_const_zero]
  have hSum (y : S4 × PatchedModel n) : B y.1 y.2 = ∑ i : Fin n, f i y := by
    rw [hB]
    exact Fintype.sum_prod_type _
  have heq : (fun y : S4 × PatchedModel n => Bundle.TotalSpace.mk' TensorModel y.1 (B y.1 y.2)) =
      (fun y : S4 × PatchedModel n => Bundle.TotalSpace.mk' TensorModel y.1 (∑ i : Fin n, f i y)) := by
    funext y
    rw [hSum y]
  rw [heq]
  intro y
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hProj.contMDiffAt, ?_⟩
  let e := trivializationAt TensorModel V y.1
  have hm (i : Fin n) : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, PatchedModel n)) 𝓘(ℝ, TensorModel) ∞
      (fun z : S4 × PatchedModel n => (e ⟨z.1, f i z⟩).2) y :=
    (Bundle.contMDiffAt_totalSpace.mp (hPiece i y)).2
  have hs : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, PatchedModel n)) 𝓘(ℝ, TensorModel) ∞
      (fun z : S4 × PatchedModel n => ∑ i : Fin n, (e ⟨z.1, f i z⟩).2) y := by
    apply contMDiffAt_finsetSum
    intro i _
    exact hm i
  have hey : y.1 ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel V y.1
  have hn : ∀ᶠ z in 𝓝 y, (z : S4 × PatchedModel n).1 ∈ e.baseSet :=
    hProj.continuous.continuousAt.eventually (e.open_baseSet.mem_nhds hey)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  change (e ⟨z.1, ∑ i : Fin n, f i z⟩).2 = ∑ i : Fin n, (e ⟨z.1, f i z⟩).2
  have hCoord (v : V z.1) : (e ⟨z.1, v⟩).2 = e.continuousLinearMapAt ℝ z.1 v :=
    (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz v).symm
  simp only [hCoord, map_sum]

end BundleProofs

run_cmd recordBoundary "WEIGHTED_INVERSE_AND_SUM_END"

theorem exists_twisted_patched_isometry_smooth :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∃ (n : ℕ) (a : Fin n → S4) (ρ : Fin n → S4 → ℝ),
    (∀ i : Fin n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
    (∀ i : Fin n, tsupport (ρ i) ⊆
      S4LocalTwistedCharts.plusBase E (a i) (a i) ∩ S4LocalTwistedCharts.minusBase E (a i) (a i)) ∧
    (∀ (i : Fin n) (p : S4), 0 ≤ ρ i p) ∧
    (∀ p : S4, (∑ i : Fin n, (ρ i p) ^ 2) = 1) ∧
    let index := Fin n × (Fin 2 × Fin 2);
    let model := EuclideanSpace ℂ index;
    let cp := fun (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) =>
      ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p);
    let cm := fun (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) =>
      ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p);
    ∃ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] model)
      (Jplus : (p : S4) → model →ₗ[ℂ] TwistedPlus E p)
      (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] model)
      (Jminus : (p : S4) → model →ₗ[ℂ] TwistedMinus E p),
      (∀ (p : S4) (z : TwistedPlus E p) (k : index),
        Iplus p z k = (ρ k.1 p : ℂ) * inner ℂ (cp k.1 k.2 p) z) ∧
      (∀ (p : S4) (y : model), Jplus p y = ∑ k : index,
        ((ρ k.1 p : ℂ) * y k) • cp k.1 k.2 p) ∧
      (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) ∧
      (∀ (p : S4) (z : TwistedPlus E p) (y : model),
        inner ℂ (Iplus p z) y = inner ℂ z (Jplus p y)) ∧
      (∀ (p : S4) (z : TwistedMinus E p) (k : index),
        Iminus p z k = (ρ k.1 p : ℂ) * inner ℂ (cm k.1 k.2 p) z) ∧
      (∀ (p : S4) (y : model), Jminus p y = ∑ k : index,
        ((ρ k.1 p : ℂ) * y k) • cm k.1 k.2 p) ∧
      (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) ∧
      (∀ (p : S4) (z : TwistedMinus E p) (y : model),
        inner ℂ (Iminus p z) y = inner ℂ z (Jminus p y)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  obtain ⟨n, a, ρ, hρ, hSupport, hNonneg, hSquares, Iplus, Jplus, Iminus, Jminus,
      hIplus, hJplus, hLeftPlus, hAdjPlus, hIminus, hJminus, hLeftMinus, hAdjMinus⟩ :=
    S4TwistedPatchedFiberIsometries.exists_twisted_patched_fiber_isometries E
  let Uplus (i : Fin n) := S4LocalTwistedCharts.plusBase E (a i) (a i)
  let Uminus (i : Fin n) := S4LocalTwistedCharts.minusBase E (a i) (a i)
  have hPopen (i : Fin n) : IsOpen (Uplus i) :=
    (S4LocalTwistedCharts.plusChart (a i)).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E (a i)).open_baseSet
  have hMopen (i : Fin n) : IsOpen (Uminus i) :=
    (S4LocalTwistedCharts.minusChart (a i)).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E (a i)).open_baseSet
  have hPsupp (i : Fin n) : tsupport (ρ i) ⊆ Uplus i := fun _ hp => (hSupport i hp).1
  have hMsupp (i : Fin n) : tsupport (ρ i) ⊆ Uminus i := fun _ hp => (hSupport i hp).2
  let cp (i : Fin n) (j : BlockIndex) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p)
  let cm (i : Fin n) (j : BlockIndex) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p)
  have hP (i : Fin n) :=
    S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E (a i) (a i)
  have hM (i : Fin n) :=
    S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E (a i) (a i)
  refine ⟨n, a, ρ, hρ, hSupport, hNonneg, hSquares, Iplus, Jplus, Iminus, Jminus,
    hIplus, hJplus, hLeftPlus, hAdjPlus, hIminus, hJminus, hLeftMinus, hAdjMinus,
    ?_, ?_, ?_, ?_⟩
  · exact patched_forward_smooth (V := TwistedPlus E) n ρ Uplus hρ hPsupp hPopen cp
      (fun i => (hP i).1) (fun p z => Iplus p z) hIplus
  · exact patched_inverse_smooth (V := TwistedPlus E) n ρ Uplus hρ hPsupp hPopen cp
      (fun i => (hP i).2) (fun p y => Jplus p y) hJplus
  · exact patched_forward_smooth (V := TwistedMinus E) n ρ Uminus hρ hMsupp hMopen cm
      (fun i => (hM i).1) (fun p z => Iminus p z) hIminus
  · exact patched_inverse_smooth (V := TwistedMinus E) n ρ Uminus hρ hMsupp hMopen cm
      (fun i => (hM i).2) (fun p y => Jminus p y) hJminus

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedPatchedIsometrySmooth
