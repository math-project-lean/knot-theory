import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactOrdinaryJetsReturnToTheActualH2Completion
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1245:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9cf7a5b10010_B1245_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
open KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing

private abbrev V := Model 4
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev BaseLp (Q : Set V) (F : Type*) [NormedAddCommGroup F] :=
  Lp F 2 ((volume : Measure V).restrict Q)
private abbrev JSlots (F : Type*) := F × (Fin 4 → F) × (Fin 4 → Fin 4 → F)
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_direction (i : Fin 4) : axis i = direction i := by
  ext j
  simp [axis, direction, EuclideanSpace.basisFun_apply]

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w : V) (x : V) : F := fderiv ℝ f x w

private theorem along_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w : V) : ContDiff ℝ ∞ (along f w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private def reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → F) : V →L[ℝ] F :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (a i)

private theorem reconstruct_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → F) (w : V) : reconstruct a w = ∑ i : Fin 4, w i • a i := by
  simp [reconstruct, ContinuousLinearMap.smulRight_apply]

private theorem reconstruct_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] F) (w : V) : reconstruct (fun i => A (direction i)) w = A w := by
  rw [reconstruct_apply, full_cover_linear_map_basis_expansion A w]
  simp only [axis_direction]

private theorem first_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w x : V) :
    reconstruct (fun i => along f (direction i) x) w = along f w x :=
  reconstruct_eq (fderiv ℝ f x) w

private theorem second_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w z x : V) :
    reconstruct (fun i => reconstruct
      (fun j => along (along f (direction j)) (direction i) x) z) w =
      along (along f z) w x := by
  have hv (a b : V) :
      along (along f b) a x = (fderiv ℝ (fderiv ℝ f) x a) b := by
    let ev := ContinuousLinearMap.apply ℝ F b
    have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact congrArg (fun L : V →L[ℝ] F => L a)
      (ev.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)).fderiv
  simp only [hv, reconstruct_eq]
  exact reconstruct_eq ((ContinuousLinearMap.apply ℝ F z).comp (fderiv ℝ (fderiv ℝ f) x)) w

private theorem ae_lp_add {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a b : Lp F 2 μ} {f g : V → F}
    (ha : (fun x => a x) =ᵐ[μ] f) (hb : (fun x => b x) =ᵐ[μ] g) :
    (fun x => (a + b) x) =ᵐ[μ] fun x => f x + g x :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem ae_lp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} {a : Lp F 2 μ} {f : V → F}
    (c : ℝ) (ha : (fun x => a x) =ᵐ[μ] f) :
    (fun x => (c • a) x) =ᵐ[μ] fun x => c • f x :=
  (Lp.coeFn_smul c a).trans (ha.fun_comp (fun z : F => c • z))

private theorem ae_lp_sum {I F : Type*} [Fintype I] [NormedAddCommGroup F]
    {μ : Measure V} (a : I → Lp F 2 μ) (f : I → V → F)
    (ha : ∀ i, (fun x => a i x) =ᵐ[μ] f i) :
    (fun x => (∑ i, a i) x) =ᵐ[μ] fun x => ∑ i, f i x :=
  (Lp.coeFn_finsetSum _ a).trans <| by
    have hh : ∀ᵐ x ∂μ, ∀ i, a i x = f i x := ae_all_iff.mpr ha
    filter_upwards [hh] with x hx
    simp only [Finset.sum_apply, hx]

private theorem ae_lp_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (a : Fin 4 → Lp F 2 μ) (f : Fin 4 → V → F)
    (ha : ∀ i, (fun x => a i x) =ᵐ[μ] f i) (w : V) :
    (fun x => (reconstruct a w) x) =ᵐ[μ] fun x => reconstruct (fun i => f i x) w := by
  simp only [reconstruct_apply]
  exact ae_lp_sum _ _ (fun i => ae_lp_smul (w i) (ha i))

private def scalarMultiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (a : V → ℝ) (hm : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    Lp F 2 μ →L[ℝ] Lp F 2 μ := by
  have hb' (f : Lp F 2 μ) : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖f x‖ :=
    hb.mono fun x hx => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  let h (f : Lp F 2 μ) : MemLp (fun x => a x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f)) (hb' f)
  let lin : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun f => (h f).toLp (fun x => a x • f x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(h (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          (h f).coeFn_toLp, (h g).coeFn_toLp,
          Lp.coeFn_add ((h f).toLp (fun x => a x • f x)) ((h g).toLp (fun x => a x • g x))]
          with x hfg hx hf hg hadd
        change ((h (f + g)).toLp _) x = _
        rw [hfg, hadd]
        change a x • (f + g) x = ((h f).toLp _) x + ((h g).toLp _) x
        rw [hf, hg, show (f + g) x = f x + g x from hx, smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(h (c • f)).coeFn_toLp, Lp.coeFn_smul c f, (h f).coeFn_toLp,
          Lp.coeFn_smul c ((h f).toLp (fun x => a x • f x))]
          with x hcf hx hf hc
        change ((h (c • f)).toLp _) x = (c • (h f).toLp _) x
        rw [hcf, hc]
        change a x • (c • f) x = c • ((h f).toLp _) x
        rw [show (c • f) x = c • f x from hx, hf, smul_smul, smul_smul, mul_comm] }
  refine lin.mkContinuous M fun f => ?_
  change ‖(h f).toLp _‖ ≤ M * ‖f‖
  rw [Lp.norm_def, eLpNorm_congr_ae (h f).coeFn_toLp, Lp.norm_def]
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h f).aestronglyMeasurable (hb' f) 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hnorm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

private theorem scalarMultiplier_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} (a : V → ℝ) (hm : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) (f : Lp F 2 μ) :
    (fun x => scalarMultiplier a hm hM hb f x) =ᵐ[μ] fun x => a x • f x := by
  let h : MemLp (fun x => a x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f))
      (hb.mono fun x hx => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  change (fun x => h.toLp _ x) =ᵐ[μ] _
  exact h.coeFn_toLp

private theorem has_scalar_bound {Q : Set V} (hQ : IsCompact Q) (a : V → ℝ) (ha : Continuous a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂((volume : Measure V).restrict Q), ‖a x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hx
  exact (hM x hx).trans (le_max_left _ _)

private def multiplyOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) (a : V → ℝ) (ha : Continuous a) :
    BaseLp Q F →L[ℝ] BaseLp Q F :=
  scalarMultiplier a ha.aestronglyMeasurable (has_scalar_bound hQ a ha).choose_spec.1
    (has_scalar_bound hQ a ha).choose_spec.2

private theorem multiplyOn_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) (a : V → ℝ) (ha : Continuous a) {f : BaseLp Q F}
    {g : V → F} (hg : (fun x => f x) =ᵐ[(volume : Measure V).restrict Q] g) :
    (fun x => multiplyOn hQ a ha f x) =ᵐ[(volume : Measure V).restrict Q] fun x => a x • g x := by
  exact (scalarMultiplier_read a _ _ _ f).trans (hg.mono fun x hx => congrArg (a x • ·) hx)

run_cmd recordBoundary "MEASURED_FINITE_SLOT_OPERATIONS_CHECKED"



private def pack {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : JSlots (H →L[ℝ] F)) :
    H →L[ℝ] JSlots F :=
  a.1.prod ((ContinuousLinearMap.pi a.2.1).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (a.2.2 i)))

private def projections (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    JSlots (JSlots F →L[ℝ] F) :=
  let fst := ContinuousLinearMap.fst ℝ F ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
  let snd := ContinuousLinearMap.snd ℝ F ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
  let first := (ContinuousLinearMap.fst ℝ (Fin 4 → F) (Fin 4 → Fin 4 → F)).comp snd
  let second := (ContinuousLinearMap.snd ℝ (Fin 4 → F) (Fin 4 → Fin 4 → F)).comp snd
  ⟨fst, fun i => (ContinuousLinearMap.proj i).comp first,
    fun i j => (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp second)⟩

private theorem apply_reconstruct {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → H →L[ℝ] F) (w : V) (y : H) :
    reconstruct a w y = reconstruct (fun i => a i y) w := by
  simp [reconstruct_apply]

private theorem reconstruct_map {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (k : F →L[ℝ] G)
    (a : Fin 4 → F) (w : V) : reconstruct (fun i => k (a i)) w = k (reconstruct a w) := by
  simp only [reconstruct_apply, map_sum, map_smul]

private def measuredJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) (f : V → F) (y : JSlots (Lp F 2 μ)) : Prop :=
  (fun x => y.1 x) =ᵐ[μ] f ∧
  (∀ i, (fun x => y.2.1 i x) =ᵐ[μ] along f (direction i)) ∧
  (∀ i j, (fun x => y.2.2 i j x) =ᵐ[μ] along (along f (direction j)) (direction i))

private theorem along_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F} (hf : ContDiff ℝ ∞ f)
    (k : F →L[ℝ] G) (w x : V) : along (k ∘ f) w x = k (along f w x) := by
  have hh := (k.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun a : V →L[ℝ] G => a w) hh

private def affineBack (L : V ≃L[ℝ] V) (x0 x : V) : V := L.symm (x - x0)

private theorem affineBack_smooth (L : V ≃L[ℝ] V) (x0 : V) :
    ContDiff ℝ ∞ (affineBack L x0) :=
  L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem along_back {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (L : V ≃L[ℝ] V) (x0 w x : V) :
    along (f ∘ affineBack L x0) w x = along f (L.symm w) (affineBack L x0 x) := by
  have hback : HasFDerivAt (affineBack L x0) L.symm.toContinuousLinearMap x :=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x0)
  have hh := (((hf.differentiable (by simp) (affineBack L x0 x)).hasFDerivAt).comp x hback).fderiv
  exact congrArg (fun a : V →L[ℝ] F => a w) hh

private theorem along_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w x : V) :
    along (fun y => f y + g y) w x = along f w x + along g w x := by
  change fderiv ℝ (f + g) x w = _
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem along_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {a : V → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (w x : V) :
    along (fun y => a y • f y) w x = a x • along f w x + along a w x • f x := by
  change fderiv ℝ (a • f) x w = _
  rw [fderiv_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp [along]

private def composeSlots {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (read : H →L[ℝ] F) (L : V ≃L[ℝ] V) :
    JSlots H →L[ℝ] JSlots F :=
  let p := projections H
  let a := fun i => read.comp (p.2.1 i)
  let b := fun i j => read.comp (p.2.2 i j)
  pack ⟨read.comp p.1, fun i => reconstruct a (L.symm (direction i)),
    fun i j => reconstruct (fun k => reconstruct (b k) (L.symm (direction j)))
      (L.symm (direction i))⟩

private theorem composeSlots_read {H F G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure V} (read : H →L[ℝ] Lp G 2 μ) (L : V ≃L[ℝ] V) (x0 : V)
    (out : F →L[ℝ] G) {v : V → F} (hv : ContDiff ℝ ∞ v) (y : JSlots H)
    (h0 : (fun x => read y.1 x) =ᵐ[μ] (out ∘ v ∘ affineBack L x0))
    (h1 : ∀ i, (fun x => read (y.2.1 i) x) =ᵐ[μ]
      (out ∘ along v (direction i) ∘ affineBack L x0))
    (h2 : ∀ i j, (fun x => read (y.2.2 i j) x) =ᵐ[μ]
      (out ∘ along (along v (direction j)) (direction i) ∘ affineBack L x0)) :
    measuredJets μ (out ∘ v ∘ affineBack L x0) (composeSlots read L y) := by
  have chain1 (w x : V) : along (out ∘ v ∘ affineBack L x0) w x =
      out (along v (L.symm w) (affineBack L x0 x)) := by
    rw [along_linear (hv.comp (affineBack_smooth L x0)), along_back hv]
  have chain2 (w z x : V) : along (along (out ∘ v ∘ affineBack L x0) z) w x =
      out (along (along v (L.symm z)) (L.symm w) (affineBack L x0 x)) := by
    rw [show along (out ∘ v ∘ affineBack L x0) z =
      out ∘ along v (L.symm z) ∘ affineBack L x0 from funext (chain1 z)]
    rw [along_linear ((along_smooth hv _).comp (affineBack_smooth L x0)),
      along_back (along_smooth hv _)]
  refine ⟨h0, ?_, ?_⟩
  · intro i
    change (fun x => reconstruct (fun k => read.comp ((projections H).2.1 k))
      (L.symm (direction i)) y x) =ᵐ[μ] _
    rw [apply_reconstruct]
    have hh := ae_lp_reconstruct (fun k => read (y.2.1 k))
      (fun k => out ∘ along v (direction k) ∘ affineBack L x0) h1 (L.symm (direction i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    change reconstruct (fun k => out (along v (direction k) (affineBack L x0 x)))
      (L.symm (direction i)) = _
    rw [chain1, reconstruct_map, first_reconstruct]
  · intro i j
    change (fun x => reconstruct (fun k => reconstruct
      (fun l => read.comp ((projections H).2.2 k l)) (L.symm (direction j)))
        (L.symm (direction i)) y x) =ᵐ[μ] _
    rw [apply_reconstruct]
    simp only [apply_reconstruct]
    have hh := ae_lp_reconstruct
      (fun k => reconstruct (fun l => read (y.2.2 k l)) (L.symm (direction j)))
      (fun k x => reconstruct (fun l => out (along (along v (direction l)) (direction k)
        (affineBack L x0 x))) (L.symm (direction j)))
      (fun k => ae_lp_reconstruct _ _ (h2 k) _) (L.symm (direction i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    rw [chain2]
    simp only [reconstruct_map, second_reconstruct hv]

private def cutoffSlots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Set V}
    (hQ : IsCompact Q) (chi : V → ℝ) (hChi : ContDiff ℝ ∞ chi) :
    JSlots (BaseLp Q F) →L[ℝ] JSlots (BaseLp Q F) :=
  let m0 : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ chi hChi.continuous
  let m1 (i : Fin 4) : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ
    (along chi (direction i)) (along_smooth hChi _).continuous
  let m2 (i j : Fin 4) : BaseLp Q F →L[ℝ] BaseLp Q F := multiplyOn hQ
    (along (along chi (direction j)) (direction i)) (along_smooth (along_smooth hChi _) _).continuous
  let p := projections (BaseLp Q F)
  pack ⟨m0.comp p.1, fun i => m0.comp (p.2.1 i) + (m1 i).comp p.1,
    fun i j => m0.comp (p.2.2 i j) + (m1 i).comp (p.2.1 j) +
      ((m1 j).comp (p.2.1 i) + (m2 i j).comp p.1)⟩

private theorem cutoffSlots_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi)
    {f : V → F} (hf : ContDiff ℝ ∞ f) {y : JSlots (BaseLp Q F)}
    (hy : measuredJets ((volume : Measure V).restrict Q) f y) :
    measuredJets ((volume : Measure V).restrict Q) (fun x => chi x • f x)
      (cutoffSlots hQ chi hChi y) := by
  have hFirst (i : Fin 4) : along (fun x => chi x • f x) (direction i) =
      fun x => chi x • along f (direction i) x + along chi (direction i) x • f x :=
    funext (along_mul hChi hf _)
  have a0 {u : BaseLp Q F} {w : V → F}
      (hw : (fun x => u x) =ᵐ[(volume : Measure V).restrict Q] w) :=
    multiplyOn_read hQ chi hChi.continuous hw
  have a1 (i : Fin 4) {u : BaseLp Q F} {w : V → F}
      (hw : (fun x => u x) =ᵐ[(volume : Measure V).restrict Q] w) :=
    multiplyOn_read hQ (along chi (direction i)) (along_smooth hChi _).continuous hw
  have a2 (i j : Fin 4) {u : BaseLp Q F} {w : V → F}
      (hw : (fun x => u x) =ᵐ[(volume : Measure V).restrict Q] w) :=
    multiplyOn_read hQ (along (along chi (direction j)) (direction i))
      (along_smooth (along_smooth hChi _) _).continuous hw
  refine ⟨a0 hy.1, ?_, ?_⟩
  · intro i
    rw [hFirst]
    exact ae_lp_add (a0 (hy.2.1 i)) (a1 i hy.1)
  · intro i j
    rw [hFirst j]
    have hCalc (x : V) : along (fun x => chi x • along f (direction j) x +
        along chi (direction j) x • f x) (direction i) x =
      (chi x • along (along f (direction j)) (direction i) x +
        along chi (direction i) x • along f (direction j) x) +
      (along chi (direction j) x • along f (direction i) x +
        along (along chi (direction j)) (direction i) x • f x) := by
      have hL : ContDiff ℝ ∞ (fun x => chi x • along f (direction j) x) :=
        hChi.smul (along_smooth hf _)
      have hR : ContDiff ℝ ∞ (fun x => along chi (direction j) x • f x) :=
        (along_smooth hChi _).smul hf
      exact (along_add hL hR (direction i) x).trans
        (congrArg₂ (· + ·) (along_mul hChi (along_smooth hf (direction j)) (direction i) x)
          (along_mul (along_smooth hChi (direction j)) hf (direction i) x))
    refine (ae_lp_add (ae_lp_add (a0 (hy.2.2 i j)) (a1 i (hy.2.1 j)))
      (ae_lp_add (a1 j (hy.2.1 i)) (a2 i j hy.1))).trans ?_
    exact Filter.Eventually.of_forall fun x => (hCalc x).symm

private theorem support_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hs : tsupport chi ⊆ Q)
    (f : V → F) : tsupport (fun x => chi x • f x) ⊆ Q := by
  apply closure_minimal _ hQ.isClosed
  intro x hx
  apply hs
  apply subset_closure
  intro he
  exact hx (show chi x • f x = 0 by change chi x = 0 at he; rw [he, zero_smul])

run_cmd recordBoundary "AFFINE_AND_CUTOFF_JET_FORMULAS_CHECKED"

private def mapMeasured {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : Measure V) (out : F →L[ℝ] G)
    (read : H →L[ℝ] Lp F 2 μ) : H →L[ℝ] Lp G 2 μ :=
  (out.compLpL 2 μ).comp read

private theorem mapMeasured_ae {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : Measure V) (out : F →L[ℝ] G)
    (read : H →L[ℝ] Lp F 2 μ) (h : H) {f : V → F} (hf : (fun x => read h x) =ᵐ[μ] f) :
    (fun x => mapMeasured μ out read h x) =ᵐ[μ] out ∘ f :=
  (out.coeFn_compLpL (read h)).trans (hf.fun_comp out)

private theorem exactAffineCoe {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    {μ : Measure A} {Q : Set V} {chart : A → V} {inv : V → A} {mass : ℝ}
    (hm : 0 < mass) (hEmb : MeasurableEmbedding chart)
    (hMP : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • (volume : Measure V).restrict Q))
    (hLeft : ∀ z, inv (chart z) = z)
    {a : A → F} {f : A → F} (ha : a =ᵐ[μ] f) :
    (fun x => a (inv x)) =ᵐ[(volume : Measure V).restrict Q] fun x => f (inv x) := by
  have hsource : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q),
      a (inv (chart z)) = f (inv (chart z)) :=
    (ae_restrict_of_ae ha).mono fun z hz => by simpa only [hLeft z] using hz
  have htarget := (hEmb.ae_map_iff (p := fun x => a (inv x) = f (inv x))).2 hsource
  rw [hMP.map_eq, Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal mass ≠ 0)] at htarget
  exact htarget

private theorem measureSlotTendsto {H : Type*} [NormedAddCommGroup H]
    {U : ℕ → H} {U1 : Fin 4 → ℕ → H} {U2 : Fin 4 → Fin 4 → ℕ → H}
    {y : JSlots H} (h0 : Tendsto U atTop (𝓝 y.1))
    (h1 : ∀ i, Tendsto (U1 i) atTop (𝓝 (y.2.1 i)))
    (h2 : ∀ i j, Tendsto (U2 i j) atTop (𝓝 (y.2.2 i j))) :
    Tendsto (fun n => (U n, (fun i => U1 i n), fun i j => U2 i j n)) atTop (𝓝 y) :=
  h0.prodMk_nhds ((tendsto_pi_nhds.mpr h1).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h2 i))))

run_cmd recordBoundary "SAME_HAAR_READ_AND_JOINT_SLOT_CONVERGENCE_CHECKED"

private theorem composeSlots_formula {H F G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure V} (read : H →L[ℝ] Lp G 2 μ) (L : V ≃L[ℝ] V)
    (out : F →L[ℝ] G) (y : JSlots H)
    (v0 : V → F) (v1 : Fin 4 → V → F) (v2 : Fin 4 → Fin 4 → V → F)
    (h0 : (fun x => read y.1 x) =ᵐ[μ] out ∘ v0)
    (h1 : ∀ i, (fun x => read (y.2.1 i) x) =ᵐ[μ] out ∘ v1 i)
    (h2 : ∀ i j, (fun x => read (y.2.2 i j) x) =ᵐ[μ] out ∘ v2 i j) :
    let z := composeSlots read L y
    (fun x => z.1 x) =ᵐ[μ] out ∘ v0 ∧
    (∀ i, (fun x => z.2.1 i x) =ᵐ[μ] fun x =>
      out (∑ k : Fin 4, (L.symm (direction i)).ofLp k • v1 k x)) ∧
    ∀ i j, (fun x => z.2.2 i j x) =ᵐ[μ] fun x =>
      out (∑ k : Fin 4, ∑ l : Fin 4,
        ((L.symm (direction i)).ofLp k * (L.symm (direction j)).ofLp l) • v2 k l x) := by
  refine ⟨h0, ?_, ?_⟩
  · intro i
    change (fun x => reconstruct (fun k => read.comp ((projections H).2.1 k))
      (L.symm (direction i)) y x) =ᵐ[μ] _
    rw [apply_reconstruct]
    have hh := ae_lp_reconstruct (fun k => read (y.2.1 k)) (fun k => out ∘ v1 k)
      h1 (L.symm (direction i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    change reconstruct (fun k => out (v1 k x)) (L.symm (direction i)) = _
    rw [reconstruct_map, reconstruct_apply]
  · intro i j
    change (fun x => reconstruct (fun k => reconstruct
      (fun l => read.comp ((projections H).2.2 k l)) (L.symm (direction j)))
        (L.symm (direction i)) y x) =ᵐ[μ] _
    rw [apply_reconstruct]
    simp only [apply_reconstruct]
    have hh := ae_lp_reconstruct
      (fun k => reconstruct (fun l => read (y.2.2 k l)) (L.symm (direction j)))
      (fun k x => reconstruct (fun l => out (v2 k l x)) (L.symm (direction j)))
      (fun k => ae_lp_reconstruct _ _ (h2 k) _) (L.symm (direction i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [reconstruct_apply, Finset.smul_sum, smul_smul, map_sum, map_smul]

private theorem cutoffSlots_formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ} (hc : ContDiff ℝ ∞ chi)
    (y : JSlots (BaseLp Q F)) (f : V → F) (a : Fin 4 → V → F) (b : Fin 4 → Fin 4 → V → F)
    (h0 : (fun z => y.1 z) =ᵐ[(volume : Measure V).restrict Q] f)
    (h1 : ∀ i, (fun z => y.2.1 i z) =ᵐ[(volume : Measure V).restrict Q] a i)
    (h2 : ∀ i j, (fun z => y.2.2 i j z) =ᵐ[(volume : Measure V).restrict Q] b i j) :
    let μ := (volume : Measure V).restrict Q
    let v := cutoffSlots hQ chi hc y
    (fun z => v.1 z) =ᵐ[μ] (fun z => chi z • f z) ∧
      (∀ i, (fun z => v.2.1 i z) =ᵐ[μ]
        (fun z => chi z • a i z + along chi (direction i) z • f z)) ∧
      ∀ i j, (fun z => v.2.2 i j z) =ᵐ[μ]
        (fun z => chi z • b i j z + along chi (direction i) z • a j z +
          (along chi (direction j) z • a i z + along (along chi (direction j)) (direction i) z • f z)) := by
  let μ := (volume : Measure V).restrict Q
  have m0 {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ chi hc.continuous hw
  have m1 (i : Fin 4) {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ (along chi (direction i)) (along_smooth hc _).continuous hw
  have m2 (i j : Fin 4) {u : BaseLp Q F} {w : V → F} (hw : (fun x => u x) =ᵐ[μ] w) :=
    multiplyOn_read hQ (along (along chi (direction j)) (direction i))
      (along_smooth (along_smooth hc _) _).continuous hw
  refine ⟨m0 h0, fun i => ae_lp_add (m0 (h1 i)) (m1 i h0), ?_⟩
  intro i j
  exact ae_lp_add (ae_lp_add (m0 (h2 i j)) (m1 i (h1 j)))
    (ae_lp_add (m1 j (h1 i)) (m2 i j h0))

run_cmd recordBoundary "LITERAL_MEASURED_AFFINE_AND_CUTOFF_FORMULAS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_regular_periodic_H2_solution_returns_through_its_actual_compact_cutoff :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let tr := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let decode := fun y : W0 =>
      ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j;
    let fromLocal := fun (f : V → W0) (q : P) =>
      @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
        (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let muHaar := (volume : Measure V).restrict Q;
      let Pq := c.source ∩ c ⁻¹' Q;
      let L := Lp W0 2 muHaar;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let Jnative := ASDDomains.JetSpace μ 0 2;
      let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
      let Local := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      let Good := fun f : V → W0 => ContDiff ℝ ∞ f ∧ tsupport f ⊆ Q;
      let JetRel := fun (f : V → W0) (y : Local) =>
        (fun z : V => y.1 z) =ᵐ[muHaar] f ∧
        (∀ i, (fun z : V => y.2.1 i z) =ᵐ[muHaar] fun z => fderiv ℝ f z (dir i)) ∧
        (∀ i j, (fun z : V => y.2.2 i j z) =ᵐ[muHaar]
          fun z => fderiv ℝ (fun x => fderiv ℝ f x (dir j)) z (dir i));
      let Z := (Submodule.span ℝ {y : Local | ∃ f, Good f ∧ JetRel f y}).topologicalClosure;
      ∀ r : ℕ,
      let A := EuclideanSpace ℝ (Fin r);
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let Tor := UnitAddTorus (Fin 4);
      let muT := (volume : Measure Tor);
      let H := Lp A 2 muT;
      let LC := Lp ℂ 2 muT;
      let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
      let coeff := fun k : Fin r =>
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
      let q := fun m : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (m i : ℝ)^2;
      let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : Model 4);
      let box : Set (Model 4) := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      ∀ (ads : A ≃ₗᵢ[ℝ] W0) (x0 : Model 4) (Laff : Model 4 ≃L[ℝ] Model 4),
        let coord := fun x : Model 4 => x0 + Laff x;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        0 < jac → Measure.map coord (volume : Measure (Model 4)) = ENNReal.ofReal jac⁻¹ • volume →
        Q ⊆ coord '' box →
        let chart := coord ∘ physRead;
        let chartInv := fun x : V => fun i : Fin 4 =>
          ((((Laff.symm (x - x0)).ofLp i) / (2 * Real.pi) : ℝ) : UnitAddCircle);
        ∀ (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let dχ := fun x (u : V) => fderiv ℝ χ x u;
          let ddχ := fun x (u v : V) => fderiv ℝ (fun y => dχ y v) x u;
          let c0 := fun (f : H) (x : V) => ads (J0 f (chartInv x));
          let c1 := fun (f : H) (x u : V) =>
            ads (∑ i : Fin 4, (Laff.symm u).ofLp i • D i f (chartInv x));
          let c2 := fun (f : H) (x u v : V) =>
            ads (∑ i : Fin 4, ∑ j : Fin 4,
              ((Laff.symm u).ofLp i * (Laff.symm v).ofLp j) • T i j f (chartInv x));
          (∀ x : V, x ∈ Q → chart (chartInv x) = x) ∧
          ∃ (jetRead : H →L[ℝ] Z) (R : Z →L[ℝ] Jnative),
            (∀ f : H, (fun x : V => (jetRead f).val.1 x) =ᵐ[muHaar] fun x => χ x • c0 f x) ∧
            (∀ (f : H) (i : Fin 4), (fun x : V => (jetRead f).val.2.1 i x) =ᵐ[muHaar]
              fun x => χ x • c1 f x (dir i) + dχ x (dir i) • c0 f x) ∧
            (∀ (f : H) (i j : Fin 4), (fun x : V => (jetRead f).val.2.2 i j x) =ᵐ[muHaar]
              fun x => χ x • c2 f x (dir i) (dir j) +
                dχ x (dir i) • c1 f x (dir j) +
                (dχ x (dir j) • c1 f x (dir i) + ddχ x (dir i) (dir j) • c0 f x)) ∧
            (∀ (y : Z) (f : V → W0), Good f → JetRel f y.val →
              ∃ x : Core, (∀ p v, x.val.val p v = fromLocal f p) ∧
                R y = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 x) ∧
            ∃ Rnative : H →L[ℝ] Jnative,
              Rnative = R.comp jetRead ∧
              (∀ f : H, Rnative f ∈ Xnative) ∧
              ∀ (f : H) (k : Fin 3),
                (fun p : P => Rnative f k p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0


:= by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom hAdj hTan a
    Vphys c tr U I0 W0 bF decode fromLocal Q hQ hQU μQ Pq L dir Core Native Xnative Local Good JetRel Z
  obtain ⟨_, _, _, restore, hImage, hSupport, hCore⟩ :=
    OriginalASDRegularCompactOrdinaryJetsReturnToTheActualH2Completion.the_same_regular_compact_ordinary_jets_have_a_bounded_native_H2_return
      S hGeom hAdj hTan a Q hQ hQU
  run_tac liftM (recordBoundary "EXACT_B1238_CORE_AND_ALL_NATIVE_SUPPORT_LAWS")
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro r ads x0 Laff hjac hvol hBox chi hChi hChiQ J0 D T hJ hD hT
  let Tor := UnitAddTorus (Fin 4)
  let μT := (volume : Measure Tor)
  let H := Lp (Color r) 2 μT
  let xPhys (z : Tor) : V := WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let coord (x : V) : V := x0 + Laff x
  let chart := coord ∘ xPhys
  let chartInv (x : V) : Tor := fun i => ((affineBack Laff x0 x).ofLp i / (2 * Real.pi) : ℝ)
  let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|
  let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹
  have hQbox : Q ⊆ coord '' {y : V | ∀ i : Fin 4, y.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hBox hx
    exact ⟨y, fun i => ⟨(hy i).1, (hy i).2.le⟩, rfl⟩
  obtain ⟨hEmb, hMP, hLeft, hRight, read, _, hRead, _⟩ :=
    actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      (Color r) x0 Laff hjac hvol Q hQ hQbox
  have hEmb' : MeasurableEmbedding chart := hEmb
  have hMP' : MeasurePreserving chart (μT.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • μQ) := hMP
  have hLeft' (z : Tor) : chartInv (chart z) = z := hLeft z
  have hRight' (x : V) (hx : x ∈ Q) : chart (chartInv x) = x := hRight x hx
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  have hBack (x : V) (hx : x ∈ Q) : xPhys (chartInv x) = affineBack Laff x0 x := by
    have he : x0 + Laff (xPhys (chartInv x)) = x := hRight' x hx
    have hEq := congrArg (fun y : V => Laff.symm (y - x0)) he
    simpa only [add_sub_cancel_left, Laff.symm_apply_apply, affineBack] using hEq
  run_tac liftM (recordBoundary "EXACT_B1174_MEASURED_HAAR_AND_BOTH_AFFINE_INVERSES")
  let out : Color r →L[ℝ] W0 := ads.toLinearIsometry.toContinuousLinearMap
  let readColor : H →L[ℝ] Lp (Color r) 2 μQ := read
  let readW0 : H →L[ℝ] Lp W0 2 μQ := mapMeasured μQ out readColor
  have hReadColor (f : H) : (fun x => readColor f x) =ᵐ[μQ] fun x => f (chartInv x) := hRead f
  have hW0 (f : H) (w : V → Color r)
      (hf : (fun z : Tor => f z) =ᵐ[μT] fun z => w (xPhys z)) :
      (fun x => readW0 f x) =ᵐ[μQ] out ∘ w ∘ affineBack Laff x0 := by
    have hx := exactAffineCoe hm hEmb' hMP' hLeft' hf
    have hy : (fun x => readColor f x) =ᵐ[μQ] fun x => w (xPhys (chartInv x)) :=
      (hReadColor f).trans hx
    have hz : (fun x => readColor f x) =ᵐ[μQ] w ∘ affineBack Laff x0 := by
      refine hy.trans ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hx
      exact congrArg w (hBack x hx)
    exact mapMeasured_ae μQ out readColor f hz
  let transform : JSlots H →L[ℝ] Local :=
    (cutoffSlots hQ chi hChi).comp (composeSlots readW0 Laff)
  let target : H →L[ℝ] Local := transform.comp (pack (⟨J0, D, T⟩ : JSlots (H →L[ℝ] H)))
  let cut (v : V → Color r) : V → W0 := fun x => chi x • out (v (affineBack Laff x0 x))
  have precise (v : V → Color r) (hv : ContDiff ℝ ∞ v) (y : JSlots H)
      (h0 : (fun z : Tor => y.1 z) =ᵐ[μT] fun z => v (xPhys z))
      (h1 : ∀ i, (fun z : Tor => y.2.1 i z) =ᵐ[μT] fun z => along v (direction i) (xPhys z))
      (h2 : ∀ i j, (fun z : Tor => y.2.2 i j z) =ᵐ[μT]
        fun z => along (along v (direction j)) (direction i) (xPhys z)) :
      Good (cut v) ∧ JetRel (cut v) (transform y) := by
    have hSmooth : ContDiff ℝ ∞ (out ∘ v ∘ affineBack Laff x0) :=
      out.contDiff.comp (hv.comp (affineBack_smooth Laff x0))
    have ha := composeSlots_read readW0 Laff x0 out hv y (hW0 _ _ h0)
      (fun i => hW0 _ _ (h1 i)) (fun i j => hW0 _ _ (h2 i j))
    exact ⟨⟨hChi.smul hSmooth, support_cutoff hQ hChiQ (out ∘ v ∘ affineBack Laff x0)⟩,
      cutoffSlots_read hQ hChi hSmooth ha⟩
  run_tac liftM (recordBoundary "SAME_SMOOTH_FOURIER_CORES_WITH_ACTUAL_REGULAR_CUTOFF_JETS")
  let Rep : Set Local := {y | ∃ f, Good f ∧ JetRel f y}
  have belongs {y : Local} (hy : y ∈ Rep) : y ∈ Z :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span hy)
  have hTarget (f : H) : target f ∈ Z := by
    obtain ⟨v, V0, V1, V2, hv, h0, h1, h2, _, t0, t1, t2⟩ :=
      the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
        r J0 D T hJ hD hT f
    let seq (n : ℕ) : JSlots H := ⟨V0 n, fun i => V1 i n, fun i j => V2 i j n⟩
    have ht : Tendsto seq atTop (𝓝 (⟨J0 f, fun i => D i f, fun i j => T i j f⟩ : JSlots H)) :=
      measureSlotTendsto t0 t1 t2
    have hs (n : ℕ) : transform (seq n) ∈ Z := by
      have h := precise (v n) (hv n).1 (seq n) (h0 n) (fun i => h1 i n) (fun i j => h2 i j n)
      exact belongs ⟨cut (v n), h⟩
    exact (Submodule.span ℝ Rep).isClosed_topologicalClosure.mem_of_tendsto
      ((transform.continuous.tendsto (⟨J0 f, fun i => D i f, fun i j => T i j f⟩ : JSlots H)).comp ht)
      (Filter.Eventually.of_forall hs)
  let jetRead : H →L[ℝ] Z := target.codRestrict Z hTarget
  run_tac liftM (recordBoundary "ACTUAL_B1149_SIMULTANEOUS_21_LIMITS_IN_THE_B1238_CLOSED_GRAPH")
  have hLiteral (f : H) : (fun x => readW0 f x) =ᵐ[μQ] out ∘ (fun x => f (chartInv x)) :=
    mapMeasured_ae μQ out readColor f (hReadColor f)
  let rows (f : H) : JSlots H := ⟨J0 f, fun i => D i f, fun i j => T i j f⟩
  have affine (f : H) := composeSlots_formula readW0 Laff out (rows f) (fun x => J0 f (chartInv x))
    (fun i x => D i f (chartInv x)) (fun i j x => T i j f (chartInv x))
    (hLiteral (J0 f)) (fun i => hLiteral (D i f)) (fun i j => hLiteral (T i j f))
  have formula (f : H) := cutoffSlots_formula hQ hChi (composeSlots readW0 Laff (rows f)) _ _ _
    (affine f).1 (affine f).2.1 (affine f).2.2
  refine ⟨hRight', jetRead, restore, ?_, ?_, ?_, hCore, ?_⟩
  · intro f
    exact (formula f).1
  · intro f i
    exact (formula f).2.1 i
  · intro f i j
    exact (formula f).2.2 i j
  · exact ⟨restore.comp jetRead, rfl, fun f => (hImage (jetRead f)).1,
      fun f k => hSupport (jetRead f) k⟩
  run_tac liftM (recordBoundary "LITERAL_RETURN_AND_THREE_NATIVE_OUTSIDE_ZERO_SLOTS")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff
