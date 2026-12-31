import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyPrimalRowsUnderItsUnitaryDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyGramAndInversePreserveItsFullWeakGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators


noncomputable section
open Set Filter MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace Manifold
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint

section AbstractBody

variable {X F : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def dirOp (d : Fin 4 → X) (j : Fin 4) (v : X → F) (x : X) : F :=
  fderiv ℝ v x (d j)

private def IsTest (O : Set X) (v : X → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O

private def adjointL : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  (ContinuousLinearMap.adjoint :
    (F →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] F)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem flat_isFiniteMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {O : Set X} (hOc : IsCompact (closure O)) :
    IsFiniteMeasure (μ.restrict O) :=
  isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hOc.measure_lt_top).ne

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace F] in
private theorem bounded_mul_on_window (μ : Measure X) {U O : Set X} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOU : closure O ⊆ U) {M : X → F →L[ℝ] F}
    (hM : ContinuousOn M U) :
    ∃ T : Lp F 2 (μ.restrict O) →L[ℝ] Lp F 2 (μ.restrict O),
      ∀ u : Lp F 2 (μ.restrict O),
        (fun x : X => T u x) =ᵐ[μ.restrict O] fun x => M x (u x) := by
  let flat := μ.restrict O
  obtain ⟨b, hb⟩ := hOc.exists_bound_of_continuousOn (hM.mono hOU)
  let B : ℝ := max b 0
  have hB : ∀ x ∈ O, ‖M x‖ ≤ B := fun x hx =>
    (hb x (subset_closure hx)).trans (le_max_left _ _)
  have hMO : ContinuousOn M O := hM.mono (subset_closure.trans hOU)
  have hpt (u : Lp F 2 flat) : ∀ᵐ x ∂flat, ‖M x (u x)‖ ≤ B * ‖u x‖ := by
    filter_upwards [self_mem_ae_restrict (μ := μ) hO.measurableSet] with x hx
    exact ((M x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
  have hm (u : Lp F 2 flat) : MemLp (fun x => M x (u x)) 2 flat :=
    (Lp.memLp u).of_le_mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hMO.aestronglyMeasurable hO.measurableSet).prodMk (Lp.aestronglyMeasurable u)))
      (hpt u)
  let L : Lp F 2 flat →ₗ[ℝ] Lp F 2 flat :=
    { toFun := fun u => (hm u).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(hm (u + v)).coeFn_toLp, (hm u).coeFn_toLp, (hm v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((hm u).toLp _) ((hm v).toLp _)] with x huv hu hv h1 h2
        change (hm (u + v)).toLp _ x = (((hm u).toLp _) + ((hm v).toLp _)) x
        rw [huv, h2, Pi.add_apply, hu, hv, h1, Pi.add_apply, map_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(hm (c • u)).coeFn_toLp, (hm u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((hm u).toLp _)] with x hcu hu h1 h2
        change (hm (c • u)).toLp _ x = (c • (hm u).toLp _) x
        rw [hcu, h2, Pi.smul_apply, hu, h1, Pi.smul_apply, map_smul] }
  have hnorm (u : Lp F 2 flat) : ‖L u‖ ≤ B * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(hm u).coeFn_toLp, hpt u] with x hx hpx
    change ‖(hm u).toLp _ x‖ ≤ B * ‖u x‖
    rwa [hx]
  exact ⟨L.mkContinuous B hnorm, fun u => (hm u).coeFn_toLp⟩

omit [CompleteSpace F] in
private theorem test_memLp (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {O : Set X} (hOc : IsCompact (closure O)) {v : X → F}
    (hv : IsTest O v) : MemLp v 2 (μ.restrict O) := by
  have : IsFiniteMeasure (μ.restrict O) := flat_isFiniteMeasure μ hOc
  exact hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

omit [CompleteSpace F] in
private theorem test_deriv_memLp (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (d : Fin 4 → X) {O : Set X} (hOc : IsCompact (closure O)) {v : X → F}
    (hv : IsTest O v) (j : Fin 4) : MemLp (dirOp d j v) 2 (μ.restrict O) := by
  have : IsFiniteMeasure (μ.restrict O) := flat_isFiniteMeasure μ hOc
  exact ((hv.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (HasCompactSupport.fderiv_apply ℝ hv.2.1 (d j))

private theorem lp_eq_zero_of_test_orthogonal (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {O : Set X} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (w : Lp F 2 (μ.restrict O))
    (hw : ∀ v : X → F, IsTest O v → (∫ x : X, inner ℝ (v x) (w x) ∂(μ.restrict O)) = 0) :
    w = 0 := by
  let flat := μ.restrict O
  have : IsFiniteMeasure flat := flat_isFiniteMeasure μ hOc
  have hInt : Integrable w flat := (Lp.memLp w).integrable (by norm_num)
  have hLoc : LocallyIntegrableOn w O flat := fun x hx =>
    ⟨O, nhdsWithin_le_nhds (hO.mem_nhds hx), hInt.integrableOn⟩
  have hLocal : ∀ᵐ x ∂flat, x ∈ O → w x = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro φ hφ hφc hφs
    have hφw : Integrable (fun x => φ x • w x) flat :=
      Integrable.smul_of_top_right hInt (hφ.continuous.memLp_top_of_hasCompactSupport hφc flat)
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hφw
    intro e
    have hv : IsTest O (fun x => φ x • e) :=
      ⟨hφ.smul_const e, hφc.smul_right, (tsupport_smul_subset_left φ (fun _ => e)).trans hφs⟩
    have h0 := hw (fun x => φ x • e) hv
    have hEq : (∫ x : X, inner ℝ e (φ x • w x) ∂flat) =
        ∫ x : X, inner ℝ (φ x • e) (w x) ∂flat := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [real_inner_smul_right, real_inner_smul_left]
    exact hEq.trans h0
  apply Lp.ext
  filter_upwards [hLocal, ae_restrict_mem hO.measurableSet, Lp.coeFn_zero F 2 flat]
    with x hx hxO hz
  exact (hx hxO).trans hz.symm

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem ac_smooth {U : Set X} {M Gt : X → F →L[ℝ] F}
    (hM : ContDiffOn ℝ ∞ M U) (hGt : ContDiffOn ℝ ∞ Gt U) :
    ContDiffOn ℝ ∞ (fun x => (M x).adjoint.comp (Gt x)) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (M x).adjoint) U :=
    (adjointL (F := F)).contDiff.comp_contDiffOn hM
  exact hAdj.clm_comp hGt

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem adjoint_test_mul (d : Fin 4 → X) {U O : Set X} (hU : IsOpen U) (hOU : O ⊆ U)
    {M : X → F →L[ℝ] F} (hM : ContDiffOn ℝ ∞ M U) {v : X → F} (hv : IsTest O v) :
    let w := fun x => (M x).adjoint (v x)
    IsTest O w ∧ ∀ (j : Fin 4) (x : X), x ∈ O →
      dirOp d j w x = (fderiv ℝ M x (d j)).adjoint (v x) + (M x).adjoint (dirOp d j v x) := by
  let L : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) := adjointL
  let w := fun x => L (M x) (v x)
  change IsTest O w ∧ ∀ (j : Fin 4) (x : X), x ∈ O →
    dirOp d j w x = (fderiv ℝ M x (d j)).adjoint (v x) + (M x).adjoint (dirOp d j v x)
  have hsub : tsupport w ⊆ tsupport v := by
    apply closure_mono
    intro x hx
    change w x ≠ 0 at hx
    change v x ≠ 0
    intro h
    exact hx (by simp [w, h])
  have hSmooth : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (L.contDiff.contDiffAt.comp x (hM.contDiffAt (hU.mem_nhds hx))).clm_apply
        hv.1.contDiffAt
    · have hx' : x ∈ (tsupport v)ᶜ := fun h => hx (hOU (hv.2.2 h))
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx'] with a ha
      simp [w, image_eq_zero_of_notMem_tsupport ha]
  refine ⟨⟨hSmooth, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hv.2.2⟩, ?_⟩
  intro j x hx
  have hm : DifferentiableAt ℝ M x :=
    (hM.contDiffAt (hU.mem_nhds (hOU hx))).differentiableAt (by simp)
  have hv' : DifferentiableAt ℝ v x := hv.1.differentiable (by simp) x
  have hl := L.hasFDerivAt.comp x hm.hasFDerivAt
  have ht := hl.clm_apply hv'.hasFDerivAt
  change fderiv ℝ w x (d j) = L (fderiv ℝ M x (d j)) (v x) + L (M x) (fderiv ℝ v x (d j))
  rw [show fderiv ℝ w x = _ from ht.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompleteSpace F] in
private theorem smul_test_leibniz (d : Fin 4 → X) {O : Set X} {θ : X → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {v : X → F} (hv : IsTest O v) :
    let w := fun x => θ x • v x
    IsTest O w ∧ ∀ (j : Fin 4) (x : X),
      dirOp d j w x = (fderiv ℝ θ x (d j)) • v x + θ x • dirOp d j v x := by
  let w := fun x => θ x • v x
  refine ⟨⟨hθ.smul hv.1, hv.2.1.smul_left, (tsupport_smul_subset_right θ v).trans hv.2.2⟩, ?_⟩
  intro j x
  have h1 : HasFDerivAt θ (fderiv ℝ θ x) x := (hθ.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt v (fderiv ℝ v x) x := (hv.1.differentiable (by simp) x).hasFDerivAt
  have h3 := h1.smul h2
  change fderiv ℝ w x (d j) = (fderiv ℝ θ x (d j)) • v x + θ x • fderiv ℝ v x (d j)
  rw [show fderiv ℝ w x = _ from h3.fderiv]
  simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

private theorem closed_weak_adjoint_core (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (d : Fin 4 → X) {O : Set X} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (a : Fin 4 → X → F →L[ℝ] F) (b : X → F →L[ℝ] F)
    (A : Fin 4 → Lp F 2 (μ.restrict O) →L[ℝ] Lp F 2 (μ.restrict O))
    (B Ms Ns Mt : Lp F 2 (μ.restrict O) →L[ℝ] Lp F 2 (μ.restrict O))
    (hA : ∀ j u, (fun z : X => A j u z) =ᵐ[μ.restrict O] fun z => a j z (u z))
    (hB : ∀ u, (fun z : X => B u z) =ᵐ[μ.restrict O] fun z => b z (u z))
    (hNsMs : Ns.comp Ms = ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict O))) :
    let flat := μ.restrict O
    let H := Lp F 2 flat
    let Pair := H × (Fin 4 → H)
    let Core := {x : Pair | ∃ v : X → F, IsTest O v ∧
      ((fun z : X => x.1 z) =ᵐ[flat] v) ∧
      ∀ j, ((fun z : X => x.2 j z) =ᵐ[flat] dirOp d j v)}
    let P := fun x : Pair => (∑ j : Fin 4, A j (x.2 j)) + B x.1
    let Q := fun (v : X → F) (z : X) =>
      (∑ j : Fin 4, a j z (dirOp d j v z)) + b z (v z)
    let Adj := fun (y z : H) =>
      ∀ x ∈ closure Core, inner ℝ (P x) (Mt y) = inner ℝ x.1 (Ms z)
    Dense ((fun x : Pair => x.1) '' closure Core) ∧
    IsClosed {yz : H × H | Adj yz.1 yz.2} ∧
    (∀ y z₁ z₂ : H, Adj y z₁ → Adj y z₂ → z₁ = z₂) ∧
    (∀ y z : H, Adj y z ↔
      ∀ v : X → F, IsTest O v →
        (∫ x : X, inner ℝ (Q v x) (Mt y x) ∂flat) =
          ∫ x : X, inner ℝ (v x) (Ms z x) ∂flat) := by
  classical
  intro flat H Pair Core P Q Adj
  have : IsFiniteMeasure flat := flat_isFiniteMeasure μ hOc
  let coreOfTest (v : X → F) (hv : IsTest O v) : Pair :=
    ((test_memLp μ hOc hv).toLp v, fun j => (test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v))
  have hCoreMem (v : X → F) (hv : IsTest O v) : coreOfTest v hv ∈ Core :=
    ⟨v, hv, (test_memLp μ hOc hv).coeFn_toLp, fun j => (test_deriv_memLp μ d hOc hv j).coeFn_toLp⟩
  have hPCont : Continuous P := by
    dsimp only [P]
    exact (continuous_finsetSum _ fun j _ =>
      (A j).continuous.comp ((continuous_apply j).comp continuous_snd)).add
      (B.continuous.comp continuous_fst)
  have hPae (x : Pair) (v : X → F)
      (hx1 : (fun z : X => x.1 z) =ᵐ[flat] v)
      (hx2 : ∀ j, (fun z : X => x.2 j z) =ᵐ[flat] dirOp d j v) :
      (fun z : X => P x z) =ᵐ[flat] Q v := by
    have hsum : ∀ᵐ z ∂flat, ∀ j : Fin 4, A j (x.2 j) z = a j z (dirOp d j v z) :=
      ae_all_iff.mpr fun j => by
        filter_upwards [hA j (x.2 j), hx2 j] with z haz hxj
        rw [haz, hxj]
    filter_upwards [Lp.coeFn_add (∑ j : Fin 4, A j (x.2 j)) (B x.1),
      Lp.coeFn_finsetSum Finset.univ (fun j : Fin 4 => A j (x.2 j)),
      hsum, hB x.1, hx1] with z hadd hfsum hs hbz hvz
    change ((∑ j : Fin 4, A j (x.2 j)) + B x.1 : H) z =
      (∑ j : Fin 4, a j z (dirOp d j v z)) + b z (v z)
    rw [hadd, Pi.add_apply, hfsum, Finset.sum_apply, hbz, hvz]
    exact congrArg (· + b z (v z)) (Finset.sum_congr rfl fun j _ => hs j)
  let coreImg : Submodule ℝ H :=
    { carrier := (fun x : Pair => x.1) '' Core
      zero_mem' := by
        have hv0 : IsTest O (0 : X → F) :=
          ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
        refine ⟨(0, 0), ⟨0, hv0, Lp.coeFn_zero F 2 flat, fun j => ?_⟩, rfl⟩
        filter_upwards [Lp.coeFn_zero F 2 flat] with z hz
        change (0 : H) z = fderiv ℝ (0 : X → F) z (d j)
        rw [hz]
        simp
      add_mem' := by
        rintro _ _ ⟨x, ⟨u, hu, hx1, hx2⟩, rfl⟩ ⟨y, ⟨v, hv, hy1, hy2⟩, rfl⟩
        have huv : IsTest O (u + v) :=
          ⟨hu.1.add hv.1, hu.2.1.add hv.2.1,
            (tsupport_add (f := u) (g := v)).trans (union_subset hu.2.2 hv.2.2)⟩
        refine ⟨x + y, ⟨u + v, huv, ?_, fun j => ?_⟩, rfl⟩
        · filter_upwards [Lp.coeFn_add x.1 y.1, hx1, hy1] with z hadd hxz hyz
          change (x.1 + y.1) z = u z + v z
          rw [hadd, Pi.add_apply, hxz, hyz]
        · filter_upwards [Lp.coeFn_add (x.2 j) (y.2 j), hx2 j, hy2 j] with z hadd hxz hyz
          change (x.2 j + y.2 j) z = fderiv ℝ (u + v) z (d j)
          rw [hadd, Pi.add_apply, hxz, hyz,
            fderiv_add (hu.1.differentiable (by simp) z) (hv.1.differentiable (by simp) z),
            _root_.add_apply]
          rfl
      smul_mem' := by
        rintro c _ ⟨x, ⟨u, hu, hx1, hx2⟩, rfl⟩
        have hcu : IsTest O (fun z => c • u z) :=
          ⟨hu.1.const_smul c, hu.2.1.smul_left,
            (tsupport_smul_subset_right (fun _ => c) u).trans hu.2.2⟩
        refine ⟨c • x, ⟨fun z => c • u z, hcu, ?_, fun j => ?_⟩, rfl⟩
        · filter_upwards [Lp.coeFn_smul c x.1, hx1] with z hsmul hxz
          change (c • x.1) z = c • u z
          rw [hsmul, Pi.smul_apply, hxz]
        · filter_upwards [Lp.coeFn_smul c (x.2 j), hx2 j] with z hsmul hxz
          change (c • x.2 j) z = fderiv ℝ (c • u) z (d j)
          rw [hsmul, Pi.smul_apply, hxz,
            fderiv_const_smul (hu.1.differentiable (by simp) z),
            smul_apply]
          rfl }
  have hCoreImgOrth : coreImgᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    apply lp_eq_zero_of_test_orthogonal μ hO hOc w
    intro v hv
    have hmem : (coreOfTest v hv).1 ∈ coreImg := ⟨coreOfTest v hv, hCoreMem v hv, rfl⟩
    have h0 : inner ℝ (coreOfTest v hv).1 w = 0 :=
      (Submodule.mem_orthogonal coreImg w).mp hw _ hmem
    rw [L2.inner_def] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [(test_memLp μ hOc hv).coeFn_toLp] with z hz
    rw [hz]
  have hDenseCore : Dense ((fun x : Pair => x.1) '' closure Core) := by
    have hTopOrth : coreImg.topologicalClosureᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hw' : w ∈ coreImgᗮ :=
        (Submodule.mem_orthogonal coreImg w).mpr fun u hu =>
          (Submodule.mem_orthogonal coreImg.topologicalClosure w).mp hw u
            (coreImg.le_topologicalClosure hu)
      rwa [hCoreImgOrth] at hw'
    have hTop : coreImg.topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hTopOrth
    have hDenseImg : Dense (coreImg : Set H) := by
      rw [dense_iff_closure_eq]
      exact congrArg (fun S : Submodule ℝ H => (S : Set H)) hTop
    exact hDenseImg.mono (image_mono subset_closure)
  have hClosedAdj : IsClosed {yz : H × H | Adj yz.1 yz.2} := by
    have hEq : {yz : H × H | Adj yz.1 yz.2} =
        ⋂ x ∈ closure Core, {yz : H × H | inner ℝ (P x) (Mt yz.1) = inner ℝ x.1 (Ms yz.2)} := by
      ext yz
      simp [Adj]
    rw [hEq]
    refine isClosed_biInter fun x _ => isClosed_eq ?_ ?_
    · exact continuous_const.inner (Mt.continuous.comp continuous_fst)
    · exact continuous_const.inner (Ms.continuous.comp continuous_snd)
  have hAdjIff (y z : H) :
      Adj y z ↔ ∀ v : X → F, IsTest O v →
        (∫ x : X, inner ℝ (Q v x) (Mt y x) ∂flat) =
          ∫ x : X, inner ℝ (v x) (Ms z x) ∂flat := by
    constructor
    · intro hAdj v hv
      have hEq := hAdj (coreOfTest v hv) (subset_closure (hCoreMem v hv))
      rw [L2.inner_def, L2.inner_def] at hEq
      have hL : (∫ x : X, inner ℝ (Q v x) (Mt y x) ∂flat) =
          ∫ x : X, inner ℝ (P (coreOfTest v hv) x) (Mt y x) ∂flat := by
        apply integral_congr_ae
        filter_upwards [hPae (coreOfTest v hv) v (test_memLp μ hOc hv).coeFn_toLp
          (fun j => (test_deriv_memLp μ d hOc hv j).coeFn_toLp)] with x hx
        rw [hx]
      have hR : (∫ x : X, inner ℝ (v x) (Ms z x) ∂flat) =
          ∫ x : X, inner ℝ ((coreOfTest v hv).1 x) (Ms z x) ∂flat := by
        apply integral_congr_ae
        filter_upwards [(test_memLp μ hOc hv).coeFn_toLp] with x hx
        rw [hx]
      exact hL.trans (hEq.trans hR.symm)
    · intro hTest
      have hCoreEq : Core ⊆ {x : Pair | inner ℝ (P x) (Mt y) = inner ℝ x.1 (Ms z)} := by
        rintro x ⟨v, hv, hx1, hx2⟩
        change inner ℝ (P x) (Mt y) = inner ℝ x.1 (Ms z)
        rw [L2.inner_def, L2.inner_def]
        have hL : (∫ w : X, inner ℝ (P x w) (Mt y w) ∂flat) =
            ∫ w : X, inner ℝ (Q v w) (Mt y w) ∂flat := by
          apply integral_congr_ae
          filter_upwards [hPae x v hx1 hx2] with w hw
          rw [hw]
        have hR : (∫ w : X, inner ℝ (x.1 w) (Ms z w) ∂flat) =
            ∫ w : X, inner ℝ (v w) (Ms z w) ∂flat := by
          apply integral_congr_ae
          filter_upwards [hx1] with w hw
          rw [hw]
        exact hL.trans ((hTest v hv).trans hR.symm)
      have hClosedTest : IsClosed {x : Pair | inner ℝ (P x) (Mt y) = inner ℝ x.1 (Ms z)} :=
        isClosed_eq (hPCont.inner continuous_const) (continuous_fst.inner continuous_const)
      exact closure_minimal hCoreEq hClosedTest
  have hUnique (y z₁ z₂ : H) (h₁ : Adj y z₁) (h₂ : Adj y z₂) : z₁ = z₂ := by
    have hDiff : Ms (z₁ - z₂) = 0 := by
      apply lp_eq_zero_of_test_orthogonal μ hO hOc (Ms (z₁ - z₂))
      intro v hv
      have ht₁ := (hAdjIff y z₁).mp h₁ v hv
      have ht₂ := (hAdjIff y z₂).mp h₂ v hv
      have hsub : inner ℝ ((test_memLp μ hOc hv).toLp v) (Ms (z₁ - z₂)) = 0 := by
        rw [map_sub, inner_sub_right, L2.inner_def, L2.inner_def]
        have hEq1 : (∫ x : X, inner ℝ ((test_memLp μ hOc hv).toLp v x) (Ms z₁ x) ∂flat) =
            ∫ x : X, inner ℝ (v x) (Ms z₁ x) ∂flat := by
          apply integral_congr_ae
          filter_upwards [(test_memLp μ hOc hv).coeFn_toLp] with x hx
          rw [hx]
        have hEq2 : (∫ x : X, inner ℝ ((test_memLp μ hOc hv).toLp v x) (Ms z₂ x) ∂flat) =
            ∫ x : X, inner ℝ (v x) (Ms z₂ x) ∂flat := by
          apply integral_congr_ae
          filter_upwards [(test_memLp μ hOc hv).coeFn_toLp] with x hx
          rw [hx]
        rw [hEq1, hEq2, ← ht₁, ← ht₂, sub_self]
      rw [L2.inner_def] at hsub
      refine (integral_congr_ae ?_).trans hsub
      filter_upwards [(test_memLp μ hOc hv).coeFn_toLp] with x hx
      rw [hx]
    have hNs : z₁ - z₂ = 0 := by
      have hId := DFunLike.congr_fun hNsMs (z₁ - z₂)
      change Ns (Ms (z₁ - z₂)) = z₁ - z₂ at hId
      rw [hDiff, map_zero] at hId
      exact hId.symm
    exact sub_eq_zero.mp hNs
  exact ⟨hDenseCore, hClosedAdj, hUnique, hAdjIff⟩

private theorem closed_weak_adjoint_higher_and_cutoff (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (d : Fin 4 → X) {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    (a : Fin 4 → X → F →L[ℝ] F) (b Gs Gt : X → F →L[ℝ] F)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hb : ContDiffOn ℝ ∞ b U)
    (hGt : ContDiffOn ℝ ∞ Gt U)
    (A : Fin 4 → Lp F 2 (μ.restrict O) →L[ℝ] Lp F 2 (μ.restrict O))
    (B Ms Ns Mt : Lp F 2 (μ.restrict O) →L[ℝ] Lp F 2 (μ.restrict O))
    (hA : ∀ j u, (fun z : X => A j u z) =ᵐ[μ.restrict O] fun z => a j z (u z))
    (hB : ∀ u, (fun z : X => B u z) =ᵐ[μ.restrict O] fun z => b z (u z))
    (hMs : ∀ u, (fun z : X => Ms u z) =ᵐ[μ.restrict O] fun z => Gs z (u z))
    (hMt : ∀ u, (fun z : X => Mt u z) =ᵐ[μ.restrict O] fun z => Gt z (u z))
    (hMsNs : Ms.comp Ns = ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict O)))
    (Adj : Lp F 2 (μ.restrict O) → Lp F 2 (μ.restrict O) → Prop)
    (hAdjIff : ∀ y z : Lp F 2 (μ.restrict O), Adj y z ↔
      ∀ v : X → F, IsTest O v →
        (∫ x : X, inner ℝ ((∑ j : Fin 4, a j x (dirOp d j v x)) + b x (v x)) (Mt y x) ∂(μ.restrict O)) =
          ∫ x : X, inner ℝ (v x) (Ms z x) ∂(μ.restrict O)) :
    let flat := μ.restrict O
    let H := Lp F 2 flat
    let ac := fun (j : Fin 4) (z : X) => (a j z).adjoint.comp (Gt z)
    let bc := fun z : X => (b z).adjoint.comp (Gt z)
    let Weak1 := fun (y : H) (dy : Fin 4 → H) =>
      ∀ (j : Fin 4) (v : X → F), IsTest O v →
        (∫ z : X, inner ℝ (dy j z) (v z) ∂flat) =
          -(∫ z : X, inner ℝ (y z) (dirOp d j v z) ∂flat)
    ∃ (Am dAm : Fin 4 → H →L[ℝ] H) (Bm : H →L[ℝ] H),
      (∀ j (y : H), (fun x : X => Am j y x) =ᵐ[flat] fun x => ac j x (y x)) ∧
      (∀ j (y : H), (fun x : X => dAm j y x) =ᵐ[flat] fun x =>
        (fderiv ℝ (ac j) x (d j)) (y x)) ∧
      (∀ y : H, (fun x : X => Bm y x) =ᵐ[flat] fun x => bc x (y x)) ∧
      (∃ D > (0 : ℝ), ∀ (y : H) (dy : Fin 4 → H), Weak1 y dy →
        let z := Ns (Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j)));
        Adj y z ∧ ‖z‖ ≤ D * (‖y‖ + ∑ j : Fin 4, ‖dy j‖)) ∧
      ∀ θ : X → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
        ∃ (mult : H →L[ℝ] H) (comm : H →L[ℝ] H),
          (∀ y : H, (fun x : X => mult y x) =ᵐ[flat] fun x => θ x • y x) ∧
          (∀ y : H, (fun x : X => comm y x) =ᵐ[flat] fun x =>
            ∑ j : Fin 4, (fderiv ℝ θ x (d j)) • ac j x (y x)) ∧
          ∀ y z : H, Adj y z → Adj (mult y) (mult z - Ns (comm y)) := by
  classical
  intro flat H ac bc Weak1
  have : IsFiniteMeasure flat := flat_isFiniteMeasure μ hOc
  have hOU' : O ⊆ U := subset_closure.trans hOU
  have hacSmooth (j : Fin 4) : ContDiffOn ℝ ∞ (ac j) U := ac_smooth (ha j) hGt
  have hdacSmooth (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (ac j) x (d j)) U :=
    ((hacSmooth j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hbcSmooth : ContDiffOn ℝ ∞ bc U := ac_smooth hb hGt
  have hAmEx (j : Fin 4) := bounded_mul_on_window μ hO hOc hOU (hacSmooth j).continuousOn
  choose Am hAm using hAmEx
  have hdAmEx (j : Fin 4) := bounded_mul_on_window μ hO hOc hOU (hdacSmooth j).continuousOn
  choose dAm hdAm using hdAmEx
  obtain ⟨Bm, hBm⟩ := bounded_mul_on_window μ hO hOc hOU hbcSmooth.continuousOn
  have hHigher :
      ∃ D > (0 : ℝ), ∀ (y : H) (dy : Fin 4 → H), Weak1 y dy →
        let z := Ns (Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j)));
        Adj y z ∧ ‖z‖ ≤ D * (‖y‖ + ∑ j : Fin 4, ‖dy j‖) := by
    let K : ℝ := ‖Bm‖ + ∑ j : Fin 4, (‖dAm j‖ + ‖Am j‖)
    have hK : 0 ≤ K := add_nonneg (ContinuousLinearMap.opNorm_nonneg Bm)
      (Finset.sum_nonneg fun j _ =>
        add_nonneg (ContinuousLinearMap.opNorm_nonneg (dAm j)) (ContinuousLinearMap.opNorm_nonneg (Am j)))
    let D : ℝ := 1 + ‖Ns‖ * K
    have hD : 0 < D :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Ns) hK)
    refine ⟨D, hD, ?_⟩
    intro y dy hWeak z
    have hMsZ : Ms z = Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j)) :=
      DFunLike.congr_fun hMsNs _
    have hAdjZ : Adj y z := by
      apply (hAdjIff y z).mpr
      intro v hv
      have hv2 : MemLp v 2 flat := test_memLp μ hOc hv
      let hvLp : H := hv2.toLp v
      have hIntV (u : H) : (∫ x : X, inner ℝ (v x) (u x) ∂flat) = inner ℝ hvLp u := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv2.coeFn_toLp] with x hx
        rw [hx]
      have hIntA (j : Fin 4) : Integrable (fun x : X => inner ℝ (a j x (dirOp d j v x)) (Mt y x)) flat := by
        have hdv2 := test_deriv_memLp μ d hOc hv j
        refine (L2.integrable_inner (𝕜 := ℝ) (A j (hdv2.toLp (dirOp d j v))) (Mt y)).congr ?_
        filter_upwards [hA j (hdv2.toLp (dirOp d j v)), hdv2.coeFn_toLp] with x hax hdx
        rw [hax, hdx]
      have hTerm (j : Fin 4) :
          (∫ x : X, inner ℝ (v x) (dAm j y x) ∂flat) +
            (∫ x : X, inner ℝ (v x) (Am j (dy j) x) ∂flat) =
            -(∫ x : X, inner ℝ (a j x (dirOp d j v x)) (Mt y x) ∂flat) := by
        obtain ⟨hwTest, hwDeriv⟩ := adjoint_test_mul d hU hOU' (hacSmooth j) hv
        let w : X → F := fun x => (ac j x).adjoint (v x)
        have hWeakJ : (∫ x : X, inner ℝ (dy j x) (w x) ∂flat) =
            -(∫ x : X, inner ℝ (y x) (dirOp d j w x) ∂flat) := hWeak j w hwTest
        have hInt1 : Integrable (fun x : X => inner ℝ (v x) (dAm j y x)) flat := by
          refine (L2.integrable_inner (𝕜 := ℝ) hvLp (dAm j y)).congr ?_
          filter_upwards [hv2.coeFn_toLp] with x hx
          rw [hx]
        have hDyW : (∫ x : X, inner ℝ (dy j x) (w x) ∂flat) =
            ∫ x : X, inner ℝ (v x) (Am j (dy j) x) ∂flat := by
          apply integral_congr_ae
          filter_upwards [hAm j (dy j)] with x hax
          rw [hax]
          change inner ℝ (dy j x) ((ac j x).adjoint (v x)) = inner ℝ (v x) (ac j x (dy j x))
          rw [(ac j x).adjoint_inner_right, real_inner_comm]
        have hYDW : (∫ x : X, inner ℝ (y x) (dirOp d j w x) ∂flat) =
            (∫ x : X, inner ℝ (v x) (dAm j y x) ∂flat) +
              (∫ x : X, inner ℝ (a j x (dirOp d j v x)) (Mt y x) ∂flat) := by
          rw [← integral_add hInt1 (hIntA j)]
          apply integral_congr_ae
          filter_upwards [hdAm j y, hMt y,
            self_mem_ae_restrict (μ := μ) hO.measurableSet] with x hdx hmx hxO
          rw [hwDeriv j x hxO, inner_add_right, hdx, hmx]
          congr 1
          · rw [(fderiv ℝ (ac j) x (d j)).adjoint_inner_right, real_inner_comm]
          · rw [(ac j x).adjoint_inner_right]
            change inner ℝ ((a j x).adjoint (Gt x (y x))) (dirOp d j v x) = _
            rw [(a j x).adjoint_inner_left, real_inner_comm]
        linarith only [hWeakJ, hDyW, hYDW]
      have hBterm : (∫ x : X, inner ℝ (v x) (Bm y x) ∂flat) =
          ∫ x : X, inner ℝ (b x (v x)) (Mt y x) ∂flat := by
        apply integral_congr_ae
        filter_upwards [hBm y, hMt y] with x hbx hmx
        rw [hbx, hmx]
        change inner ℝ (v x) ((b x).adjoint (Gt x (y x))) = _
        rw [(b x).adjoint_inner_right]
      have hRHS : (∫ x : X, inner ℝ (v x) (Ms z x) ∂flat) =
          (∫ x : X, inner ℝ (b x (v x)) (Mt y x) ∂flat) +
            ∑ j : Fin 4, ∫ x : X, inner ℝ (a j x (dirOp d j v x)) (Mt y x) ∂flat := by
        rw [hIntV (Ms z), hMsZ, inner_sub_right, inner_sum]
        simp only [inner_add_right]
        simp only [← hIntV]
        rw [hBterm]
        have hSumEq : (∑ j : Fin 4,
            ((∫ x : X, inner ℝ (v x) (dAm j y x) ∂flat) +
              (∫ x : X, inner ℝ (v x) (Am j (dy j) x) ∂flat))) =
            -(∑ j : Fin 4, ∫ x : X, inner ℝ (a j x (dirOp d j v x)) (Mt y x) ∂flat) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => hTerm j
        rw [hSumEq, sub_neg_eq_add]
      rw [hRHS]
      have hIntB : Integrable (fun x : X => inner ℝ (b x (v x)) (Mt y x)) flat := by
        refine (L2.integrable_inner (𝕜 := ℝ) (B hvLp) (Mt y)).congr ?_
        filter_upwards [hB hvLp, hv2.coeFn_toLp] with x hbx hvx
        rw [hbx, hvx]
      rw [add_comm, ← integral_finsetSum Finset.univ (fun j _ => hIntA j),
        ← integral_add (integrable_finsetSum Finset.univ fun j _ => hIntA j) hIntB]
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_add_left, sum_inner]
    have hNormZ : ‖z‖ ≤ D * (‖y‖ + ∑ j : Fin 4, ‖dy j‖) := by
      have hsumLe : ‖∑ j : Fin 4, (dAm j y + Am j (dy j))‖ ≤
          (∑ j : Fin 4, ‖dAm j‖) * ‖y‖ + ∑ j : Fin 4, ‖Am j‖ * ‖dy j‖ := by
        calc
          ‖∑ j : Fin 4, (dAm j y + Am j (dy j))‖
            ≤ ∑ j : Fin 4, ‖dAm j y + Am j (dy j)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin 4, (‖dAm j‖ * ‖y‖ + ‖Am j‖ * ‖dy j‖) :=
            Finset.sum_le_sum fun j _ =>
              (norm_add_le _ _).trans (add_le_add ((dAm j).le_opNorm y) ((Am j).le_opNorm (dy j)))
          _ = (∑ j : Fin 4, ‖dAm j‖) * ‖y‖ + ∑ j : Fin 4, ‖Am j‖ * ‖dy j‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      have hAmLe (j : Fin 4) : ‖Am j‖ ≤ K := by
        have h1 : ‖Am j‖ ≤ ‖dAm j‖ + ‖Am j‖ :=
          le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg (dAm j))
        have h2 : ‖dAm j‖ + ‖Am j‖ ≤ ∑ i : Fin 4, (‖dAm i‖ + ‖Am i‖) :=
          Finset.single_le_sum
            (fun i _ => add_nonneg (ContinuousLinearMap.opNorm_nonneg (dAm i))
              (ContinuousLinearMap.opNorm_nonneg (Am i)))
            (Finset.mem_univ j)
        exact (h1.trans h2).trans (le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg Bm))
      have hBmDLe : ‖Bm‖ + ∑ j : Fin 4, ‖dAm j‖ ≤ K := by
        dsimp only [K]
        refine add_le_add le_rfl
          (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg (Am j)))
      have hInner : ‖Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j))‖ ≤
          K * (‖y‖ + ∑ j : Fin 4, ‖dy j‖) := by
        calc
          ‖Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j))‖
            ≤ ‖Bm y‖ + ‖∑ j : Fin 4, (dAm j y + Am j (dy j))‖ := norm_sub_le _ _
          _ ≤ ‖Bm‖ * ‖y‖ + ((∑ j : Fin 4, ‖dAm j‖) * ‖y‖ + ∑ j : Fin 4, ‖Am j‖ * ‖dy j‖) :=
            add_le_add (Bm.le_opNorm y) hsumLe
          _ = (‖Bm‖ + ∑ j : Fin 4, ‖dAm j‖) * ‖y‖ + ∑ j : Fin 4, ‖Am j‖ * ‖dy j‖ := by ring
          _ ≤ K * ‖y‖ + ∑ j : Fin 4, K * ‖dy j‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hBmDLe (norm_nonneg _))
              (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAmLe j) (norm_nonneg _))
          _ = K * (‖y‖ + ∑ j : Fin 4, ‖dy j‖) := by rw [← Finset.mul_sum, ← mul_add]
      have hNonnegSum : 0 ≤ ‖y‖ + ∑ j : Fin 4, ‖dy j‖ :=
        add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      calc
        ‖z‖ ≤ ‖Ns‖ * ‖Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j))‖ := Ns.le_opNorm _
        _ ≤ ‖Ns‖ * (K * (‖y‖ + ∑ j : Fin 4, ‖dy j‖)) :=
          mul_le_mul_of_nonneg_left hInner (ContinuousLinearMap.opNorm_nonneg Ns)
        _ = (‖Ns‖ * K) * (‖y‖ + ∑ j : Fin 4, ‖dy j‖) := (mul_assoc _ _ _).symm
        _ ≤ D * (‖y‖ + ∑ j : Fin 4, ‖dy j‖) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hNonnegSum
    exact ⟨hAdjZ, hNormZ⟩
  have hCutoff :
      ∀ θ : X → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
        ∃ (mult : H →L[ℝ] H) (comm : H →L[ℝ] H),
          (∀ y : H, (fun x : X => mult y x) =ᵐ[flat] fun x => θ x • y x) ∧
          (∀ y : H, (fun x : X => comm y x) =ᵐ[flat] fun x =>
            ∑ j : Fin 4, (fderiv ℝ θ x (d j)) • ac j x (y x)) ∧
          ∀ y z : H, Adj y z → Adj (mult y) (mult z - Ns (comm y)) := by
    intro θ hθ hθc hθs
    have hMultCont : ContinuousOn (fun x : X => θ x • ContinuousLinearMap.id ℝ F) U :=
      (hθ.continuous.smul continuous_const).continuousOn
    obtain ⟨mult, hmult⟩ := bounded_mul_on_window μ hO hOc hOU hMultCont
    have hCommCont : ContinuousOn (fun x : X => ∑ j : Fin 4, (fderiv ℝ θ x (d j)) • ac j x) U :=
      continuousOn_finsetSum Finset.univ fun j _ =>
        (((hθ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).smul
          (hacSmooth j).continuousOn
    obtain ⟨comm, hcomm⟩ := bounded_mul_on_window μ hO hOc hOU hCommCont
    have hmult' (y : H) : (fun x : X => mult y x) =ᵐ[flat] fun x => θ x • y x := by
      filter_upwards [hmult y] with x hx
      simpa only [smul_apply, ContinuousLinearMap.id_apply] using hx
    have hcomm' (y : H) : (fun x : X => comm y x) =ᵐ[flat]
        fun x => ∑ j : Fin 4, (fderiv ℝ θ x (d j)) • ac j x (y x) := by
      filter_upwards [hcomm y] with x hx
      simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply] using hx
    refine ⟨mult, comm, hmult', hcomm', ?_⟩
    intro y z hAdj
    apply (hAdjIff (mult y) (mult z - Ns (comm y))).mpr
    intro v hv
    obtain ⟨hwTest, hwDeriv⟩ := smul_test_leibniz d hθ hv
    let w : X → F := fun x => θ x • v x
    have hEqW := (hAdjIff y z).mp hAdj w hwTest
    have hv2 : MemLp v 2 flat := test_memLp μ hOc hv
    let hvLp : H := hv2.toLp v
    have hIntComm : Integrable (fun x : X => inner ℝ (v x) (comm y x)) flat := by
      refine (L2.integrable_inner (𝕜 := ℝ) hvLp (comm y)).congr ?_
      filter_upwards [hv2.coeFn_toLp] with x hx
      rw [hx]
    have hIntMain : Integrable
        (fun x : X => inner ℝ ((∑ j : Fin 4, a j x (dirOp d j v x)) + b x (v x)) (Mt (mult y) x)) flat := by
      let Ptest : H := (∑ j : Fin 4, A j ((test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v))) + B hvLp
      have hPtest : (fun x : X => Ptest x) =ᵐ[flat]
          fun x => (∑ j : Fin 4, a j x (dirOp d j v x)) + b x (v x) := by
        have hsum : ∀ᵐ x ∂flat, ∀ j : Fin 4,
            A j ((test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v)) x = a j x (dirOp d j v x) :=
          ae_all_iff.mpr fun j => by
            filter_upwards [hA j ((test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v)),
              (test_deriv_memLp μ d hOc hv j).coeFn_toLp] with x hax hdx
            rw [hax, hdx]
        filter_upwards [Lp.coeFn_add (∑ j : Fin 4, A j ((test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v))) (B hvLp),
          Lp.coeFn_finsetSum Finset.univ (fun j : Fin 4 => A j ((test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v))),
          hsum, hB hvLp, hv2.coeFn_toLp] with x hadd hfsum hs hbx hvx
        change ((∑ j : Fin 4, A j ((test_deriv_memLp μ d hOc hv j).toLp (dirOp d j v))) + B hvLp : H) x = _
        rw [hadd, Pi.add_apply, hfsum, Finset.sum_apply, hbx, hvx]
        exact congrArg (· + b x (v x)) (Finset.sum_congr rfl fun j _ => hs j)
      refine (L2.integrable_inner (𝕜 := ℝ) Ptest (Mt (mult y))).congr ?_
      filter_upwards [hPtest] with x hx
      rw [hx]
    have hLHS : (∫ x : X, inner ℝ ((∑ j : Fin 4, a j x (dirOp d j w x)) + b x (w x)) (Mt y x) ∂flat) =
        (∫ x : X, inner ℝ (v x) (comm y x) ∂flat) +
          (∫ x : X, inner ℝ ((∑ j : Fin 4, a j x (dirOp d j v x)) + b x (v x)) (Mt (mult y) x) ∂flat) := by
      rw [← integral_add hIntComm hIntMain]
      apply integral_congr_ae
      filter_upwards [hMt y, hMt (mult y), hmult' y, hcomm' y] with x hmy hmtmy hmy' hcy
      have hQw : (∑ j : Fin 4, a j x (dirOp d j w x)) + b x (w x) =
          (∑ j : Fin 4, (fderiv ℝ θ x (d j)) • a j x (v x)) +
            θ x • ((∑ j : Fin 4, a j x (dirOp d j v x)) + b x (v x)) := by
        have hsum : (∑ j : Fin 4, a j x (dirOp d j w x)) =
            (∑ j : Fin 4, (fderiv ℝ θ x (d j)) • a j x (v x)) +
              θ x • (∑ j : Fin 4, a j x (dirOp d j v x)) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hwDeriv j x, map_add, map_smul, map_smul]
        change (∑ j : Fin 4, a j x (dirOp d j w x)) + b x (θ x • v x) = _
        rw [hsum, map_smul, smul_add, add_assoc]
      rw [hQw, inner_add_left, hcy, hmtmy, hmy', map_smul, hmy]
      congr 1
      · rw [sum_inner, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        congr 1
        exact ((a j x).adjoint_inner_right (v x) (Gt x (y x))).symm
      · rw [real_inner_smul_left, real_inner_smul_right]
    have hRHSW : (∫ x : X, inner ℝ (w x) (Ms z x) ∂flat) =
        ∫ x : X, inner ℝ (v x) (Ms (mult z) x) ∂flat := by
      apply integral_congr_ae
      filter_upwards [hMs z, hMs (mult z), hmult' z] with x hmz hmsmz hmz'
      change inner ℝ (θ x • v x) (Ms z x) = inner ℝ (v x) (Ms (mult z) x)
      rw [hmz, hmsmz, hmz', map_smul, real_inner_smul_left, real_inner_smul_right]
    have hTargetRHS : (∫ x : X, inner ℝ (v x) (Ms (mult z - Ns (comm y)) x) ∂flat) =
        (∫ x : X, inner ℝ (v x) (Ms (mult z) x) ∂flat) -
          (∫ x : X, inner ℝ (v x) (comm y x) ∂flat) := by
      have hMsSub : Ms (mult z - Ns (comm y)) = Ms (mult z) - comm y := by
        rw [map_sub]
        exact congrArg (Ms (mult z) - ·) (DFunLike.congr_fun hMsNs (comm y))
      rw [hMsSub]
      have h1 : (∫ x : X, inner ℝ (v x) ((Ms (mult z) - comm y) x) ∂flat) =
          inner ℝ hvLp (Ms (mult z) - comm y) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv2.coeFn_toLp] with x hx
        rw [hx]
      have h2 : (∫ x : X, inner ℝ (v x) (Ms (mult z) x) ∂flat) = inner ℝ hvLp (Ms (mult z)) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv2.coeFn_toLp] with x hx
        rw [hx]
      have h3 : (∫ x : X, inner ℝ (v x) (comm y x) ∂flat) = inner ℝ hvLp (comm y) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv2.coeFn_toLp] with x hx
        rw [hx]
      rw [h1, h2, h3, inner_sub_right]
    linarith only [hEqW, hLHS, hRHSW, hTargetRHS]
  exact ⟨Am, dAm, Bm, hAm, hdAm, hBm, hHigher, hCutoff⟩

end AbstractBody

theorem the_same_original_body_coefficients_have_their_exact_closed_weak_adjoint_and_cutoff :
let V := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin 3 × Fin 4);
  let E := C →L[ℝ] C;
  let d := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ);
  ∀ (U O : Set V), IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U →
  ∀ (a : Fin 4 → V → E) (b Gs Gt : V → E),
    (∀ j, ContDiffOn ℝ ∞ (a j) U) → ContDiffOn ℝ ∞ b U →
    ContDiffOn ℝ ∞ Gs U → ContDiffOn ℝ ∞ Gt U →
    (∀ x ∈ U, (Gs x).adjoint = Gs x ∧ (Gt x).adjoint = Gt x) →
    (∀ x ∈ U, ∀ z : C, z ≠ 0 → 0 < inner ℝ (Gs x z) z ∧ 0 < inner ℝ (Gt x z) z) →
    let flat := (volume : Measure V).restrict O;
    let H := Lp C 2 flat;
    let δ := fun (j : Fin 4) (v : V → C) x => fderiv ℝ v x (d j);
    let Test := fun v : V → C => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
    let Pair := H × (Fin 4 → H);
    let Core := {x : Pair | ∃ v : V → C, Test v ∧
      ((fun z : V => x.1 z) =ᵐ[flat] v) ∧
      ∀ j, ((fun z : V => x.2 j z) =ᵐ[flat] δ j v)};
    let Weak1 := fun (y : H) (dy : Fin 4 → H) =>
      ∀ (j : Fin 4) (v : V → C), Test v →
        (∫ z : V, inner ℝ (dy j z) (v z) ∂flat) =
          -(∫ z : V, inner ℝ (y z) (δ j v z) ∂flat);
    ∀ (A : Fin 4 → H →L[ℝ] H) (B Ms Ns Mt : H →L[ℝ] H),
      (∀ j (u : H), (fun z : V => A j u z) =ᵐ[flat] fun z => a j z (u z)) →
      (∀ u : H, (fun z : V => B u z) =ᵐ[flat] fun z => b z (u z)) →
      (∀ u : H, (fun z : V => Ms u z) =ᵐ[flat] fun z => Gs z (u z)) →
      (∀ u : H, (fun z : V => Mt u z) =ᵐ[flat] fun z => Gt z (u z)) →
      Ms.comp Ns = ContinuousLinearMap.id ℝ H →
      Ns.comp Ms = ContinuousLinearMap.id ℝ H →
      let P := fun x : Pair => (∑ j : Fin 4, A j (x.2 j)) + B x.1;
      let Q := fun (v : V → C) (z : V) =>
        (∑ j : Fin 4, a j z (δ j v z)) + b z (v z);
      let Adj := fun (y z : H) =>
        ∀ x ∈ closure Core, inner ℝ (P x) (Mt y) = inner ℝ x.1 (Ms z);
      let ac := fun (j : Fin 4) (z : V) => (a j z).adjoint.comp (Gt z);
      let bc := fun z : V => (b z).adjoint.comp (Gt z);
      Dense ((fun x : Pair => x.1) '' closure Core) ∧
      IsClosed {yz : H × H | Adj yz.1 yz.2} ∧
      (∀ y z₁ z₂ : H, Adj y z₁ → Adj y z₂ → z₁ = z₂) ∧
      (∀ y z : H, Adj y z ↔
        ∀ v : V → C, Test v →
          (∫ x : V, inner ℝ (Q v x) (Mt y x) ∂flat) =
            ∫ x : V, inner ℝ (v x) (Ms z x) ∂flat) ∧
      ∃ (Am dAm : Fin 4 → H →L[ℝ] H) (Bm : H →L[ℝ] H),
        (∀ j (y : H), (fun x : V => Am j y x) =ᵐ[flat] fun x => ac j x (y x)) ∧
        (∀ j (y : H), (fun x : V => dAm j y x) =ᵐ[flat] fun x =>
          (fderiv ℝ (ac j) x (d j)) (y x)) ∧
        (∀ y : H, (fun x : V => Bm y x) =ᵐ[flat] fun x => bc x (y x)) ∧
        (∃ D > (0 : ℝ), ∀ (y : H) (dy : Fin 4 → H), Weak1 y dy →
          let z := Ns (Bm y - ∑ j : Fin 4, (dAm j y + Am j (dy j)));
          Adj y z ∧ ‖z‖ ≤ D * (‖y‖ + ∑ j : Fin 4, ‖dy j‖)) ∧
        ∀ θ : V → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
          ∃ (mult : H →L[ℝ] H) (comm : H →L[ℝ] H),
            (∀ y : H, (fun x : V => mult y x) =ᵐ[flat] fun x => θ x • y x) ∧
            (∀ y : H, (fun x : V => comm y x) =ᵐ[flat] fun x =>
              ∑ j : Fin 4, (fderiv ℝ θ x (d j)) • ac j x (y x)) ∧
            ∀ y z : H, Adj y z → Adj (mult y) (mult z - Ns (comm y)) := by
  intro V C E d U O hU hO hOc hOU a b Gs Gt ha hb _hGs hGt _hSym _hPos
    flat H δ Test Pair Core Weak1 A B Ms Ns Mt hA hB hMs hMt hMsNs hNsMs P Q Adj ac bc
  obtain ⟨hDense, hClosed, hUnique, hAdjIff⟩ :=
    closed_weak_adjoint_core (X := V) (F := C) (volume : Measure V) d hO hOc a b A B Ms Ns Mt
      hA hB hNsMs
  have hTail :=
    closed_weak_adjoint_higher_and_cutoff (X := V) (F := C) (volume : Measure V) d hU hO hOc hOU
      a b Gs Gt ha hb hGt A B Ms Ns Mt hA hB hMs hMt hMsNs Adj hAdjIff
  exact ⟨hDense, hClosed, hUnique, hAdjIff, hTail⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
