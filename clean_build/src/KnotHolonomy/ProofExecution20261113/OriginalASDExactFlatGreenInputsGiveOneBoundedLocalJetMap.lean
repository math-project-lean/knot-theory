import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGreenSolutionHasItsNativeLocalizedH2Return
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameEndGreenValueHasFourJettedFullAxisSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
open scoped InnerProductSpace Matrix.Norms.Elementwise

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDExactFlatGreenInputsGiveOneBoundedLocalJetMap

universe u v

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1333:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_392914efa6d7_B1333_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
∀ (L : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L],
∀ (W : Set V), IsOpen W →
  let m := (volume : Measure V).restrict W;
  let H := Lp F 2 m;
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let D := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
  let Test := fun (v : V → F) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
  ∀ (Value Load : L →L[ℝ] H) (Adj : (V → F) → V → F),
    (∀ v, Test v → MemLp (Adj v) 2 m) →
    let Green := fun (f : L) => ∀ v, Test v →
      (∫ x : V, inner ℝ (Value f x) (Adj v x) ∂m) =
        ∫ x : V, inner ℝ (Load f x) (v x) ∂m;
    let HasJets := fun (f : L) (du : Fin 4 → H) => ∀ i v, Test v →
      (∫ x : V, inner ℝ (du i x) (v x) ∂m) =
        -(∫ x : V, inner ℝ (Value f x) (D i v x) ∂m);
    (∀ f : L, Green f ∧ ∃ du : Fin 4 → H, HasJets f du) →
    ∃ Input : L →L[ℝ] (H × (H × (Fin 4 → H))),
      (∀ f : L,
        (Input f).1 = Value f ∧ (Input f).2.1 = Load f ∧ Green f ∧ HasJets f (Input f).2.2) ∧
      ∀ (f : L) (du : Fin 4 → H), HasJets f du ↔ du = (Input f).2.2

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev E4 := Model 4

private abbrev LocalL2 (F : Type*) [NormedAddCommGroup F] (W : Set E4) :=
  Lp F 2 ((volume : Measure E4).restrict W)

private def SupportedTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Set E4) (f : E4 → F) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W

private theorem inner_toLp {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m : Measure E4} (a : Lp F 2 m) {b : E4 → F} (hb : MemLp b 2 m) :
    inner ℝ a (hb.toLp b) = ∫ x : E4, inner ℝ (a x) (b x) ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [hx]

private theorem l2_zero_of_supported_tests {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {W : Set E4} (hW : IsOpen W) (a : LocalL2 F W)
    (hPair : ∀ v, SupportedTest W v →
      (∫ x : E4, inner ℝ (a x) (v x) ∂((volume : Measure E4).restrict W)) = 0) :
    a = 0 := by
  let m := (volume : Measure E4).restrict W
  have ha : MemLp (a : E4 → F) 2 m := Lp.memLp a
  have hLoc : LocallyIntegrableOn (fun x => a x) W (volume : Measure E4) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  have hSep (g : E4 → ℝ) (hg : ContDiff ℝ ∞ g) (hgC : HasCompactSupport g)
      (hgW : tsupport g ⊆ W) :
      (∫ x : E4, g x • a x ∂(volume : Measure E4)) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
      (f := fun x => g x • a x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgW h)),zero_smul])]
    have hgL : MemLp g 2 m := hg.continuous.memLp_of_hasCompactSupport hgC
    have hInt : Integrable (fun x : E4 => g x • a x) m :=
      memLp_one_iff_integrable.mp (hgL.smul ha)
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hInt
    intro w
    let v (x : E4) := g x • w
    have hSupp : tsupport v ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => w)
    have hv : SupportedTest W v :=
      ⟨hg.smul contDiff_const,hgC.of_isClosed_subset (isClosed_tsupport _) hSupp,hSupp.trans hgW⟩
    calc
      _ = ∫ x : E4, inner ℝ (a x) (v x) ∂m := by
        apply integral_congr_ae
        filter_upwards with x
        change inner ℝ w (g x • a x) = inner ℝ (a x) (g x • w)
        rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm w (a x)]
      _ = 0 := hPair v hv
  have hZero : (fun x => a x) =ᵐ[m] 0 :=
    (ae_restrict_iff' hW.measurableSet).mpr
      (hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc hSep)
  exact Lp.ext (hZero.trans (Lp.coeFn_zero (E := F) (p := 2) (μ := m)).symm)

run_cmd recordBoundary "COMPACT_BOCHNER_TEST_SEPARATION_ON_THE_SAME_OPEN_SET"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_flat_green_values_and_four_weak_derivatives_give_one_bounded_input : literalOriginalJudgment.{u,v} := by
  classical
  let V := Model 4
  intro F hFNorm hFInner hFComplete L hLNorm hLSpace hLComplete W hW m H dir D Test
    Value Load Adj hAdj Green HasJets hAll
  let TestFun := {v : V → F // Test v}
  let Pair := Fin 4 → H
  have hV (v : TestFun) : MemLp v.val 2 m :=
    v.property.1.continuous.memLp_of_hasCompactSupport v.property.2.1
  have hD (i : Fin 4) (v : TestFun) : MemLp (D i v.val) 2 m := by
    have hs : Continuous (D i v.val) := by
      have hJ : ContDiff ℝ 0 (fun p : V × V => fderiv ℝ v.val p.1 p.2) :=
        v.property.1.contDiff_fderiv_apply (by simp)
      exact hJ.continuous.comp (continuous_id.prodMk continuous_const)
    exact hs.memLp_of_hasCompactSupport (v.property.2.1.fderiv_apply (𝕜 := ℝ) (dir i))
  let t (v : TestFun) : H := (hV v).toLp v.val
  let td (i : Fin 4) (v : TestFun) : H := (hD i v).toLp (D i v.val)
  have hValueRead (a : H) (v : TestFun) := inner_toLp a (hV v)
  have hDerivativeRead (a : H) (i : Fin 4) (v : TestFun) := inner_toLp a (hD i v)
  let Eqn (f : L) (du : Pair) : Prop := ∀ (i : Fin 4) (v : TestFun),
    inner ℝ (du i) (t v) = -inner ℝ (Value f) (td i v)
  have hEqn (f : L) (du : Pair) : HasJets f du ↔ Eqn f du := by
    constructor
    · intro h i v
      rw [hValueRead,hDerivativeRead]
      exact h i v.val v.property
    · intro h i v hv
      have h' := h i (⟨v,hv⟩ : TestFun)
      rw [hValueRead,hDerivativeRead] at h'
      exact h'
  have hUnique (f : L) (du₁ du₂ : Pair) (h₁ : Eqn f du₁) (h₂ : Eqn f du₂) : du₁ = du₂ := by
    funext i
    apply sub_eq_zero.mp
    apply l2_zero_of_supported_tests hW
    intro v hv
    let z : TestFun := ⟨v,hv⟩
    have h : inner ℝ (du₁ i - du₂ i) (t z) = 0 := by
      rw [inner_sub_left,h₁ i z,h₂ i z,sub_self]
    rwa [hValueRead] at h
  run_tac liftM (recordBoundary "FIXED_TESTS_READ_THE_LITERAL_INTEGRALS_AND_FORCE_UNIQUE_JETS")
  choose jet hJet using fun f : L => (hAll f).2
  have hJetEq (f : L) : Eqn f (jet f) := (hEqn f (jet f)).mp (hJet f)
  let J : L →ₗ[ℝ] Pair :=
    { toFun := jet
      map_add' := by
        intro f g
        apply hUnique (f+g) _ _ (hJetEq (f+g))
        intro i v
        change inner ℝ (jet f i + jet g i) (t v) = -inner ℝ (Value (f+g)) (td i v)
        rw [map_add,inner_add_left,inner_add_left,hJetEq f i v,hJetEq g i v,neg_add]
      map_smul' := by
        intro c f
        apply hUnique (c • f) _ _ (hJetEq (c • f))
        intro i v
        change inner ℝ (c • jet f i) (t v) = -inner ℝ (Value (c • f)) (td i v)
        rw [map_smul,real_inner_smul_left,real_inner_smul_left,hJetEq f i v,mul_neg] }
  have hFib (z : L × Pair) : z ∈ J.graph ↔ Eqn z.1 z.2 := by
    rw [LinearMap.mem_graph_iff]
    exact ⟨fun hz => hz.symm ▸ hJetEq z.1,fun hz => hUnique z.1 _ _ hz (hJetEq z.1)⟩
  have hGraphEq : (J.graph : Set (L × Pair)) =
      ⋂ i : Fin 4, ⋂ v : TestFun,
        {z | inner ℝ (z.2 i) (t v) = -inner ℝ (Value z.1) (td i v)} := by
    ext z
    rw [SetLike.mem_coe,hFib]
    simp only [Set.mem_iInter,Set.mem_setOf_eq,Eqn]
  have hGraph : IsClosed (J.graph : Set (L × Pair)) := by
    rw [hGraphEq]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro v
    have hLhs : Continuous (fun z : L × Pair => inner ℝ (z.2 i) (t v)) :=
      ((continuous_apply i).comp continuous_snd).inner continuous_const
    have hRhs : Continuous (fun z : L × Pair => -inner ℝ (Value z.1) (td i v)) :=
      ((Value.continuous.comp continuous_fst).inner continuous_const).neg
    exact isClosed_eq hLhs hRhs
  run_tac liftM (recordBoundary "CLOSED_GRAPH_FROM_THE_SAME_CONTINUOUS_TEST_EQUALITIES")
  let Jb : L →L[ℝ] Pair := ContinuousLinearMap.ofIsClosedGraph hGraph
  let Input : L →L[ℝ] (H × (H × Pair)) := Value.prod (Load.prod Jb)
  have hInput (f : L) : (Input f).2.2 = jet f := rfl
  refine ⟨Input,?_,?_⟩
  · intro f
    refine ⟨rfl,rfl,(hAll f).1,?_⟩
    rw [hInput]
    exact hJet f
  · intro f du
    constructor
    · intro h
      rw [hInput]
      exact hUnique f du (jet f) ((hEqn f du).mp h) (hJetEq f)
    · intro h
      rw [hInput] at h
      rw [h]
      exact hJet f



run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_flat_green_values_and_four_weak_derivatives_give_one_bounded_input

end KnotHolonomy.ProofExecution20261113.OriginalASDExactFlatGreenInputsGiveOneBoundedLocalJetMap
