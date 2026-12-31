import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1164:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f0f2e1bd7a52_B1164_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := MeasureTheory.Lp Fc 2 muQ;
    let Local := L × (Fin 4 → L) × (Fin 4 → Fin 4 → L);
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Good := fun (theta : Model 4 → Fc) =>
      ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
      ∀ (j : ℤ) (z : Model 4) (v : Fin 0 → Model 4),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
        C.isotropy j (theta z v);
    let JetRel := fun (theta : Model 4 → Fc) (y : Local) =>
      (fun z : Model 4 => y.1 z) =ᵐ[muQ] theta ∧
      (∀ i, (fun z : Model 4 => y.2.1 i z) =ᵐ[muQ] fun z => fderiv ℝ theta z (dir i)) ∧
      (∀ i j, (fun z : Model 4 => y.2.2 i j z) =ᵐ[muQ]
        fun z => fderiv ℝ (fun x => fderiv ℝ theta x (dir j)) z (dir i));
    let Z := (Submodule.span ℝ {y : Local | ∃ theta, Good theta ∧ JetRel theta y}).topologicalClosure;
    ∃ R : Z →L[ℝ] Jnative,
      (∀ y : Z, R y ∈ Xnative) ∧
      (∀ (y : Z) (theta : Model 4 → Fc), Good theta → JetRel theta y.val →
        ∃ core : Core,
          core.val.val = actualOriginalCoverTensorDescend S hGeom s 0 theta ∧
          R y = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 core)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


open KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core

section LinearCompletion

variable {A Y H : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem bounded_return_on_represented_closure (W : Submodule ℝ (A × Y))
    (q : W →ₗ[ℝ] H) (K : Set H) (hK : IsClosed K) (hq : ∀ z, q z ∈ K)
    (C : ℝ) (hC : ∀ z : W, ‖q z‖ ≤ C * ‖z.val.2‖) :
    let Z := (Submodule.span ℝ {y : Y | ∃ a : A, (a,y) ∈ W}).topologicalClosure;
    ∃ R : Z →L[ℝ] H, (∀ z, R z ∈ K) ∧
      ∀ (z : Z) (w : W), z.val = w.val.2 → R z = q w := by
  classical
  let Y₀ : Submodule ℝ Y := W.map (LinearMap.snd ℝ A Y)
  have hy (y : Y) : y ∈ Y₀ ↔ ∃ a : A, (a,y) ∈ W := by
    constructor
    · rintro ⟨⟨a,b⟩,hab,rfl⟩
      exact ⟨a,hab⟩
    · rintro ⟨a,ha⟩
      exact ⟨(a,y),ha,rfl⟩
  have hspan : Submodule.span ℝ {y : Y | ∃ a : A, (a,y) ∈ W} = Y₀ := by
    have hset : {y : Y | ∃ a : A, (a,y) ∈ W} = (Y₀ : Set Y) := Set.ext fun y => (hy y).symm
    rw [hset, Submodule.span_eq]
  dsimp only
  rw [hspan]
  let Z := Y₀.topologicalClosure
  let p : W →ₗ[ℝ] Y := (LinearMap.snd ℝ A Y).comp W.subtype
  let e : W →ₗ[ℝ] Z := p.codRestrict Z fun w =>
    Submodule.le_topologicalClosure _ ((hy _).mpr ⟨w.val.1,w.property⟩)
  have he (w : W) : (e w).val = w.val.2 := rfl
  have hD : DenseRange e := by
    intro x
    rw [closure_subtype]
    apply closure_mono _ x.property
    intro y hy'
    obtain ⟨a,ha⟩ := (hy y).mp hy'
    let w : W := ⟨(a,y),ha⟩
    exact ⟨e w,⟨w,rfl⟩,he w⟩
  have hb : ∃ c : ℝ, ∀ w : W, ‖q w‖ ≤ c * ‖e w‖ := ⟨C,hC⟩
  let R := q.extendOfNorm e
  have hR (w : W) : R (e w) = q w := LinearMap.extendOfNorm_eq hD hb w
  refine ⟨R,?_,?_⟩
  · have hh : ∀ x : Z, x ∈ Set.range e → R x ∈ K := by
      rintro _ ⟨w,rfl⟩
      rw [hR]
      exact hq w
    exact hD.induction hh (hK.preimage R.continuous)
  · intro z w hz
    have hz' : z = e w := Subtype.ext (hz.trans (he w).symm)
    rw [hz', hR]

end LinearCompletion

run_cmd recordBoundary "BOUNDED_LINEAR_RETURN_ON_EXACT_SPAN_CLOSURE"

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace

private abbrev M4 := Model 4
private abbrev V0 := OriginalCoverTensorSpace 0
private abbrev dir (i : Fin 4) : M4 := EuclideanSpace.single i (1 : ℝ)
private abbrev L2 (μ : Measure M4) := MeasureTheory.Lp V0 2 μ
private abbrev Slots (μ : Measure M4) := L2 μ × (Fin 4 → L2 μ) × (Fin 4 → Fin 4 → L2 μ)

section CoordinateRelations
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000

private def d1 (f : M4 → V0) (i : Fin 4) : M4 → V0 := fun z => fderiv ℝ f z (dir i)
private def d2 (f : M4 → V0) (i k : Fin 4) : M4 → V0 := d1 (d1 f k) i

private theorem d1_smooth {f : M4 → V0} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d1 f i) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem d1_add {f g : M4 → V0} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) : d1 (f + g) i = d1 f i + d1 g i := by
  funext z
  change fderiv ℝ (f+g) z (dir i) = fderiv ℝ f z (dir i) + fderiv ℝ g z (dir i)
  rw [fderiv_add ((hf.differentiable (by simp)) z) ((hg.differentiable (by simp)) z), add_apply]

private theorem d1_smul {f : M4 → V0} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 4) :
    d1 (c • f) i = c • d1 f i := by
  funext z
  change fderiv ℝ (c • f) z (dir i) = c • fderiv ℝ f z (dir i)
  rw [fderiv_const_smul ((hf.differentiable (by simp)) z) c, smul_apply]

private theorem d2_add {f g : M4 → V0} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i k : Fin 4) : d2 (f + g) i k = d2 f i k + d2 g i k := by
  unfold d2
  rw [d1_add hf hg, d1_add (d1_smooth hf k) (d1_smooth hg k)]

private theorem d2_smul {f : M4 → V0} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i k : Fin 4) :
    d2 (c • f) i k = c • d2 f i k := by
  unfold d2
  rw [d1_smul hf, d1_smul (d1_smooth hf k)]

private theorem d1_zero (i : Fin 4) : d1 0 i = 0 := by
  funext z
  simp only [d1, fderiv_zero, Pi.zero_apply, zero_apply]

private theorem d2_zero (i k : Fin 4) : d2 0 i k = 0 := by
  simp only [d2, d1_zero]

run_cmd recordBoundary "SMOOTH_ORDINARY_DIFFERENTIATION_LINEAR"

private def JetRel (μ : Measure M4) (f : M4 → V0) (y : Slots μ) : Prop :=
  ((y.1 : M4 → V0) =ᵐ[μ] f) ∧
  (∀ i, ((y.2.1 i : L2 μ) : M4 → V0) =ᵐ[μ] d1 f i) ∧
  ∀ i k, ((y.2.2 i k : L2 μ) : M4 → V0) =ᵐ[μ] d2 f i k

private theorem rel_zero (μ : Measure M4) : JetRel μ 0 0 := by
  refine ⟨Lp.coeFn_zero V0 2 μ,?_,?_⟩
  · intro i; simpa only [d1_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] using
      (Lp.coeFn_zero (E := V0) (p := 2) (μ := μ))
  · intro i k; simpa only [d2_zero, Prod.snd_zero, Pi.zero_apply] using
      (Lp.coeFn_zero (E := V0) (p := 2) (μ := μ))

private theorem ae_add_slot {μ : Measure M4} {f g : M4 → V0} {x y : L2 μ}
    (hx : (x : M4 → V0) =ᵐ[μ] f) (hy : (y : M4 → V0) =ᵐ[μ] g) :
    ((x+y : L2 μ) : M4 → V0) =ᵐ[μ] f+g :=
  (Lp.coeFn_add x y).trans (hx.add hy)

private theorem ae_smul_slot {μ : Measure M4} {f : M4 → V0} {x : L2 μ}
    (c : ℝ) (hx : (x : M4 → V0) =ᵐ[μ] f) :
    ((c • x : L2 μ) : M4 → V0) =ᵐ[μ] c • f :=
  (Lp.coeFn_smul c x).trans (hx.const_smul c)

private theorem rel_add {μ : Measure M4} {f g : M4 → V0} {x y : Slots μ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hx : JetRel μ f x) (hy : JetRel μ g y) :
    JetRel μ (f+g) (x+y) := by
  refine ⟨ae_add_slot hx.1 hy.1,?_,?_⟩
  · intro i
    rw [d1_add hf hg]
    exact ae_add_slot (hx.2.1 i) (hy.2.1 i)
  · intro i k
    rw [d2_add hf hg]
    exact ae_add_slot (hx.2.2 i k) (hy.2.2 i k)

private theorem rel_smul {μ : Measure M4} {f : M4 → V0} {x : Slots μ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (hx : JetRel μ f x) : JetRel μ (c • f) (c • x) := by
  refine ⟨ae_smul_slot c hx.1,?_,?_⟩
  · intro i
    rw [d1_smul hf]
    exact ae_smul_slot c (hx.2.1 i)
  · intro i k
    rw [d2_smul hf]
    exact ae_smul_slot c (hx.2.2 i k)

run_cmd recordBoundary "MEASURED_COORDINATE_RELATIONS_LINEAR"

private def DeckEq (ν : ℕ) (ρ : ℤ → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    (f : M4 → V0) : Prop :=
  ∀ (j : ℤ) (z : M4) (v : Fin 0 → M4),
    f (ASDAdjoint.deckCoordinates ν j z)
      (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) = ρ j (f z v)

private def Good (ν : ℕ) (ρ : ℤ → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    (Q : Set M4) (f : M4 → V0) : Prop :=
  ContDiff ℝ ∞ f ∧ tsupport f ⊆ Q ∧ DeckEq ν ρ f

private theorem good_zero (ν : ℕ) (ρ : ℤ → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    (Q : Set M4) : Good ν ρ Q 0 := by
  refine ⟨contDiff_const,?_,?_⟩
  · change closure (Function.support (0 : M4 → V0)) ⊆ Q
    rw [Function.support_zero, closure_empty]
    exact Set.empty_subset Q
  · intro j z v
    change (0 : ASDAdjoint.AdjointModel) = ρ j 0
    exact ((ρ j).map_zero).symm

private theorem supported_by_closed {Q : Set M4} (hQ : IsClosed Q) {f : M4 → V0}
    (hf : ∀ z ∉ Q, f z = 0) : tsupport f ⊆ Q := by
  apply closure_minimal _ hQ
  intro z hz
  by_contra h
  exact hz (hf z h)

private theorem good_add {ν : ℕ} {ρ : ℤ → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel}
    {Q : Set M4} (hQ : IsClosed Q) {f g : M4 → V0}
    (hf : Good ν ρ Q f) (hg : Good ν ρ Q g) : Good ν ρ Q (f+g) := by
  refine ⟨hf.1.add hg.1,supported_by_closed hQ (fun z hz => ?_),?_⟩
  · have a : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.1 h)
    have b : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.1 h)
    simp [Pi.add_apply, a, b]
  · intro j z v
    simp only [Pi.add_apply, add_apply, hf.2.2 j z v, hg.2.2 j z v, map_add]

private theorem good_smul {ν : ℕ} {ρ : ℤ → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel}
    {Q : Set M4} (hQ : IsClosed Q) {f : M4 → V0}
    (hf : Good ν ρ Q f) (c : ℝ) : Good ν ρ Q (c • f) := by
  refine ⟨hf.1.const_smul c,supported_by_closed hQ (fun z hz => ?_),?_⟩
  · have a : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.1 h)
    simp [Pi.smul_apply, a]
  · intro j z v
    simp only [Pi.smul_apply, smul_apply, hf.2.2 j z v, map_smul]

private def represented (ν : ℕ) (ρ : ℤ → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    (Q : Set M4) (hQ : IsClosed Q) (μ : Measure M4) :
    Submodule ℝ ((M4 → V0) × Slots μ) where
  carrier := {z | Good ν ρ Q z.1 ∧ JetRel μ z.1 z.2}
  zero_mem' := ⟨good_zero ν ρ Q,rel_zero μ⟩
  add_mem' := fun hx hy => ⟨good_add hQ hx.1 hy.1,rel_add hx.1.1 hy.1.1 hx.2 hy.2⟩
  smul_mem' := fun c _ hx => ⟨good_smul hQ hx.1 c,rel_smul hx.1.1 c hx.2⟩

end CoordinateRelations
run_cmd recordBoundary "ACTUAL_DECK_AND_ALL_21_MEASURED_SLOTS_ARE_LINEAR"


private def nativeCoreLinearName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- These are the two kernel-checked native linearity lemmas in the frozen parent closure.
local macro "nativeWeightedJetAdd" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "weightedJet_add"))
local macro "nativeWeightedJetSmul" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "weightedJet_smul"))





private theorem lp_le_of_ae_slot {μ : Measure M4} {u : L2 μ} {f : M4 → V0}
    (he : (u : M4 → V0) =ᵐ[μ] f) (c : ℝ) (hc : ‖u‖ ≤ c) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c := by
  rw [← eLpNorm_congr_ae he, ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hc

private theorem represented_lp_sum_le {μ : Measure M4} {θ : M4 → V0} {y : Slots μ}
    (h : JetRel μ θ y) :
    eLpNorm θ 2 μ + (∑ i, eLpNorm (d1 θ i) 2 μ) +
      (∑ i, ∑ k, eLpNorm (d2 θ i k) 2 μ) ≤ 21 * ENNReal.ofReal ‖y‖ := by
  let k := ENNReal.ofReal ‖y‖
  have h₀ : eLpNorm θ 2 μ ≤ k := lp_le_of_ae_slot h.1 _ (norm_fst_le y)
  have h₁ (i : Fin 4) : eLpNorm (d1 θ i) 2 μ ≤ k :=
    lp_le_of_ae_slot (h.2.1 i) _
      ((norm_le_pi_norm y.2.1 i).trans ((norm_fst_le y.2).trans (norm_snd_le y)))
  have h₂ (i j : Fin 4) : eLpNorm (d2 θ i j) 2 μ ≤ k :=
    lp_le_of_ae_slot (h.2.2 i j) _
      ((norm_le_pi_norm (y.2.2 i) j).trans
        ((norm_le_pi_norm y.2.2 i).trans ((norm_snd_le y.2).trans (norm_snd_le y))))
  calc
    _ ≤ k + (∑ _ : Fin 4, k) + (∑ _ : Fin 4, ∑ _ : Fin 4, k) :=
      add_le_add (add_le_add h₀ (Finset.sum_le_sum fun i _ => h₁ i))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₂ i j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem piLp_two_norm_le_sum {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] (v : PiLp 2 β) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have hv : v = ∑ i, PiLp.single 2 i (v i) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  calc
    ‖v‖ = ‖∑ i, PiLp.single 2 i (v i)‖ := congrArg norm hv
    _ ≤ ∑ i, ‖PiLp.single 2 i (v i)‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => PiLp.norm_single 2 β i _

run_cmd recordBoundary "TWENTY_ONE_LITERAL_L2_NORMS_CONTROL_OPERATOR"



private theorem descend_add
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (f g : M4 → V0)
    (hf : DeckEq ν (S.atlas.charts s).isotropy f)
    (hg : DeckEq ν (S.atlas.charts s).isotropy g)
    (hfg : DeckEq ν (S.atlas.charts s).isotropy (f+g)) :
    let P := ASDGeometry.Complement S.completion;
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
    actualOriginalCoverTensorDescend S hGeom s 0 (f+g) =
      actualOriginalCoverTensorDescend S hGeom s 0 f +
      actualOriginalCoverTensorDescend S hGeom s 0 g := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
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
  dsimp only
  let C := S.atlas.charts s
  funext q
  change actualOriginalCoverTensorDescend S hGeom s 0 (f+g) q =
    actualOriginalCoverTensorDescend S hGeom s 0 f q + actualOriginalCoverTensorDescend S hGeom s 0 g q
  by_cases hq : ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
      ASDAdjoint.coverPoint ν C.chart z = q
  · obtain ⟨z,rfl⟩ := hq
    rw [actual_original_cover_tensor_descend_at_cover S hGeom s 0 (f+g) hfg z,
      actual_original_cover_tensor_descend_at_cover S hGeom s 0 f hf z,
      actual_original_cover_tensor_descend_at_cover S hGeom s 0 g hg z]
    apply ContinuousMultilinearMap.ext
    intro v
    let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
    let w := fun i : Fin 0 => e.symm (v i)
    let L := (C.fiberIsometry z).symm
    change L ((f+g) z.val w) = L (f z.val w) + L (g z.val w)
    simp only [Pi.add_apply, add_apply, map_add]
  · rw [actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 (f+g) q hq,
      actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 f q hq,
      actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 g q hq, zero_add]

private theorem descend_smul
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (c : ℝ) (f : M4 → V0)
    (hf : DeckEq ν (S.atlas.charts s).isotropy f)
    (hcf : DeckEq ν (S.atlas.charts s).isotropy (c • f)) :
    let P := ASDGeometry.Complement S.completion;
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
    actualOriginalCoverTensorDescend S hGeom s 0 (c • f) =
      c • actualOriginalCoverTensorDescend S hGeom s 0 f := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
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
  dsimp only
  let C := S.atlas.charts s
  funext q
  change actualOriginalCoverTensorDescend S hGeom s 0 (c • f) q =
    c • actualOriginalCoverTensorDescend S hGeom s 0 f q
  by_cases hq : ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
      ASDAdjoint.coverPoint ν C.chart z = q
  · obtain ⟨z,rfl⟩ := hq
    rw [actual_original_cover_tensor_descend_at_cover S hGeom s 0 (c • f) hcf z,
      actual_original_cover_tensor_descend_at_cover S hGeom s 0 f hf z]
    apply ContinuousMultilinearMap.ext
    intro v
    let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
    let w := fun i : Fin 0 => e.symm (v i)
    let L := (C.fiberIsometry z).symm
    change L ((c • f) z.val w) = c • L (f z.val w)
    simp only [Pi.smul_apply, smul_apply, map_smul]
  · rw [actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 (c • f) q hq,
      actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 f q hq]
    apply ContinuousMultilinearMap.ext
    intro v
    change (0 : ASDAdjoint.Fiber S.bundle q) = c • 0
    exact (smul_zero c).symm

run_cmd recordBoundary "EXACT_ORIGINAL_NATIVE_DESCENT_LINEAR"


set_option maxHeartbeats 2200000 in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_measured_full_axis_jet_closure_has_a_bounded_original_H2_return : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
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
  dsimp only
  intro hGeom hAdj hTan s Q hQ hQU
  run_tac liftM (recordBoundary "HAVE_LITERAL_ORIGINAL_GEOMETRY_AND_MEASURE")
  let μ := S.measure
  let μQ := (volume : Measure M4).restrict Q
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let C := S.atlas.charts s
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let Native := ASDDomains.JetSpace μ 0 2
  let embed : Core → Native := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let T : (M4 → V0) → ASDAdjoint.CovariantTensor E 0 := actualOriginalCoverTensorDescend S hGeom s 0
  run_tac liftM (recordBoundary "TYPED_NATIVE_DESCENT_AND_CORE_MAP")
  let W : Submodule ℝ ((M4 → V0) × Slots μQ) := represented ν C.isotropy Q hQ.isClosed μQ
  have hGood (w : W) : Good ν C.isotropy Q w.val.1 := w.property.1
  have hRel (w : W) : JetRel μQ w.val.1 w.val.2 := w.property.2
  run_tac liftM (recordBoundary "TYPED_ORIGINAL_REPRESENTED_SUBMODULE")
  let read := fun (T' : ASDAdjoint.CovariantTensor E 0) j =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) T' j
  let sumL2 := fun f : M4 → V0 =>
    eLpNorm f 2 μQ + (∑ i, eLpNorm (d1 f i) 2 μQ) + ∑ i, ∑ k, eLpNorm (d2 f i k) 2 μQ
  have hBparent := the_actual_smooth_full_axis_scalar_value_has_its_same_native_H2_core_and_norm_bound
    S hGeom hAdj hTan s Q hQ hQU
  run_tac liftM (recordBoundary "ACTUAL_B1151_PARENT_APPLIED")
  obtain ⟨B,hB,hBactual⟩ := hBparent
  have hcores (w : W) : ∃ t : Core, t.val.val = T w.val.1 ∧ ∀ j : Fin 3,
      eLpNorm (read (T w.val.1) j.val) 2 μ ≤ B * sumL2 w.val.1 :=
    hBactual w.val.1 (hGood w).1 (hGood w).2.1 (hGood w).2.2
  let a (w : W) : Core := (hcores w).choose
  have ha (w : W) : (a w).val.val = T w.val.1 := (hcores w).choose_spec.1
  have hbound (w : W) (j : Fin 3) :
      eLpNorm (read (T w.val.1) j.val) 2 μ ≤ B * sumL2 w.val.1 :=
    (hcores w).choose_spec.2 j
  run_tac liftM (recordBoundary "HAVE_B1151_SAME_CORE_AND_BOUNDS")
  have hadd (w₁ w₂ : W) : (a (w₁+w₂)).val.val = (a w₁).val.val + (a w₂).val.val := by
    rw [ha (w₁+w₂),ha w₁,ha w₂]
    exact descend_add S hGeom s w₁.val.1 w₂.val.1 (hGood w₁).2.2 (hGood w₂).2.2
      (hGood (w₁+w₂)).2.2
  have hsmul (c : ℝ) (w : W) : (a (c • w)).val.val = c • (a w).val.val := by
    rw [ha (c • w),ha w]
    exact descend_smul S hGeom s c w.val.1 (hGood w).2.2 (hGood (c • w)).2.2
  run_tac liftM (recordBoundary "HAVE_ORIGINAL_DESCENT_ADD_SMUL")
  have haAdd (w₁ w₂ : W) : embed (a (w₁+w₂)) = embed (a w₁) + embed (a w₂) := by
    apply WithLp.ofLp_injective 2
    funext j
    let l₁ := ((a w₁).val.property.2 j).toLp (read (a w₁).val.val j.val)
    let l₂ := ((a w₂).val.property.2 j).toLp (read (a w₂).val.val j.val)
    let l := ((a (w₁+w₂)).val.property.2 j).toLp (read (a (w₁+w₂)).val.val j.val)
    change l = l₁+l₂
    apply Lp.ext
    filter_upwards [((a (w₁+w₂)).val.property.2 j).coeFn_toLp,
      ((a w₁).val.property.2 j).coeFn_toLp, ((a w₂).val.property.2 j).coeFn_toLp,
      Lp.coeFn_add l₁ l₂] with x hl h₁ h₂ hs
    change l x = (l₁+l₂) x
    have hjet := nativeWeightedJetAdd E J g Aref Dref (a w₁).val.val (a w₂).val.val
      (a w₁).val.property.1 (a w₂).val.property.1 j.val
    calc
      l x = read (a (w₁+w₂)).val.val j.val x := hl
      _ = read ((a w₁).val.val + (a w₂).val.val) j.val x :=
        congrArg (fun U : ASDAdjoint.CovariantTensor E 0 => read U j.val x) (hadd w₁ w₂)
      _ = read (a w₁).val.val j.val x + read (a w₂).val.val j.val x := congrFun hjet x
      _ = l₁ x + l₂ x := congrArg₂ (· + ·) h₁.symm h₂.symm
      _ = (l₁+l₂) x := hs.symm
  run_tac liftM (recordBoundary "SAME_NATIVE_LP_ADD")
  have haSmul (c : ℝ) (w : W) : embed (a (c • w)) = c • embed (a w) := by
    apply WithLp.ofLp_injective 2
    funext j
    let l₀ := ((a w).val.property.2 j).toLp (read (a w).val.val j.val)
    let l := ((a (c • w)).val.property.2 j).toLp (read (a (c • w)).val.val j.val)
    change l = c • l₀
    apply Lp.ext
    filter_upwards [((a (c • w)).val.property.2 j).coeFn_toLp, ((a w).val.property.2 j).coeFn_toLp,
      Lp.coeFn_smul c l₀] with x hl h₀ hs
    change l x = (c • l₀) x
    have hjet := nativeWeightedJetSmul E J g Aref Dref (a w).val.val (a w).val.property.1 c j.val
    calc
      l x = read (a (c • w)).val.val j.val x := hl
      _ = read (c • (a w).val.val) j.val x :=
        congrArg (fun U : ASDAdjoint.CovariantTensor E 0 => read U j.val x) (hsmul c w)
      _ = c • read (a w).val.val j.val x := congrFun hjet x
      _ = c • l₀ x := congrArg (c • ·) h₀.symm
      _ = (c • l₀) x := hs.symm
  run_tac liftM (recordBoundary "SAME_NATIVE_LP_SMUL")
  let q : W →ₗ[ℝ] Native :=
    { toFun := fun w => embed (a w), map_add' := haAdd, map_smul' := haSmul }
  let B' := B.toReal * 21
  have hj (w : W) (j : Fin 3) : ‖q w j‖ ≤ B' * ‖w.val.2‖ := by
    have hw := represented_lp_sum_le (hRel w)
    have hmul := mul_le_mul' (le_refl B) hw
    have hnorm : eLpNorm (read (T w.val.1) j.val) 2 μ ≤
        B * (21 * ENNReal.ofReal ‖w.val.2‖) := (hbound w j).trans hmul
    have hfinite : B * (21 * ENNReal.ofReal ‖w.val.2‖) ≠ ⊤ :=
      ENNReal.mul_ne_top hB (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    have hr := ENNReal.toReal_mono hfinite hnorm
    have h21 : (21 : ℝ≥0∞).toReal = 21 := by norm_num
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (norm_nonneg _),h21,← mul_assoc] at hr
    change ‖((a w).val.property.2 j).toLp (read (a w).val.val j.val)‖ ≤ _
    rw [Lp.norm_toLp,ha w]
    exact hr
  run_tac liftM (recordBoundary "NATIVE_COMPONENTS_BOUNDED_BY_LITERAL_21_SLOTS")
  have hOp (w : W) : ‖q w‖ ≤ (3 * B') * ‖w.val.2‖ := by
    calc
      _ ≤ ∑ j : Fin 3, ‖q w j‖ := piLp_two_norm_le_sum (q w)
      _ ≤ ∑ _ : Fin 3, B' * ‖w.val.2‖ := Finset.sum_le_sum fun j _ => hj w j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let X := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2
  have hX : IsClosed X := isClosed_closure (s := Set.range embed)
  have hq (w : W) : q w ∈ X := subset_closure ⟨a w,rfl⟩
  let Z : Submodule ℝ (Slots μQ) :=
    (Submodule.span ℝ {y : Slots μQ | ∃ f : M4 → V0, (f,y) ∈ W}).topologicalClosure
  run_tac liftM (recordBoundary "LITERAL_NATIVE_CLOSURE_READY")
  letI : CompleteSpace Native := inferInstanceAs
    (CompleteSpace (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 2))
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_JET_SPACE_COMPLETE")
  have hReturned : ∃ R : Z →L[ℝ] Native,
      (∀ y : Z, R y ∈ X) ∧ ∀ (y : Z) (w : W), y.val = w.val.2 → R y = q w :=
    bounded_return_on_represented_closure (A := M4 → V0) (Y := Slots μQ) (H := Native)
      W q X hX hq (3*B') hOp
  run_tac liftM (recordBoundary "ACTUAL_DENSE_SPAN_EXTENSION_TYPED")
  have hResult : ∃ R : Z →L[ℝ] Native,
      (∀ y : Z, R y ∈ X) ∧ (∀ (y : Z) (f : M4 → V0),
        Good ν C.isotropy Q f → JetRel μQ f y.val →
        ∃ t : Core, t.val.val = T f ∧ R y = embed t) := by
    obtain ⟨R,hR,htag⟩ := hReturned
    refine ⟨R,hR,?_⟩
    intro y θ hθ hŷ
    let w : W := ⟨(θ,y.val),hθ,hŷ⟩
    have hw : w.val.2 = y.val := rfl
    refine ⟨a w,ha w,?_⟩
    exact htag y w hw.symm
  run_tac liftM (recordBoundary "ORIGINAL_CORE_WITNESS_ON_EACH_REPRESENTED_VALUE")
  exact hResult

run_cmd recordBoundary "ORIGINAL_H2_NATIVE_VALUE_AND_MEASURED_CLOSED_RETURN"
#print axioms the_same_measured_full_axis_jet_closure_has_a_bounded_original_H2_return
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
