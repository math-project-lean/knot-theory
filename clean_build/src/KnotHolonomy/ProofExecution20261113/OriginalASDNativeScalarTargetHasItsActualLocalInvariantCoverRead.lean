import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead

universe u

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1184:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def coreArithmeticName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

local macro "actualCoreAdd" : term => pure (Lean.mkIdent (coreArithmeticName "core_add"))
local macro "actualCoreSmul" : term => pure (Lean.mkIdent (coreArithmeticName "core_smul"))
local macro "actualJetAdd" : term => pure (Lean.mkIdent (coreArithmeticName "jetMap_add"))
local macro "actualJetSmul" : term => pure (Lean.mkIdent (coreArithmeticName "jetMap_smul"))

private theorem read_graph_on_closure {A L : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] (W : Submodule ℝ (A × L))
    (X : Submodule ℝ A) (hX : (X : Set A) = closure {x | ∃ y, (x,y) ∈ W})
    (D : ℝ) (hD : ∀ w : W, ‖w.val.2‖ ≤ D * ‖w.val.1‖) :
    ∃ read : X →L[ℝ] L,
      (∀ x : X, ‖read x‖ ≤ D * ‖x.val‖) ∧
      (∀ (x : X) (y : L), (x.val,y) ∈ W → read x = y) ∧
      (∀ (Z : Set L), IsClosed Z → (∀ w : W, w.val.2 ∈ Z) → ∀ x : X, read x ∈ Z) := by
  let p := (LinearMap.fst ℝ A L).comp W.subtype
  let e : W →ₗ[ℝ] X := p.codRestrict X fun w => by
    change w.val.1 ∈ (X : Set A)
    rw [hX]
    exact subset_closure ⟨w.val.2, w.property⟩
  let f : W →ₗ[ℝ] L := (LinearMap.snd ℝ A L).comp W.subtype
  have he (w : W) : (e w).val = w.val.1 := rfl
  have hd : DenseRange e := by
    intro x
    rw [closure_subtype]
    have hx := x.property
    change x.val ∈ (X : Set A) at hx
    rw [hX] at hx
    apply closure_mono _ hx
    intro y hy
    obtain ⟨z,hz⟩ := hy
    let w : W := ⟨(y,z),hz⟩
    exact ⟨e w, ⟨w,rfl⟩, he w⟩
  have hb (w : W) : ‖f w‖ ≤ D * ‖e w‖ := hD w
  let read := f.extendOfNorm e
  have hr (w : W) : read (e w) = f w := LinearMap.extendOfNorm_eq hd ⟨D,hb⟩ w
  refine ⟨read, LinearMap.norm_extendOfNorm_apply_le hd D hb, ?_, ?_⟩
  · intro x y hxy
    let w : W := ⟨(x.val,y),hxy⟩
    have heq : x = e w := Subtype.ext (he w).symm
    rw [heq,hr]
    rfl
  · intro Z hZ hw
    have hs (x : X) (hx : x ∈ Set.range e) : read x ∈ Z := by
      obtain ⟨w,rfl⟩ := hx
      rw [hr]
      exact hw w
    exact hd.induction hs (hZ.preimage read.continuous)

private abbrev CoverZero := OriginalCoverTensorSpace 0
private abbrev Base := Model 4
private abbrev Deck := (Base ≃ₗᵢ[ℝ] Base) × (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
private abbrev CoverLp (μ : Measure Base) := Lp CoverZero 2 μ

private theorem deck_on_lp (μ : Measure Base) (g : Deck)
    (hm : MeasurePreserving (g.1.symm : Base → Base) μ μ) :
    ∃ F : CoverLp μ → CoverLp μ, Continuous F ∧ ∀ x : CoverLp μ,
      (fun z => F x z) =ᵐ[μ] fun z => fullCoverTensorDeckValue 0 g (x (g.1.symm z)) := by
  let P : CoverLp μ → CoverLp μ := Lp.compMeasurePreserving (g.1.symm : Base → Base) hm
  let V : CoverLp μ →L[ℝ] CoverLp μ := (fullCoverTensorDeckValue 0 g).compLpL 2 μ
  refine ⟨V ∘ P, V.continuous.comp (Lp.isometry_compMeasurePreserving hm).continuous, ?_⟩
  intro x
  have hp : (fun z => P x z) =ᵐ[μ] fun z => x (g.1.symm z) := Lp.coeFn_compMeasurePreserving x hm
  have hv := (fullCoverTensorDeckValue 0 g).coeFn_compLpL (P x)
  exact hv.trans (hp.mono fun z hz => congrArg (fullCoverTensorDeckValue 0 g) hz)

run_cmd recordBoundary "DENSE_GRAPH_EXTENSION_AND_ACTUAL_DECK_LP_ACTION"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem same_native_zero_target_has_its_literal_local_deck_invariant_L2_read :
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
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    ∀ (q : P) (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
    let Jnative := ASDDomains.JetSpace μ 0 0;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := Lp Cf 2 muQ;
    ∀ X : Submodule ℝ Jnative, (X : Set Jnative) = Xnative →
      ∃ D > (0 : ℝ), ∃ read : X →L[ℝ] L,
        (∀ x : X, ‖read x‖ ≤ D * ‖x.val‖) ∧
        (∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 a →
          ∀ theta : Model 4 → Cf, ContDiffOn ℝ ∞ theta U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
              theta z.val v = C.fiberIsometry z
                (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                  (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : Model 4 => read x z) =ᵐ[muQ] theta) ∧
        ∀ (Gamma : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
          (∀ h : Gamma, MapsTo (h.val.1 : Model 4 → Model 4) Q Q) →
          (∀ h : Gamma, MeasurePreserving (h.val.1.symm : Model 4 → Model 4) muQ muQ) →
          (∀ h : Gamma, ∃ j : ℤ,
            (∀ z : Model 4, h.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
            (∀ v : ad, h.val.2 v = C.isotropy j v)) →
          ∀ (x : X) (h : Gamma),
            (fun z : Model 4 => fullCoverTensorDeckValue 0 h.val (read x (h.val.1.symm z))) =ᵐ[muQ]
              (fun z : Model 4 => read x z) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad μ hGeom s C U q Q hQ hQU Core Jnative Xnative Cf muQ L X hX
  let jet : Core → Jnative := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0
  let Lift (a : Core) (θ : Model 4 → Cf) : Prop :=
    ContDiffOn ℝ ∞ θ U ∧
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
      θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
  have hLift (a : Core) : ∃ θ, Lift a θ := by
    obtain ⟨θ,hθ,hread,_⟩ := a.property s
    exact ⟨θ,hθ,hread⟩
  obtain ⟨D,hD,hLocal⟩ := same_original_raw_core_cover_jet_eLpNorm_by_actual_full_jet_norm
    S hGeom s q 0 0 Q hQ hQU
  have hBound (a : Core) (θ : Model 4 → Cf) (hθ : Lift a θ) :
      eLpNorm θ 2 muQ ≤ ENNReal.ofReal D * ENNReal.ofReal ‖jet a‖ := by
    apply hLocal 0 (by simp) a θ hθ.1
    intro z v
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
    exact hθ.2 z v
  have hMem (a : Core) (θ : Model 4 → Cf) (hθ : Lift a θ) : MemLp θ 2 muQ :=
    (hBound a θ hθ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hNorm (a : Core) (θ : Model 4 → Cf) (hθ : Lift a θ) (y : L)
      (hy : (fun z : Model 4 => y z) =ᵐ[muQ] θ) : ‖y‖ ≤ D * ‖jet a‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hy]
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (hBound a θ hθ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (norm_nonneg _)] at hb
  run_tac liftM (recordBoundary "SAME_CORE_ZERO_LIFT_AND_NATIVE_MEASURED_NORM")
  let cAdd : Core → Core → Core := actualCoreAdd E J S.atlas g μ Aref Dref 0 0
  let cSmul : ℝ → Core → Core := actualCoreSmul E J S.atlas g μ Aref Dref 0 0
  have hjAdd (a b : Core) : jet (cAdd a b) = jet a + jet b :=
    actualJetAdd E J S.atlas g μ Aref Dref 0 0 a b
  have hjSmul (c : ℝ) (a : Core) : jet (cSmul c a) = c • jet a :=
    actualJetSmul E J S.atlas g μ Aref Dref 0 0 c a
  let Rel (w : Jnative × L) : Prop :=
    ∃ a : Core, jet a = w.1 ∧ ∃ θ : Model 4 → Cf, Lift a θ ∧
      ((fun z : Model 4 => w.2 z) =ᵐ[muQ] θ)
  have hZero : Rel 0 := by
    obtain ⟨a,ha⟩ := AdjointCoreSubspace.jetRange_zero E J S.atlas g μ Aref Dref 0 0
    have ha0 : jet a = 0 := ha
    obtain ⟨θ,hθ⟩ := hLift a
    let y : L := (hMem a θ hθ).toLp θ
    have hy : (fun z : Model 4 => y z) =ᵐ[muQ] θ := (hMem a θ hθ).coeFn_toLp
    have hn := hNorm a θ hθ y hy
    rw [ha0,norm_zero,mul_zero] at hn
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    rw [hy0] at hy
    exact ⟨a,ha,θ,hθ,hy⟩
  let W : Submodule ℝ (Jnative × L) :=
    { carrier := {w | Rel w}
      zero_mem' := hZero
      add_mem' := by
        intro x y hx hy
        obtain ⟨a,ha,θ,hθ,hθae⟩ := hx
        obtain ⟨b,hb,ψ,hψ,hψae⟩ := hy
        refine ⟨cAdd a b,(hjAdd a b).trans (congrArg₂ (· + ·) ha hb),θ + ψ,
          ⟨hθ.1.add hψ.1,?_⟩,?_⟩
        · intro z v
          have hab : (cAdd a b).val.val = a.val.val + b.val.val := rfl
          simp only [hab, Pi.add_apply, add_apply, map_add, hθ.2 z v, hψ.2 z v]
        · exact (Lp.coeFn_add x.2 y.2).trans (hθae.add hψae)
      smul_mem' := by
        intro c x hx
        obtain ⟨a,ha,θ,hθ,hθae⟩ := hx
        refine ⟨cSmul c a,(hjSmul c a).trans (congrArg (c • ·) ha),c • θ,
          ⟨hθ.1.const_smul c,?_⟩,?_⟩
        · intro z v
          have hab : (cSmul c a).val.val = c • a.val.val := rfl
          simp only [hab, Pi.smul_apply, smul_apply, map_smul, hθ.2 z v]
        · exact (Lp.coeFn_smul c x.2).trans (hθae.const_smul c) }
  have hImage : {x : Jnative | ∃ y : L, (x,y) ∈ W} = Set.range jet := by
    ext x
    constructor
    · rintro ⟨y,a,ha,θ,hθ,hy⟩
      exact ⟨a,ha⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨θ,hθ⟩ := hLift a
      exact ⟨(hMem a θ hθ).toLp θ,a,rfl,θ,hθ,(hMem a θ hθ).coeFn_toLp⟩
  have hXc : (X : Set Jnative) = closure {x | ∃ y : L, (x,y) ∈ W} := by
    rw [hX,hImage]
    rfl
  have hW (w : W) : ‖w.val.2‖ ≤ D * ‖w.val.1‖ := by
    obtain ⟨a,ha,θ,hθ,hy⟩ := w.property
    exact (hNorm a θ hθ w.val.2 hy).trans_eq (congrArg (fun z => D * ‖z‖) ha)
  obtain ⟨read,hread,hreadCore,hreadClosed⟩ := read_graph_on_closure W X hXc D hW
  refine ⟨D,hD,read,hread,?_,?_⟩
  · intro a x hx θ hθ hθread
    have h : Lift a θ := ⟨hθ,hθread⟩
    let y : L := (hMem a θ h).toLp θ
    have hy : (fun z : Model 4 => y z) =ᵐ[muQ] θ := (hMem a θ h).coeFn_toLp
    have hxy : (x.val,y) ∈ W := ⟨a,hx.symm,θ,h,hy⟩
    rw [hreadCore x y hxy]
    exact hy
  · run_tac liftM (recordBoundary "EXACT_DENSE_NATIVE_TARGET_READ_ON_ALL_SMOOTH_CORES")
    intro Gamma fintypeGamma hMap hPres hAction x h
    obtain ⟨j,hBase,hFiber⟩ := hAction h
    obtain ⟨Dop,hDop,hDopRead⟩ := deck_on_lp muQ h.val (hPres h)
    have hWdeck (w : W) : w.val.2 ∈ {y : L | Dop y = y} := by
      change Dop w.val.2 = w.val.2
      apply Lp.ext
      obtain ⟨a,_,θ,hθ,hy⟩ := w.property
      obtain ⟨φ,hφ,hφread,hφdeck⟩ := a.property s
      have heq : EqOn θ φ U := by
        apply original_full_axis_lift_unique ν C.chart hθ.1.continuousOn hφ.continuousOn
        intro z hz
        apply ContinuousMultilinearMap.ext
        intro v
        exact (hθ.2 ⟨z,hz⟩ v).trans (hφread ⟨z,hz⟩ v).symm
      have hmem : ∀ᵐ z ∂muQ, z ∈ Q := ae_restrict_mem hQ.measurableSet
      have hyφ : (fun z : Model 4 => w.val.2 z) =ᵐ[muQ] φ :=
        hy.trans (hmem.mono fun z hz => heq (hQU hz))
      have hpull : ∀ᵐ z ∂muQ, w.val.2 (h.val.1.symm z) = φ (h.val.1.symm z) :=
        (hPres h).quasiMeasurePreserving.ae hyφ
      filter_upwards [hDopRead w.val.2,hmem,hyφ,hpull] with z hdz hz hyz hpy
      rw [hdz,hpy,hyz]
      have hinv : h.val.1.symm z ∈ Q := hMap h⁻¹ hz
      have hb : ASDAdjoint.deckCoordinates ν j (h.val.1.symm z) = z :=
        (hBase (h.val.1.symm z)).symm.trans (h.val.1.apply_symm_apply z)
      apply ContinuousMultilinearMap.ext
      intro v
      rw [full_cover_tensor_deck_value_apply,hFiber]
      have hv : (fun i : Fin 0 => h.val.1.symm (v i)) = v := Subsingleton.elim _ _
      have hφz := hφdeck j (h.val.1.symm z) (hQU hinv) v
      have hv' : (fun i : Fin 0 => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) (h.val.1.symm z) (v i)) = v :=
        Subsingleton.elim _ _
      rw [hb,hv'] at hφz
      rw [hv]
      exact hφz.symm
    have hx : read x ∈ {y : L | Dop y = y} :=
      hreadClosed _ (isClosed_eq hDop continuous_id) hWdeck x
    have hxeq : Dop (read x) = read x := hx
    simpa only [hxeq] using (hDopRead (read x)).symm

run_cmd recordBoundary "SAME_NATIVE_ZERO_TARGET_LOCAL_READ_AND_DECK_INVARIANCE"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead
