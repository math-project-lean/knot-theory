import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule

universe u

set_option backward.isDefEq.respectTransparency false

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1484:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5818e689eeb7_B1484_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

section OrderedBlocks

private theorem append_restrictions {V : Type*} {p r : ℕ} (h : Fin (p+r) → V) :
    Fin.append (fun i : Fin p => h (Fin.castAdd r i)) (fun j : Fin r => h (Fin.natAdd p j)) = h := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

private theorem apply_append {V W : Type*} {p r : ℕ}
    (f : V → W) (v : Fin p → V) (w : Fin r → V) :
    (fun i => f (Fin.append v w i)) = Fin.append (fun i => f (v i)) (fun j => f (w j)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

private theorem apply_cons {V W : Type*} {r : ℕ}
    (f : V → W) (v : V) (w : Fin r → V) :
    (fun i : Fin (r+1) => f (Fin.cons (α := fun _ : Fin (r+1) => V) v w i)) =
      Fin.cons (α := fun _ : Fin (r+1) => W) (f v) (fun j => f (w j)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

private theorem update_append_left {V : Type*} {p r : ℕ}
    (v : Fin p → V) (w : Fin r → V) (i : Fin p) (x : V) :
    Function.update (Fin.append v w) (Fin.castAdd r i) x =
      Fin.append (Function.update v i x) w := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · by_cases he : l = i
    · subst l
      simp
    · have hne : Fin.castAdd r l ≠ Fin.castAdd r i := fun h =>
        he (Fin.ext (congrArg (fun z : Fin (p+r) => z.val) h))
      simp [Function.update_of_ne he, Function.update_of_ne hne]
  · have hne : Fin.natAdd p l ≠ Fin.castAdd r i := by
      intro h
      have hh := congrArg Fin.val h
      change p + l.val = i.val at hh
      omega
    simp [Function.update_of_ne hne]

private theorem update_append_right {V : Type*} {p r : ℕ}
    (v : Fin p → V) (w : Fin r → V) (i : Fin r) (x : V) :
    Function.update (Fin.append v w) (Fin.natAdd p i) x =
      Fin.append v (Function.update w i x) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have hne : Fin.castAdd r l ≠ Fin.natAdd p i := by
      intro h
      have hh := congrArg Fin.val h
      change l.val = p + i.val at hh
      omega
    simp [Function.update_of_ne hne]
  · by_cases he : l = i
    · subst l
      simp
    · have hne : Fin.natAdd p l ≠ Fin.natAdd p i := by
        intro h
        apply he
        apply Fin.ext
        have hh := congrArg Fin.val h
        change p + l.val = p + i.val at hh
        omega
      simp [Function.update_of_ne he, Function.update_of_ne hne]

private def blockProduct {V F G H : Type*}
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p r : ℕ}
    (B : F →L[ℝ] G →L[ℝ] H)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => V) F)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) G) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => V) H := by
  let C : F →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin r => V) H :=
    { toFun := fun x => (B x).toLinearMap.compMultilinearMap b.toMultilinearMap
      map_add' := by
        intro x y
        ext m
        change B (x+y) (b m) = B x (b m) + B y (b m)
        rw [map_add, _root_.add_apply]
      map_smul' := by
        intro s x
        ext m
        change B (s • x) (b m) = s • B x (b m)
        rw [map_smul, _root_.smul_apply] }
  let T : MultilinearMap ℝ (fun _ : Fin p ⊕ Fin r => V) H :=
    (C.compMultilinearMap a.toMultilinearMap).uncurrySum
  refine { toMultilinearMap := T.domDomCongr finSumFinEquiv, cont := ?_ }
  change Continuous (fun m : Fin (p+r) → V =>
    B (a (fun i => m (Fin.castAdd r i))) (b (fun i => m (Fin.natAdd p i))))
  exact (B.continuous.comp (a.cont.comp (continuous_pi (fun i => continuous_apply _)))).clm_apply
    (b.cont.comp (continuous_pi (fun i => continuous_apply _)))

private theorem blockProduct_apply {V F G H : Type*}
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p r : ℕ}
    (B : F →L[ℝ] G →L[ℝ] H)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => V) F)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) G) (m : Fin (p+r) → V) :
    blockProduct B a b m =
      B (a (fun i => m (Fin.castAdd r i))) (b (fun i => m (Fin.natAdd p i))) := rfl

private theorem blockProduct_append {V F G H : Type*}
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p r : ℕ}
    (B : F →L[ℝ] G →L[ℝ] H)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => V) F)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) G) (v : Fin p → V) (w : Fin r → V) :
    blockProduct B a b (Fin.append v w) = B (a v) (b w) := by
  simp only [blockProduct_apply, Fin.append_left, Fin.append_right]

private def blockProductL {V F G H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p r : ℕ}
    (B : F →L[ℝ] G →L[ℝ] H) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => V) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin r => V) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => V) H := by
  let bl := LinearMap.mk₂ ℝ (blockProduct (p := p) (r := r) (V := V) B)
    (fun a a' b => by ext m; simp only [blockProduct_apply, _root_.add_apply, map_add])
    (fun c a b => by ext m; simp only [blockProduct_apply, _root_.smul_apply, map_smul])
    (fun a b b' => by ext m; simp only [blockProduct_apply, _root_.add_apply, map_add])
    (fun c a b => by ext m; simp only [blockProduct_apply, _root_.smul_apply, map_smul])
  refine bl.mkContinuous₂ ‖B‖ ?_
  intro a b
  change ‖blockProduct B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [blockProduct_apply, Fin.prod_univ_add]
  calc
    _ ≤ ‖B‖ * ‖a (fun i => m (Fin.castAdd r i))‖ * ‖b (fun i => m (Fin.natAdd p i))‖ :=
      B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (‖a‖ * ∏ i : Fin p, ‖m (Fin.castAdd r i)‖) *
          (‖b‖ * ∏ i : Fin r, ‖m (Fin.natAdd p i)‖) := by
      gcongr
      · exact a.le_opNorm _
      · exact b.le_opNorm _
    _ = _ := by ring

private theorem block_leibniz_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F) (a da b db u v : F) :
    (B da b + B a db) - (B u b + B a v) = B (da-u) b + B a (db-v) := by
  simp only [map_sub, _root_.sub_apply]
  abel

end OrderedBlocks

run_cmd recordBoundary "ORDERED_BLOCK_ALGEBRA"

private theorem cover_bracket
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {E : FramedSU2Bundle.{u} disk G} {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (a b : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)) :
    C.fiberIsometry z (originalAdjointCommutator (E.Fiber _) a b) =
      originalModelCommutatorBilinear (C.fiberIsometry z a) (C.fiberIsometry z b) := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C.fiberIsometry z _) =
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutatorBilinear _ _)
  rw [C.frame_conjugation, originalModelCommutatorBilinear_full_value, C.frame_conjugation,
    C.frame_conjugation]
  apply ContinuousLinearMap.ext
  intro x
  let U := C.unitaryFrame z
  change U (ASDAdjoint.AdjointFiber.toEnd _ a (ASDAdjoint.AdjointFiber.toEnd _ b (U.symm x)) -
      ASDAdjoint.AdjointFiber.toEnd _ b (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm x))) =
    U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ b (U.symm x))))) -
      U (ASDAdjoint.AdjointFiber.toEnd _ b (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm x)))))
  simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]

run_cmd recordBoundary "COVER_FRAME_BRACKET"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule :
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
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun (q : P) => originalAdjointCommutator (E.Fiber q);
  ∀ (p r : ℕ) (a : Tensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ad a →
    CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r),
      CovariantSobolev.SmoothTensor ad c ∧
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c) ∧
      (∀ (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q),
        c q (Fin.append v w) = Br q (a q v) (b q w)) ∧
      ∀ (q : P) (t : Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t (Fin.append v w)) =
          Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t v)) (b q w) +
          Br q (a q v) (CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w)) := by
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
  letI := G.ambientT2
  intro E J g Aref Dref ad hGeom Tan Tensor Br p r a b ha hb
  let B (q : P) : ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q :=
    originalAdjointCommutatorFamily (E.Fiber q)
  let c : Tensor (p+r) := fun q => blockProduct (p := p) (r := r) (B q) (a q) (b q)
  have hC (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      c q (Fin.append v w) = Br q (a q v) (b q w) :=
    blockProduct_append (B q) (a q) (b q) v w
  let field := CovariantSobolev.VectorField (n := 4) (M := P)
  have hc : CovariantSobolev.SmoothTensor ad c := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J c).mpr
    intro O hO Z hZ q hq
    let X : Fin p → field := fun i => Z (Fin.castAdd r i)
    let Y : Fin r → field := fun j => Z (Fin.natAdd p j)
    have hxy : Fin.append X Y = Z := append_restrictions Z
    let σ : ASDAdjoint.Section E := fun q => a q (fun i => X i q)
    let τ : ASDAdjoint.Section E := fun q => b q (fun j => Y j q)
    have hσ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha O hO X
      (fun i => hZ (Fin.castAdd r i))
    have hτ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J b hb O hO Y
      (fun j => hZ (Fin.natAdd p j))
    obtain ⟨σg,hσg,hσeq⟩ := original_local_smooth_section_has_global_germ
      (F := ad) (V := ASDAdjoint.Fiber E) O hO q hq σ hσ
    obtain ⟨τg,hτg,hτeq⟩ := original_local_smooth_section_has_global_germ
      (F := ad) (V := ASDAdjoint.Fiber E) O hO q hq τ hτ
    have hSmooth := original_native_smooth_adjoint_commutator_is_smooth E J σg τg hσg hτg q
    apply ContMDiffAt.contMDiffWithinAt
    apply hSmooth.congr_of_eventuallyEq
    filter_upwards [hσeq,hτeq] with x hxσ hxτ
    apply congrArg (fun w : ASDAdjoint.Fiber E x => (⟨x,w⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))
    change c x (fun i => Z i x) = Br x (σg x) (τg x)
    rw [hxσ,hxτ,← hxy, apply_append (fun V : field => V x)]
    exact hC x _ _
  have hOrb (hA : ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a)
      (hB : ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨f,hf,hfread,_⟩ := hA s
    obtain ⟨g',hg',hgread,_⟩ := hB s
    let lift := fun z => blockProduct (p := p) (r := r) originalModelCommutatorBilinear (f z) (g' z)
    have hLift : ContDiffOn ℝ ∞ lift (ASDGeometry.uniformizingSource G ν C.chart) := by
      let B' := blockProductL (p := p) (r := r) (V := Model 4) originalModelCommutatorBilinear
      exact (B'.contDiff.comp_contDiffOn hf).clm_apply hg'
    apply original_smooth_native_tensor_lift_is_orbifold E C (p+r) c lift hLift
    intro z m
    let v : Fin p → Model 4 := fun i => m (Fin.castAdd r i)
    let w : Fin r → Model 4 := fun j => m (Fin.natAdd p j)
    have em : Fin.append v w = m := append_restrictions m
    let q := ASDAdjoint.coverPoint ν C.chart z
    let transfer := ASDAdjoint.coverTangent ν C.chart z
    change lift z.val m = C.fiberIsometry z (c q (fun i => transfer (m i)))
    rw [← em]
    have Hleft : lift z.val (Fin.append v w) =
        originalModelCommutatorBilinear (f z.val v) (g' z.val w) :=
      blockProduct_append originalModelCommutatorBilinear (f z.val) (g' z.val) v w
    rw [Hleft, hfread, hgread, apply_append transfer]
    change originalModelCommutatorBilinear
        (C.fiberIsometry z (a q (fun i => transfer (v i))))
        (C.fiberIsometry z (b q (fun i => transfer (w i)))) =
      C.fiberIsometry z (c q (Fin.append (fun i => transfer (v i)) (fun j => transfer (w j))))
    rw [hC]
    exact (cover_bracket C z _ _).symm
  refine ⟨c,hc,hOrb,hC,?_⟩
  intro q t v w
  have hv (i : Fin p) := original_global_smooth_vector_field_with_value q (v i)
  have hw (j : Fin r) := original_global_smooth_vector_field_with_value q (w j)
  choose X hX hXq using hv
  choose Y hY hYq using hw
  obtain ⟨Z,hZ,hZq⟩ := original_global_smooth_vector_field_with_value q t
  let GloballySmooth (F : field) : Prop :=
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun u => (⟨u,F u⟩ : TangentBundle (𝓡 4) P))
  have hXY (i : Fin (p+r)) : GloballySmooth (Fin.append X Y i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hX j
    · simpa only [Fin.append_right] using hY j
  have hXval : (fun i => X i q) = v := funext hXq
  have hYval : (fun j => Y j q) = w := funext hYq
  have hXYval : (fun i => Fin.append X Y i q) = Fin.append v w := by
    rw [apply_append (fun F : field => F q), hXval, hYval]
  have hFormula (k : ℕ) (T : Tensor k) (hT : CovariantSobolev.SmoothTensor ad T)
      (F : Fin k → field) (hF : ∀ i, GloballySmooth (F i)) :
      CovariantSobolev.jetAt ad g Dref.val T 1 q (Fin.cons t (fun i => F i q)) =
        Dref.val (fun u => T u (fun i => F i u)) q t -
          ∑ i : Fin k, T q (fun j =>
            Function.update F i (CovariantSobolev.leviCivitaFormula g (F i) Z) j q) := by
    let prepend := Fin.cons (α := fun _ : Fin (k+1) => field) Z F
    have hs (i : Fin (k+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun u => (⟨u,prepend i u⟩ : TangentBundle (𝓡 4) P)) q := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [prepend, Fin.cons_zero] using (hZ q).mdifferentiableAt (by simp)
      · simpa only [prepend, Fin.cons_succ] using ((hF j) q).mdifferentiableAt (by simp)
    have hPoint : (fun i : Fin (k+1) => prepend i q) =
        Fin.cons t (fun j => F j q) :=
      (apply_cons (fun F : field => F q) Z F).trans
        (congrArg (fun z : Tan q =>
          Fin.cons (α := fun _ : Fin (k+1) => Tan q) z (fun j => F j q)) hZq)
    calc
      _ = AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
          (fun i => prepend i q) := by
        exact (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) _).symm.trans
          (congrArg (AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q) hPoint.symm)
      _ = CovariantSobolev.covariantStep ad g Dref.val k
          (fun Y u => T u (fun i => Y i u)) prepend q :=
        (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g Dref.val T hT q _ hs).symm
      _ = _ := by simp only [CovariantSobolev.covariantStep, prepend, Fin.cons_zero, Fin.cons_succ, hZq]
  let Ac : ASDAdjoint.Section E := fun u => a u (fun i => X i u)
  let Bc : ASDAdjoint.Section E := fun u => b u (fun j => Y j u)
  let Cc : ASDAdjoint.Section E := fun u => c u (fun l => Fin.append X Y l u)
  have hSections : Cc = fun u => Br u (Ac u) (Bc u) := by
    funext u
    change c u (fun l => Fin.append X Y l u) = _
    exact (congrArg (c u) (apply_append (fun F : field => F u) X Y)).trans (hC u _ _)
  have hAc : ASDAdjoint.SmoothSection E J Ac := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
      (fun u => (⟨u, Ac u⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))
    exact contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha
      Set.univ isOpen_univ X (fun i => (hX i).contMDiffOn))
  have hBc : ASDAdjoint.SmoothSection E J Bc := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
      (fun u => (⟨u, Bc u⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))
    exact contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J b hb
      Set.univ isOpen_univ Y (fun i => (hY i).contMDiffOn))
  have hInduced : Dref.val Cc q t = Br q (Dref.val Ac q t) (Bc q) +
      Br q (Ac q) (Dref.val Bc q t) := by
    rw [hSections]
    exact original_native_induced_adjoint_commutator_Leibniz E J Aref Dref Ac Bc hAc hBc q t
  let corrA (i : Fin p) := a q (fun j =>
    Function.update X i (CovariantSobolev.leviCivitaFormula g (X i) Z) j q)
  let corrB (i : Fin r) := b q (fun j =>
    Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) Z) j q)
  let corrC (i : Fin (p+r)) := c q (fun j =>
    Function.update (Fin.append X Y) i
      (CovariantSobolev.leviCivitaFormula g (Fin.append X Y i) Z) j q)
  have hCorrA (i : Fin p) : corrC (Fin.castAdd r i) = Br q (corrA i) (Bc q) := by
    change c q (fun j => Function.update (Fin.append X Y) (Fin.castAdd r i)
      (CovariantSobolev.leviCivitaFormula g (Fin.append X Y (Fin.castAdd r i)) Z) j q) = _
    rw [Fin.append_left, update_append_left, apply_append (fun F : field => F q)]
    exact hC q _ _
  have hCorrB (i : Fin r) : corrC (Fin.natAdd p i) = Br q (Ac q) (corrB i) := by
    change c q (fun j => Function.update (Fin.append X Y) (Fin.natAdd p i)
      (CovariantSobolev.leviCivitaFormula g (Fin.append X Y (Fin.natAdd p i)) Z) j q) = _
    rw [Fin.append_right, update_append_right, apply_append (fun F : field => F q)]
    exact hC q _ _
  have hCorr : (∑ i : Fin (p+r), corrC i) =
      Br q (∑ i : Fin p, corrA i) (Bc q) + Br q (Ac q) (∑ j : Fin r, corrB j) := by
    calc
      _ = (∑ i : Fin p, Br q (corrA i) (Bc q)) +
          ∑ j : Fin r, Br q (Ac q) (corrB j) :=
        (Fin.sum_univ_add corrC).trans (congrArg₂ (· + ·)
          (Finset.sum_congr rfl (fun i hi => hCorrA i))
          (Finset.sum_congr rfl (fun j hj => hCorrB j)))
      _ = _ := by
        change (∑ i : Fin p, B q (corrA i) (Bc q)) +
          (∑ j : Fin r, B q (Ac q) (corrB j)) =
          B q (∑ i : Fin p, corrA i) (Bc q) + B q (Ac q) (∑ j : Fin r, corrB j)
        have hl := map_sum (B q) corrA Finset.univ
        have hEval := congrArg (fun L : ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q =>
          L (Bc q)) hl
        have hl' : B q (∑ i : Fin p, corrA i) (Bc q) =
            ∑ i : Fin p, B q (corrA i) (Bc q) :=
          hEval.trans (_root_.sum_apply Finset.univ (fun i => B q (corrA i)) (Bc q))
        exact congrArg₂ (· + ·) hl'.symm (map_sum (B q (Ac q)) corrB Finset.univ).symm
  have hResultC : CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t (Fin.append v w)) =
      Dref.val Cc q t - (∑ i : Fin (p+r), corrC i) :=
    (congrArg (fun m : Fin (p+r) → Tan q =>
      CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t m)) hXYval.symm).trans
      (hFormula (p+r) c hc (Fin.append X Y) hXY)
  have hResultA : CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t v) =
      Dref.val Ac q t - (∑ i : Fin p, corrA i) :=
    (congrArg (fun m : Fin p → Tan q =>
      CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons t m)) hXval.symm).trans
      (hFormula p a ha X hX)
  have hResultB : CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w) =
      Dref.val Bc q t - (∑ i : Fin r, corrB i) :=
    (congrArg (fun m : Fin r → Tan q =>
      CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t m)) hYval.symm).trans
      (hFormula r b hb Y hY)
  have haq : Ac q = a q v := congrArg (a q) hXval
  have hbq : Bc q = b q w := congrArg (b q) hYval
  calc
    _ = Dref.val Cc q t - (∑ i : Fin (p+r), corrC i) := hResultC
    _ = (Br q (Dref.val Ac q t) (Bc q) + Br q (Ac q) (Dref.val Bc q t)) -
        (Br q (∑ i : Fin p, corrA i) (Bc q) + Br q (Ac q) (∑ i : Fin r, corrB i)) :=
      congrArg₂ (· - ·) hInduced hCorr
    _ = Br q (Dref.val Ac q t - (∑ i : Fin p, corrA i)) (Bc q) +
        Br q (Ac q) (Dref.val Bc q t - (∑ i : Fin r, corrB i)) :=
      block_leibniz_sub (B q) _ _ _ _ _ _
    _ = _ := congrArg₂ (· + ·) (congrArg₂ (Br q) hResultA.symm hbq)
      (congrArg₂ (Br q) haq hResultB.symm)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
