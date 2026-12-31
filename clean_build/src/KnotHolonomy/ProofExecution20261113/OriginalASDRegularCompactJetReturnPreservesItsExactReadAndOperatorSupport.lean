import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1252:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aef4b920a2d0_B1252_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem closedSpanSubmodule {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : Set A) :
    let Z := (Submodule.span ℝ s).topologicalClosure
    ∀ (M : Submodule ℝ Z), IsClosed (M : Set Z) →
      (∀ y : Z, y.val ∈ s → y ∈ M) → ∀ y : Z, y ∈ M := by
  intro Z M hM hgen y
  let B := M.map Z.subtype
  have hZ : IsClosed (Z : Set A) := (Submodule.span ℝ s).isClosed_topologicalClosure
  have hB : IsClosed (B : Set A) := by
    change IsClosed ((Subtype.val : Z → A) '' (M : Set Z))
    exact hZ.isClosedMap_subtype_val _ hM
  have hsB : s ⊆ B := by
    intro a ha
    let v : Z := ⟨a, (Submodule.le_topologicalClosure _) (Submodule.subset_span ha)⟩
    exact ⟨v, hgen v ha, rfl⟩
  have hspan : Submodule.span ℝ s ≤ B := Submodule.span_le.mpr hsB
  have hy : y.val ∈ B := closure_minimal hspan hB y.property
  obtain ⟨v, hv, he⟩ := hy
  exact Subtype.ext he ▸ hv

private theorem closedKernel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    IsClosed ((LinearMap.ker A.toLinearMap : Submodule ℝ E) : Set E) := by
  change IsClosed (A ⁻¹' {0})
  exact isClosed_singleton.preimage A.continuous

private theorem eqOn_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f g : E → F} (he : EqOn f g U) (v : E) :
    EqOn (fun x => fderiv ℝ f x v) (fun x => fderiv ℝ g x v) U := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact he hz
  exact DFunLike.congr_fun h.fderiv_eq v

private theorem lp_eq_of_ae_read {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {Q U : Set E} (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {x y : Lp F 2 (μ.restrict Q)} {f g : E → F}
    (hx : (fun z => x z) =ᵐ[μ.restrict Q] f) (hy : (fun z => y z) =ᵐ[μ.restrict Q] g)
    (hfg : EqOn f g U) : x = y := by
  apply Lp.ext
  filter_upwards [hx, hy, ae_restrict_mem hQ] with z h1 h2 hz
  exact h1.trans ((hfg (hQU hz)).trans h2.symm)

private def restrictLpRaw {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) : Lp F 2 η :=
  ((Lp.memLp f).mono_measure h).toLp f

private theorem restrictLpRaw_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    (fun x => restrictLpRaw h f x) =ᵐ[η] fun x => f x :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private def restrictLpL {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) : Lp F 2 μ →L[ℝ] Lp F 2 η := by
  let f : Lp F 2 μ →ₗ[ℝ] Lp F 2 η :=
    { toFun := restrictLpRaw h
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [restrictLpRaw_read h (x+y),ae_mono h (Lp.coeFn_add x y),
          Lp.coeFn_add (restrictLpRaw h x) (restrictLpRaw h y),
          restrictLpRaw_read h x,restrictLpRaw_read h y] with a hxy hsum hr hx hy
        change restrictLpRaw h (x+y) a = (restrictLpRaw h x+restrictLpRaw h y) a
        rw [hxy,hsum,hr]
        change x a + y a = restrictLpRaw h x a + restrictLpRaw h y a
        rw [hx,hy]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [restrictLpRaw_read h (c • x),ae_mono h (Lp.coeFn_smul c x),
          Lp.coeFn_smul c (restrictLpRaw h x),restrictLpRaw_read h x] with a hcx hsm hr hx
        change restrictLpRaw h (c • x) a = (c • restrictLpRaw h x) a
        rw [hcx,hsm,hr]
        change c • x a = c • restrictLpRaw h x a
        rw [hx] }
  refine f.mkContinuous 1 fun g => ?_
  change ‖restrictLpRaw h g‖ ≤ 1 * ‖g‖
  rw [one_mul,Lp.norm_def,eLpNorm_congr_ae (restrictLpRaw_read h g),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ h)

private theorem restrictLpL_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    (fun x => restrictLpL h f x) =ᵐ[η] fun x => f x :=
  restrictLpRaw_read h f

private theorem restrictLpL_zero_iff {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    restrictLpL h f = 0 ↔ (fun x => f x) =ᵐ[η] 0 := by
  constructor
  · intro hz
    exact (restrictLpL_read h f).symm.trans (hz.symm ▸ Lp.coeFn_zero (E := F) (p := 2) (μ := η))
  · intro hz
    exact Lp.ext ((restrictLpL_read h f).trans (hz.trans (Lp.coeFn_zero F 2 η).symm))


run_cmd recordBoundary "CLOSED_SPAN_AND_RESTRICTION"

set_option linter.style.haveILetI false in
theorem the_same_regular_compact_jet_return_is_read_exactly_and_preserves_target_support :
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
      let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
      let CoreY := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
      let JY := ASDDomains.JetSpace μ 0 0;
      let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let targetJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
      ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
        ∀ (readX : X →L[ℝ] Local),
          (∀ (s : Core) (x : X), x.val = coreJet s →
            let f0 := read0 (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref
              s.val.val s.val.property.1 0);
            JetRel f0 (readX x)) →
        ∀ (R : Z →L[ℝ] Jnative),
          (∀ (y : Z) (f : V → W0), Good f → JetRel f y.val →
            ∃ x : Core, (∀ p v, x.val.val p v = fromLocal f p) ∧ R y = coreJet x) →
        ∃ Ret : Z →L[ℝ] X,
          (∀ y : Z, (Ret y).val = R y) ∧
          (∀ y : Z, readX (Ret y) = y.val) ∧
          ∀ (Y : Submodule ℝ JY), (Y : Set JY) = Ynative →
            ∀ N0 : X →L[ℝ] Y,
              (∀ s : Core, ∃ b : CoreY,
                b.val.val = (fun p => (S.weight p)⁻¹ • scalarNativeDeltaCore E J g Aref Dref
                  (fun q => S.weight q • s.val.val q) p) ∧
                ∀ x : X, x.val = coreJet s → (N0 x).val = targetJet b) →
              ∀ y : Z, (fun p : P => (N0 (Ret y)).val 0 p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0 := by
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
  intro E J g Aref Dref ad μ hGeom a V c tr U I0 W0 bF decode fromLocal Q hQ hQU
    muHaar Pq L dir Core Jnative Xnative Local Good JetRel Z read0 CoreY JY Ynative
    coreJet targetJet X hX readX hRead R hR
  let Gen : Set Local := {y | ∃ f, Good f ∧ JetRel f y}
  have hClosedX : IsClosed (X : Set Jnative) := by
    rw [hX]
    exact isClosed_closure
  let M : Submodule ℝ Z := X.comap R.toLinearMap
  have hM : IsClosed (M : Set Z) := hClosedX.preimage R.continuous
  have hRX (y : Z) : R y ∈ X := by
    apply closedSpanSubmodule Gen M hM _ y
    intro z hz
    obtain ⟨f, hf, hj⟩ := hz
    obtain ⟨x, _, hRx⟩ := hR z f hf hj
    change R z ∈ (X : Set Jnative)
    rw [hX, hRx]
    exact subset_closure ⟨x, rfl⟩
  let Ret : Z →L[ℝ] X := R.codRestrict X hRX
  have hRet (y : Z) : (Ret y).val = R y := rfl
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hReadGen (y : Z) (hy : y.val ∈ Gen) : readX (Ret y) = y.val := by
    obtain ⟨f, hf, hj⟩ := hy
    obtain ⟨x, hx, hRx⟩ := hR y f hf hj
    obtain ⟨T, hT, _, hEqT, _, _, _⟩ :=
      OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
        S hGeom a Q hQ hQU f hf.1 hf.2
    have hxt : x.val.val = T := by
      funext p
      apply ContinuousMultilinearMap.ext
      intro v
      exact (hx p v).trans (hT p v).symm
    have hEqOn : EqOn (read0 x.val.val) f U := by
      rw [hxt]
      exact hEqT
    have hReadJ := hRead x (Ret y) ((hRet y).trans hRx)
    dsimp only at hReadJ
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero] at hReadJ
    obtain ⟨h0, h1, h2⟩ := hReadJ
    obtain ⟨h0', h1', h2'⟩ := hj
    apply Prod.ext
    · exact lp_eq_of_ae_read hQ.measurableSet hQU h0 h0' hEqOn
    · apply Prod.ext
      · funext i
        exact lp_eq_of_ae_read hQ.measurableSet hQU (h1 i) (h1' i)
          (eqOn_fderiv_apply hU hEqOn (dir i))
      · funext i j
        exact lp_eq_of_ae_read hQ.measurableSet hQU (h2 i j) (h2' i j)
          (eqOn_fderiv_apply hU (eqOn_fderiv_apply hU hEqOn (dir j)) (dir i))
  let D : Z →L[ℝ] Local := readX.comp Ret - Z.subtypeL
  have hReadRet (y : Z) : readX (Ret y) = y.val := by
    have hm : y ∈ LinearMap.ker D.toLinearMap := by
      apply closedSpanSubmodule Gen _ (closedKernel D) _ y
      intro z hz
      change readX (Ret z) - z.val = 0
      exact sub_eq_zero.mpr (hReadGen z hz)
    have hD : readX (Ret y) - y.val = 0 := hm
    exact sub_eq_zero.mp hD
  have hQt : Q ⊆ c.target := fun z hz => (hQU hz).1
  have hPq : IsCompact Pq :=
    (OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt).1
  refine ⟨Ret, hRet, hReadRet, ?_⟩
  intro Y hY N0 hN0
  have hSuppGen (y : Z) (hy : y.val ∈ Gen) :
      (fun p : P => (N0 (Ret y)).val 0 p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0 := by
    obtain ⟨f, hf, hj⟩ := hy
    obtain ⟨x, hx, hRx⟩ := hR y f hf hj
    have hxOff (p : P) (hp : p ∉ Pq) : x.val.val p = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      rw [zero_apply, hx]
      by_cases hh : p ∈ c.source ∧ p ∈ tr.baseSet
      · have hfz : f (c p) = 0 := by
          by_contra hn
          exact hp ⟨hh.1, hf.2 (subset_closure (show c p ∈ Function.support f from hn))⟩
        simp [fromLocal, hh, hfz, decode]
      · simp [fromLocal, hh]
    have hlim : Tendsto (fun _ : ℕ => coreJet x) atTop (𝓝 (Ret y).val) := by
      rw [hRet, hRx]
      exact tendsto_const_nhds
    exact
      (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
        S Pq hPq.isClosed).2 X Y hX hY N0 hN0 (Ret y) (fun _ => x) (fun _ => hxOff) hlim
  let C0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let p0 : JY →L[ℝ] Lp C0 2 μ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0
  let toOutside : Lp C0 2 μ →L[ℝ] Lp C0 2 (μ.restrict Pqᶜ) :=
    restrictLpL Measure.restrict_le_self
  let F : Z →L[ℝ] Lp C0 2 (μ.restrict Pqᶜ) :=
    toOutside.comp (p0.comp (Y.subtypeL.comp (N0.comp Ret)))
  intro y
  have hK : y ∈ LinearMap.ker F.toLinearMap := by
    apply closedSpanSubmodule Gen _ (closedKernel F) _ y
    intro z hz
    change toOutside ((N0 (Ret z)).val 0) = 0
    exact (restrictLpL_zero_iff Measure.restrict_le_self _).mpr (hSuppGen z hz)
  have hzero : toOutside ((N0 (Ret y)).val 0) = 0 := hK
  exact (restrictLpL_zero_iff Measure.restrict_le_self _).mp hzero

run_cmd recordBoundary "RETURN_READ_AND_OPERATOR_SUPPORT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport
