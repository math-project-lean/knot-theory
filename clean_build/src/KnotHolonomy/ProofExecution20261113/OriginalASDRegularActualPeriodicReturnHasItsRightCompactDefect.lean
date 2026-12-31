import KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularActualPeriodicReturnHasItsRightCompactDefect

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1256:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7fade9219fe5_B1256_BOUNDARIES.log" .append fun out => do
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
      let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
      let Jnative := ASDDomains.JetSpace μ 0 0;
      let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
      ∀ (Y : Submodule ℝ Jnative), (Y : Set Jnative) = Ynative →
        let Outside := fun y : Y =>
          (fun q : P => y.val 0 q) =ᵐ[μ.restrict Pqᶜ] fun _ => 0;
        ∀ readY : Y →L[ℝ] L,
          (∀ (a : Core) (y : Y), y.val = coreJet a → (fun z : V => readY y z) =ᵐ[muHaar] read0 a.val.val) →
        let Xjet := ASDDomains.JetSpace μ 0 2;
        let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
        ∀ (X : Submodule ℝ Xjet), (X : Set Xjet) = Xnative →
          ∀ (N0 : X →L[ℝ] Y),
            ∀ r : ℕ,
            let A := EuclideanSpace ℝ (Fin r);
            letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
            let Tor := UnitAddTorus (Fin 4);
            let muT := (volume : Measure Tor);
            let H := Lp A 2 muT;
            let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
              (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : Model 4);
            let box : Set (Model 4) := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
            ∀ (ads : A ≃ₗᵢ[ℝ] W0) (x0 : Model 4) (Laff : Model 4 ≃L[ℝ] Model 4),
              let coord := fun x : Model 4 => x0 + Laff x;
              let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
              0 < jac → Measure.map coord (volume : Measure (Model 4)) = ENNReal.ofReal jac⁻¹ • volume →
              Q ⊆ coord '' box →
              let chart := coord ∘ physRead;
              let preQ := chart ⁻¹' Q;
              let chartInv := fun x : V => fun i : Fin 4 =>
                ((((Laff.symm (x - x0)).ofLp i) / (2 * Real.pi) : ℝ) : UnitAddCircle);
              ∀ (χ η : V → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
                ContDiff ℝ ∞ η → tsupport η ⊆ Q →
                (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
              ∀ (Rnative : H →L[ℝ] X), (∀ f : H, Outside (N0 (Rnative f))) →
              ∀ IY : Y →L[ℝ] H,
                (∀ y : Y, (fun z : Tor => IY y z) =ᵐ[muT]
                  preQ.indicator (fun z => ads.symm (readY y (chart z)))) →
              let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let κ := χ ∘ coord;
              let dκ := fun i x => fderiv ℝ κ x (dir i);
              let ddκ := fun i j x => fderiv ℝ (dκ j) x (dir i);
              ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H)
                (a : Fin 4 → Fin 4 → V → ℝ) (b : Fin 4 → V → A →L[ℝ] A) (c : V → A →L[ℝ] A)
                (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
                (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
                (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
                (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
                let Pper := -(∑ i : Fin 4, T i i) +
                  (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
                  (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
                ∀ (M Scut Inv : H →L[ℝ] H)
                  (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
                  (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χ (chart z) • f z) →
                  (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[muT]
                    fun z => dκ i (physRead z) • f z) →
                  (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[muT]
                    fun z => ddκ i j (physRead z) • f z) →
                  J0.comp Scut = M.comp J0 →
                  (∀ i, (D i).comp Scut = M.comp (D i) + (M1 i).comp J0) →
                  (∀ i j, (T i j).comp Scut = M.comp (T i j) +
                    ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) →
                  (∀ f : H, (fun x : V => readY (N0 (Rnative f)) x) =ᵐ[muHaar]
                    fun x => ads (Pper (Scut f) (chartInv x))) →
                  let ER := M.comp M - Pper.comp (Scut.comp (Inv.comp M));
                  IsCompactOperator ER →
                  let B := Rnative.comp (Inv.comp (M.comp IY));
                  ∃ (Back : H →L[ℝ] L) (Retη : L →L[ℝ] Y) (CutY : Y →L[ℝ] Y),
                    (∀ f : H, (fun x : V => Back f x) =ᵐ[muHaar] fun x => ads (f (chartInv x))) ∧
                    (∀ f : L, Outside (Retη f) ∧
                      (fun x : V => readY (Retη f) x) =ᵐ[muHaar] fun x => η x • f x) ∧
                    let KY := Retη.comp (Back.comp (ER.comp IY));
                    CutY - N0.comp B = KY ∧ IsCompactOperator KY ∧
                    (∀ y : Y, Outside (CutY y) ∧
                      (fun x : V => readY (CutY y) x) =ᵐ[muHaar] fun x => (χ x)^2 • readY y x) ∧
                    ∀ (a : Core) (y : Y), y.val = coreJet a →
                      ∀ θ : V → W0, ContDiff ℝ ∞ θ →
                        (fun x : V => readY y x) =ᵐ[muHaar] θ →
                        ∃ aχ : Core,
                          (∀ q v, aχ.val.val q v = fromLocal (fun x => (χ x)^2 • θ x) q) ∧
                          (CutY y).val = coreJet aχ


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev V4 := Model 4

private theorem zero_jet_of_outside_support
    {χ : V4 → ℝ} {coord : V4 → V4} (hCont : Continuous coord)
    {x : V4} (hx : coord x ∉ tsupport χ) :
    χ (coord x) = 0 ∧ ∀ u,
      fderiv ℝ (χ ∘ coord) x u = 0 ∧
      ∀ v, fderiv ℝ (fun y => fderiv ℝ (χ ∘ coord) y v) x u = 0 := by
  have hOpen : ∀ᶠ y in 𝓝 (coord x), y ∈ (tsupport χ)ᶜ :=
    (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
  have h0 : χ ∘ coord =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(hCont.continuousAt (x := x)).tendsto hOpen] with y hy
    change χ (coord y) = 0
    by_contra hn
    exact hy (subset_closure hn)
  have h1 (v : V4) : (fun y => fderiv ℝ (χ ∘ coord) y v) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy
    rw [hy, fderiv_const_apply, zero_apply]
  refine ⟨h0.eq_of_nhds,fun u => ⟨(h1 u).eq_of_nhds,fun v => ?_⟩⟩
  rw [(h1 v).fderiv_eq, fderiv_const_apply, zero_apply]

private abbrev vanishesAE {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (outside : X → Prop) (f : Lp F 2 μ) : Prop :=
  ∀ᵐ x ∂μ, outside x → f x = 0

private theorem vanishesAE_add {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {outside : X → Prop} {f g : Lp F 2 μ}
    (hf : vanishesAE μ outside f) (hg : vanishesAE μ outside g) :
    vanishesAE μ outside (f + g) := by
  filter_upwards [Lp.coeFn_add f g,hf,hg] with x hx hf' hg'
  intro h
  rw [hx, Pi.add_apply, hf' h, hg' h, add_zero]

private theorem vanishesAE_neg {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {outside : X → Prop} {f : Lp F 2 μ}
    (hf : vanishesAE μ outside f) : vanishesAE μ outside (-f) := by
  filter_upwards [Lp.coeFn_neg f,hf] with x hx hxf
  intro h
  rw [hx, Pi.neg_apply, hxf h, neg_zero]

private theorem vanishesAE_sum {X F I : Type*}
    [MeasurableSpace X] [NormedAddCommGroup F] [Fintype I]
    {μ : Measure X} {outside : X → Prop} {f : I → Lp F 2 μ}
    (h : ∀ i, vanishesAE μ outside (f i)) :
    vanishesAE μ outside (∑ i, f i) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f,ae_all_iff.mpr h] with x hx hxf
  intro ho
  rw [hx, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => hxf i ho

run_cmd recordBoundary "ACTUAL_CUTOFF_JETS_VANISH_ON_THE_OPEN_COMPLEMENT"


private theorem equal_reads_on_jet_closure {A E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] [T2Space F] [AddCommMonoid F] [Module ℝ F]
    (Y : Submodule ℝ E) (jet : A → E) (hY : (Y : Set E) = closure (Set.range jet))
    (left right : Y →L[ℝ] F)
    (hCore : ∀ a y, y.val = jet a → left y = right y) : left = right := by
  have hMem (a : A) : jet a ∈ Y := by
    change jet a ∈ (Y : Set E)
    rw [hY]
    exact subset_closure (Set.mem_range_self a)
  let entry (a : A) : Y := ⟨jet a, hMem a⟩
  have hImage : Subtype.val '' Set.range entry = Set.range jet := by
    rw [← Set.range_comp]
    rfl
  have hDense : DenseRange entry := by
    intro y
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hImage]
    exact hY ▸ y.property
  have hClosed : IsClosed {y : Y | left y = right y} :=
    isClosed_eq left.continuous right.continuous
  have hRange : Set.range entry ⊆ {y : Y | left y = right y} := by
    rintro y ⟨a, rfl⟩
    exact hCore a (entry a) rfl
  exact ContinuousLinearMap.ext fun y => hClosed.closure_subset (closure_mono hRange (hDense y))

private theorem transport_affine_ae {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Q : Set V4} {chart : T → V4} {inv : V4 → T} {mass : ℝ}
    (hm : 0 < mass) (hEmb : MeasurableEmbedding chart)
    (hMP : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • (volume : Measure V4).restrict Q))
    (hLeft : ∀ z, inv (chart z) = z) {p : T → Prop} (hp : ∀ᵐ z ∂μ, p z) :
    ∀ᵐ x ∂(volume : Measure V4).restrict Q, p (inv x) := by
  have hs : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q), p (inv (chart z)) :=
    (ae_restrict_of_ae hp).mono fun z hz => by simpa only [hLeft z] using hz
  have ht := (hEmb.ae_map_iff (p := fun x => p (inv x))).2 hs
  rwa [hMP.map_eq, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr hm).ne'] at ht


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_regular_physical_return_gives_the_exact_right_compact_defect : literalOriginalJudgment.{u} := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed hGeom hAdj hTan
    a V c tr U I0 W0 bF decode fromLocal Q hQ hQU muHaar Pq L read0 Core Jnative Ynative coreJet
    Y hY Outside readY hReadY Xjet Xnative X _hX N0 r A
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro Tor muT H physRead box ads x0 Laff coord jac hJac hVol hBox chart preQ chartInv
    χ η hχ hχQ hη hηQ hOne Rnative hNativeSupport IY hIY dir κ dκ ddκ J0 D T
    aCoef bCoef cCoef Au Bu Cu hAu hBu hCu Pper M Scut Inv M1 M2 hM hM1 hM2 hSc0 hSc1 hSc2
    hRight ER hCompact B
  obtain ⟨_,_,otherRead,_,hReadCore,hUnique,hReturn⟩ :=
    OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff.the_same_regular_native_zero_target_reads_and_returns_the_literal_cutoff
      S hGeom hAdj hTan a Q hQ hQU Y hY
  have hSameRead : otherRead = readY := by
    refine equal_reads_on_jet_closure Y coreJet hY otherRead readY ?_
    intro x y hxy
    exact Lp.ext ((hReadCore x y hxy).trans (hReadY x y hxy).symm)
  subst otherRead
  obtain ⟨Retη,hRetη,hReadη,_⟩ := hReturn η hη hηQ
  let χsq : V → ℝ := fun x => (χ x)^2
  have hχsqQ : tsupport χsq ⊆ Q := by
    have hSub : Function.support χsq ⊆ Function.support χ := by
      intro x hx
      change χ x ≠ 0
      intro h
      exact hx (by simp [χsq,h])
    exact (closure_mono hSub).trans hχQ
  obtain ⟨Retχ,hRetχ,hReadχ,hCoreχ⟩ := hReturn χsq (hχ.pow 2) hχsqQ
  let CutY : Y →L[ℝ] Y := Retχ.comp readY
  have hCut (y : Y) : Outside (CutY y) ∧
      (fun x : V => readY (CutY y) x) =ᵐ[muHaar] fun x => (χ x)^2 • readY y x :=
    ⟨hRetχ (readY y),hReadχ (readY y)⟩
  run_tac liftM (recordBoundary "B1239_TARGET_READ_EQUALS_THE_ACTUAL_DENSE_CORE_READ")
  have hBox' : Q ⊆ coord '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    obtain ⟨p,hp,he⟩ := hBox hx
    exact ⟨p,fun i => ⟨(hp i).1,(hp i).2.le⟩,he⟩
  obtain ⟨hEmb,hMeasureChart,hLeft,hChart,read,_,hRead,_⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      A x0 Laff hJac hVol Q hQ hBox'
  have hChartPoint (x : V) (hx : x ∈ Q) : chart (chartInv x) = x := hChart x hx
  have hMass : 0 < ((2 * Real.pi)^4)⁻¹ * jac⁻¹ :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hAE {p : Tor → Prop} (hp : ∀ᵐ z ∂muT, p z) :
      ∀ᵐ x ∂muHaar, p (chartInv x) :=
    transport_affine_ae hMass hEmb hMeasureChart hLeft hp
  have hOnQ : ∀ᵐ x ∂muHaar, x ∈ Q := ae_restrict_mem hQ.isClosed.measurableSet
  let out : A →L[ℝ] W0 := ads.toLinearIsometry.toContinuousLinearMap
  let Back : H →L[ℝ] L := (out.compLpL 2 muHaar).comp read
  have hBack (f : H) : (fun x : V => Back f x) =ᵐ[muHaar] fun x => ads (f (chartInv x)) :=
    (out.coeFn_compLpL (read f)).trans ((hRead f).fun_comp out)
  run_tac liftM (recordBoundary "EXACT_AFFINE_HAAR_READ_AND_ORIGINAL_RETURN_MAP")
  let offχ : Tor → Prop := fun z => chart z ∉ tsupport χ
  have hCoordCont : Continuous coord := continuous_const.add Laff.continuous
  have hZero (z : Tor) (hz : offχ z) :
      χ (chart z) = 0 ∧ ∀ i, dκ i (physRead z) = 0 ∧
        ∀ j, ddκ i j (physRead z) = 0 := by
    obtain ⟨hv, hd⟩ := zero_jet_of_outside_support hCoordCont hz
    exact ⟨hv,fun i => ⟨(hd (dir i)).1,fun j => (hd (dir i)).2 (dir j)⟩⟩
  have hSuppM (f : H) : vanishesAE muT offχ (M f) := by
    filter_upwards [hM f] with z hz
    intro ho
    rw [hz, (hZero z ho).1, zero_smul]
  have hSuppM1 (f : H) (i : Fin 4) : vanishesAE muT offχ (M1 i f) := by
    filter_upwards [hM1 f i] with z hz
    intro ho
    rw [hz, ((hZero z ho).2 i).1, zero_smul]
  have hSuppM2 (f : H) (i j : Fin 4) : vanishesAE muT offχ (M2 i j f) := by
    filter_upwards [hM2 f i j] with z hz
    intro ho
    rw [hz, ((hZero z ho).2 i).2 j, zero_smul]
  have hJ0Cut (f : H) : vanishesAE muT offχ (J0 (Scut f)) := by
    rw [show J0 (Scut f) = M (J0 f) from DFunLike.congr_fun hSc0 f]
    exact hSuppM _
  have hDCut (f : H) (i : Fin 4) : vanishesAE muT offχ (D i (Scut f)) := by
    rw [show D i (Scut f) = M (D i f) + M1 i (J0 f) from DFunLike.congr_fun (hSc1 i) f]
    exact vanishesAE_add (hSuppM _) (hSuppM1 _ _)
  have hTCut (f : H) (i j : Fin 4) : vanishesAE muT offχ (T i j (Scut f)) := by
    rw [show T i j (Scut f) = M (T i j f) + ((M1 i (D j f) + M1 j (D i f)) + M2 i j (J0 f))
      from DFunLike.congr_fun (hSc2 i j) f]
    exact vanishesAE_add (hSuppM _) (vanishesAE_add (vanishesAE_add (hSuppM1 _ _) (hSuppM1 _ _))
      (hSuppM2 _ _ _))
  have hSuppP (f : H) : vanishesAE muT offχ (Pper (Scut f)) := by
    let w := Scut f
    have hAu' (i j : Fin 4) : vanishesAE muT offχ (Au i j (T i j w)) := by
      filter_upwards [hAu (T i j w) i j,hTCut f i j] with z hz hv
      intro ho
      rw [hz,hv ho,smul_zero]
    have hBu' (i : Fin 4) : vanishesAE muT offχ (Bu i (D i w)) := by
      filter_upwards [hBu (D i w) i,hDCut f i] with z hz hv
      intro ho
      rw [hz,hv ho,map_zero]
    have hCu' : vanishesAE muT offχ (Cu (J0 w)) := by
      filter_upwards [hCu (J0 w),hJ0Cut f] with z hz hv
      intro ho
      rw [hz,hv ho,map_zero]
    have hOp : Pper (Scut f) = -(∑ i : Fin 4, T i i w) +
        (∑ i : Fin 4, ∑ j : Fin 4, Au i j (T i j w)) +
        (∑ i : Fin 4, Bu i (D i w)) + Cu (J0 w) := by
      simp only [Pper, w, add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
    rw [hOp]
    exact vanishesAE_add
      (vanishesAE_add
        (vanishesAE_add (vanishesAE_neg (vanishesAE_sum (fun i => hTCut f i i)))
          (vanishesAE_sum (fun i => vanishesAE_sum (fun j => hAu' i j))))
        (vanishesAE_sum hBu')) hCu'
  have hSuppER (f : H) : vanishesAE muT offχ (ER f) := by
    change vanishesAE muT offχ (M (M f) - Pper (Scut (Inv (M f))))
    rw [sub_eq_add_neg]
    exact vanishesAE_add (hSuppM _) (vanishesAE_neg (hSuppP _))
  have hRemoveη (f : H) : (fun x : V => η x • Back (ER f) x) =ᵐ[muHaar] fun x => Back (ER f) x := by
    filter_upwards [hOnQ,hAE (hSuppER f),hBack (ER f)] with x hx hz hb
    by_cases hs : x ∈ tsupport χ
    · have he : η x = 1 := (hOne x hs).eq_of_nhds
      rw [he,one_smul]
    · have hh : offχ (chartInv x) := by
        change chart (chartInv x) ∉ tsupport χ
        rw [hChartPoint x hx]
        exact hs
      have hBZ : Back (ER f) x = 0 := hb.trans ((congrArg ads (hz hh)).trans (map_zero ads))
      rw [hBZ,smul_zero]
  run_tac liftM (recordBoundary "SAME_COMPACT_PERIODIC_DEFECT_IS_READ_WHERE_ETA_IS_ONE")
  let KY : Y →L[ℝ] Y := Retη.comp (Back.comp (ER.comp IY))
  have hBackDefect (y : Y) :
      (fun x : V => Back (ER (IY y)) x) =ᵐ[muHaar]
        fun x => (χ x)^2 • readY y x - readY (N0 (B y)) x := by
    let v := IY y
    let f := Inv (M v)
    have hR : (fun x : V => readY (N0 (B y)) x) =ᵐ[muHaar]
        fun x => ads (Pper (Scut f) (chartInv x)) := hRight f
    have hERValue : ∀ᵐ z ∂muT, ER v z = M (M v) z - Pper (Scut f) z :=
      Lp.coeFn_sub (M (M v)) (Pper (Scut f))
    filter_upwards [hOnQ, hBack (ER v), hAE hERValue, hAE (hM (M v)), hAE (hM v),
      hAE (hIY y), hR] with x hx hb hERx hm2 hm1 hIy hNx
    have hIn : chartInv x ∈ preQ := by
      change chart (chartInv x) ∈ Q
      rw [hChartPoint x hx]
      exact hx
    have hV : v (chartInv x) = ads.symm (readY y x) := by
      exact hIy.trans (by rw [Set.indicator_of_mem hIn, hChartPoint x hx])
    have hM2x : ads (M (M v) (chartInv x)) = (χ x)^2 • readY y x := by
      change M (M v) (chartInv x) = χ (chart (chartInv x)) • M v (chartInv x) at hm2
      change M v (chartInv x) = χ (chart (chartInv x)) • v (chartInv x) at hm1
      rw [hm2,hm1,hChartPoint x hx,hV,map_smul,map_smul,ads.apply_symm_apply,smul_smul,pow_two]
    calc
      _ = ads (ER v (chartInv x)) := hb
      _ = ads (M (M v) (chartInv x)) - ads (Pper (Scut f) (chartInv x)) := by rw [hERx,map_sub]
      _ = _ := by rw [hM2x, ← hNx]
  have hOutsideSub {y y' : Y} (hy : Outside y) (hy' : Outside y') : Outside (y-y') := by
    change (fun p : P => (y.val 0-y'.val 0) p) =ᵐ[μ.restrict Pqᶜ] (fun _ => 0)
    have hSub := ae_restrict_of_ae (s := Pqᶜ) (Lp.coeFn_sub (y.val 0) (y'.val 0))
    filter_upwards [hSub,hy,hy'] with p hp h₁ h₂
    rw [hp,Pi.sub_apply,h₁,h₂,sub_self]
  have hKY (y : Y) : readY (CutY y - N0 (B y)) = readY (KY y) := by
    rw [map_sub]
    apply Lp.ext
    have h₁ : (fun x : V => (readY (CutY y) - readY (N0 (B y))) x) =ᵐ[muHaar]
        fun x => (χ x)^2 • readY y x - readY (N0 (B y)) x :=
      (Lp.coeFn_sub _ _).trans ((hCut y).2.sub Filter.EventuallyEq.rfl)
    have h₂ : (fun x : V => readY (KY y) x) =ᵐ[muHaar] fun x => Back (ER (IY y)) x :=
      (hReadη (Back (ER (IY y)))).trans (hRemoveη (IY y))
    exact h₁.trans ((hBackDefect y).symm.trans h₂.symm)
  have hDefect : CutY - N0.comp B = KY := by
    apply ContinuousLinearMap.ext
    intro y
    change CutY y - N0 (B y) = KY y
    exact hUnique _ _ (hOutsideSub (hCut y).1 (hNativeSupport (Inv (M (IY y)))))
      (hRetη (Back (ER (IY y)))) (hKY y)
  have hKYCompact : IsCompactOperator KY :=
    ((hCompact.comp_clm IY).clm_comp Back).clm_comp Retη
  refine ⟨Back,Retη,CutY,hBack,fun f => ⟨hRetη f,hReadη f⟩,?_⟩
  exact ⟨hDefect,hKYCompact,hCut,fun _ y _ θ hθ hRead => hCoreχ (readY y) θ hθ hRead⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_regular_physical_return_gives_the_exact_right_compact_defect

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularActualPeriodicReturnHasItsRightCompactDefect
