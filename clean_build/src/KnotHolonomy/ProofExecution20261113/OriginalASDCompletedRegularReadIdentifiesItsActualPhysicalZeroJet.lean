import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadsItsActualRegularChartOrdinaryJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1328:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1328_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_1d84f3c31098_B1328_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev ZeroIndex := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0

private def zeroIndex : Fin ASDDomains.coefficientDimension ≃ ZeroIndex where
  toFun i := (Fin.elim0, i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,i⟩
    refine Prod.ext ?_ rfl
    funext j
    exact Fin.elim0 j

private def zeroCoordinates :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ZeroIndex :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ zeroIndex

private theorem zeroCoordinates_apply
    (v : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) (i : ZeroIndex) :
    zeroCoordinates v i = v i.2 := rfl

private theorem related_limit {P V A B : Type*} [MeasurableSpace P] [MeasurableSpace V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure P} {ν : Measure V} {back : V → P}
    (hBack : ∀ {p : P → Prop}, (∀ᵐ q ∂μ, p q) → ∀ᵐ z ∂ν, p (back z))
    (Change : V → A ≃ₗᵢ[ℝ] B)
    {a : ℕ → Lp A 2 μ} {a₀ : Lp A 2 μ} (ha : Tendsto a atTop (𝓝 a₀))
    {b : ℕ → Lp B 2 ν} {b₀ : Lp B 2 ν} (hb : Tendsto b atTop (𝓝 b₀))
    (h : ∀ n, (fun z : V => b n z) =ᵐ[ν] fun z => Change z (a n (back z))) :
    (fun z : V => b₀ z) =ᵐ[ν] fun z => Change z (a₀ (back z)) := by
  obtain ⟨i,hi,hA⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨k,hk,hB⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hb.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hSource : ∀ᵐ z ∂ν, Tendsto (fun n => a (i (k n)) (back z)) atTop (𝓝 (a₀ (back z))) :=
    hBack (hA.mono fun _ ht => ht.comp hk.tendsto_atTop)
  have hTogether : ∀ᵐ z ∂ν, ∀ n, b n z = Change z (a n (back z)) := ae_all_iff.mpr h
  filter_upwards [hSource,hB,hTogether] with z ha' hb' he
  have hChange : Tendsto (fun n => Change z (a (i (k n)) (back z)))
      atTop (𝓝 (Change z (a₀ (back z)))) :=
    ((Change z).continuous.tendsto _).comp ha'
  have hSame : Tendsto (fun n => b (i (k n)) z) atTop (𝓝 (Change z (a₀ (back z)))) :=
    hChange.congr (fun n => (he (i (k n))).symm)
  exact tendsto_nhds_unique hb' hSame

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_regular_h2_read_identifies_the_exact_completed_physical_zero_jet :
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
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let Adj := ASDAdjoint.Fiber E;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let Z0 := fun (T : Tensor) (p : P) => CFCMetricReadout.originalTensorReadout
      (V := Adj) (p := 0) ad g p ASDDomains.coefficientBasis (T p);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let Phys := c.source ∩ c ⁻¹' Q;
      let mQ := (volume : Measure V).restrict Q;
      let L := Lp W0 2 mQ;
      let R := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      ∃ Change : V → J0 ≃ₗᵢ[ℝ] W0,
        (∀ (z : V) (T : Tensor), z ∈ U →
          Change z (Z0 T (c.symm z)) = read0 T z) ∧
        ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
          ∀ (Read : X →L[ℝ] R),
            (∀ (s : Core) (x : X), x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 s →
              let f0 := read0 (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref
                s.val.val s.val.property.1 0);
              (fun z : V => (Read x).1 z) =ᵐ[mQ] f0) →
            (∀ x : X, (fun z : V => (Read x).1 z) =ᵐ[mQ]
              fun z => Change z (x.val.ofLp 0 (c.symm z))) ∧
            ∀ (x : X) (v : P → J0), MemLp v 2 μ →
              (((fun z : V => (Read x).1 z) =ᵐ[mQ] fun z => Change z (v (c.symm z))) ↔
              ((fun p : P => x.val.ofLp 0 p) =ᵐ[μ.restrict Phys] v)) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  intro E J g Aref Dref ad μ hGeom a V c U I0 W0 Adj Tensor J0 bF read0 Z0 Core Jnative Xnative
  intro Q hQ hQU Phys mQ L R
  have changeExists (z : V) (hz : z ∈ U) :
      ∃ H : J0 ≃ₗᵢ[ℝ] W0, ∀ T : Tensor, H (Z0 T (c.symm z)) = read0 T z := by
    let p := c.symm z
    let tr := trivializationAt ad Adj a
    have hp : p ∈ tr.baseSet := hz.2
    let fOld := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p ASDDomains.coefficientBasis
    let bOld : Adj p →ₗᵢ[ℝ] W0 := zeroCoordinates.toLinearIsometry.comp fOld
    let bNew : Adj p ≃ₗᵢ[ℝ] W0 :=
      ((AdjointUnitaryFrame.frameIsometry E J a p hp).trans bF.repr).trans zeroCoordinates
    let back : W0 →ₗᵢ[ℝ] W0 := bOld.comp bNew.symm.toLinearIsometry
    have hSurj : Surjective back := LinearMap.injective_iff_surjective.mp back.injective
    let backward : W0 ≃ₗᵢ[ℝ] J0 := LinearIsometryEquiv.ofSurjective back hSurj
    refine ⟨backward.symm, ?_⟩
    intro T
    let x : Adj p := T p Fin.elim0
    have hOld : (bOld x : J0) = Z0 T p := by
      apply PiLp.ext
      intro i
      have hReadCoeff := congrFun
        (CFCMetricReadout.originalTensorReadout_full_value (V := Adj) (p := 0) ad g p
          ASDDomains.coefficientBasis) (T p)
      change zeroCoordinates (fOld x) i = (Z0 T p) i
      rw [zeroCoordinates_apply]
      change (fOld x) i.2 =
        (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p
          ASDDomains.coefficientBasis (T p)) i
      rw [hReadCoeff]
      have hEmpty :
          (fun j : Fin 0 => CovariantSobolev.metricFrame g p (i.1 j)) = Fin.elim0 :=
        Subsingleton.elim _ _
      change (fOld x) i.2 = CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p
        (T p (fun j : Fin 0 => CovariantSobolev.metricFrame g p (i.1 j))) i.2
      rw [hEmpty]
      rfl
    have hNew : bNew x = read0 T z := by
      apply PiLp.ext
      intro i
      change zeroCoordinates (bF.repr (AdjointUnitaryFrame.frameIsometry E J a p hp x)) i =
        read0 T z i
      rw [zeroCoordinates_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]
      have hFull := congrFun (congrFun
        (AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a bF) T) z
      rw [hFull]
      have hEmpty :
          (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j)) = Fin.elim0 :=
        Subsingleton.elim _ _
      have hFrame :
          (AdjointUnitaryFrame.frameIsometry E J a p hp) x = tr.continuousLinearMapAt ℝ p x := by
        rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' tr hp]
        rfl
      rw [hFrame]
      change inner ℝ (tr.continuousLinearMapAt ℝ p x) (bF i.2) =
        inner ℝ (tr.continuousLinearMapAt ℝ p
          (T p (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j)))) (bF i.2)
      rw [hEmpty]
    apply backward.injective
    rw [backward.apply_symm_apply, ← hOld, ← hNew]
    change bOld x = bOld (bNew.symm (bNew x))
    rw [bNew.symm_apply_apply]
  let Change (z : V) : J0 ≃ₗᵢ[ℝ] W0 :=
    if hz : z ∈ U then Classical.choose (changeExists z hz) else LinearIsometryEquiv.refl ℝ W0
  have hChange (z : V) (T : Tensor) (hz : z ∈ U) :
      Change z (Z0 T (c.symm z)) = read0 T z := by
    change (if hz' : z ∈ U then Classical.choose (changeExists z hz')
      else LinearIsometryEquiv.refl ℝ W0) (show J0 from Z0 T (c.symm z)) = read0 T z
    rw [dite_eq_left hz]
    exact Classical.choose_spec (changeExists z hz) T
  run_tac liftM (recordBoundary "ACTUAL_NORM_PRESERVING_ZERO_READOUT")
  have hQt : Q ⊆ c.target := hQU.trans inter_subset_left
  obtain ⟨hPhys,hMap,lo,hi,hlo,_,_,hLo,hHi,_⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt
  let mPhys := μ.restrict Phys
  let dens := mQ.withDensity (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  have hMapOn : Measure.map c mPhys = dens := hMap
  have hLeft (q : P) (hq : q ∈ Phys) : c.symm (c q) = q := c.left_inv hq.1
  have hPhysicalMeas : MeasurableSet Phys := hPhys.measurableSet
  have hChart : AEMeasurable c mPhys :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ Set.inter_subset_left)
  have hBackHaar : AEMeasurable c.symm mQ :=
    aemeasurable_restrict_of_measurable_subtype hQ.measurableSet
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt).domRestrict.measurable
  have hHigh : dens ≪ mQ := Measure.absolutelyContinuous_of_le_smul hHi
  have hBackDens : AEMeasurable c.symm dens := hBackHaar.mono_ac hHigh
  have hLo0 : ENNReal.ofReal lo ≠ 0 := (ENNReal.ofReal_pos.mpr hlo).ne'
  have hReverse : mQ ≤ (ENNReal.ofReal lo)⁻¹ • dens := calc
    _ = (ENNReal.ofReal lo)⁻¹ • (ENNReal.ofReal lo • mQ) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hLo0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := smul_le_smul_left _ hLo
  have hInvMap : Measure.map c.symm dens = mPhys := calc
    _ = Measure.map c.symm (Measure.map c mPhys) := congrArg (Measure.map c.symm) hMapOn.symm
    _ = Measure.map (c.symm ∘ c) mPhys :=
      (show AEMeasurable c.symm (Measure.map c mPhys) from hMapOn.symm ▸ hBackDens).map_map_of_aemeasurable hChart
    _ = mPhys := (Measure.map_congr (ae_restrict_of_forall_mem hPhysicalMeas hLeft)).trans Measure.map_id
  have hLow : mQ ≪ dens := Measure.absolutelyContinuous_of_le_smul hReverse
  have hPullChart {p : V → Prop} (hp : ∀ᵐ z ∂mQ, p z) : ∀ᵐ q ∂mPhys, p (c q) :=
    ae_of_ae_map hChart (hMapOn.symm ▸ hp.filter_mono hHigh.ae_le)
  have hPullBack {p : P → Prop} (hp : ∀ᵐ q ∂mPhys, p q) : ∀ᵐ z ∂mQ, p (c.symm z) :=
    (ae_of_ae_map hBackDens (hInvMap.symm ▸ hp)).filter_mono hLow.ae_le
  let β : Fin 3 → Type := fun j =>
    ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
  let zero : Jnative →L[ℝ] Lp J0 2 μ := PiLp.proj (𝕜 := ℝ) 2 β 0
  let jet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  have hJet (s : Core) : (fun p : P => zero (jet s) p) =ᵐ[μ] Z0 s.val.val := by
    have hmem := s.val.property.2 (0 : Fin 3)
    refine hmem.coeFn_toLp.trans (.of_forall ?_)
    intro p
    change CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) s.val.val 0 p = Z0 s.val.val p
    have hJetAt : CovariantSobolev.jetAt ad g Dref.val s.val.val 0 p =
        fun v => s.val.val p v := by
      funext v
      change s.val.val p (fun j => FiberBundle.extend (Model 4) (v j) p) = s.val.val p v
      exact congrArg (s.val.val p) (Subsingleton.elim _ _)
    rw [LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) s.val.val 0 p (s.val.val p) hJetAt,one_smul]
    rfl
  refine ⟨Change,hChange,?_⟩
  intro X hX Read hRead
  have hCore (s : Core) (x : X) (hx : x.val = jet s) :
      (fun z : V => (Read x).1 z) =ᵐ[mQ] fun z => Change z (zero x.val (c.symm z)) := by
    have hPrev := hRead s x hx
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero] at hPrev
    have hZ := hPullBack ((hJet s).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [hPrev, hZ, ae_restrict_mem hQ.measurableSet] with z hReadz hJetz hz
    change (Read x).1 z = Change z (zero x.val (c.symm z))
    rw [hx,hJetz,hReadz]
    exact (hChange z s.val.val (hQU hz)).symm
  run_tac liftM (recordBoundary "SAME_CORE_DENSITY_AND_TWO_MEASURE_DIRECTIONS")
  have hCompleted (x : X) :
      (fun z : V => (Read x).1 z) =ᵐ[mQ] fun z => Change z (x.val.ofLp 0 (c.symm z)) := by
    have hx : x.val ∈ Xnative := hX ▸ (show x.val ∈ (X : Set Jnative) from x.property)
    change x.val ∈ closure (range jet) at hx
    obtain ⟨f,hf,hLimit⟩ := mem_closure_iff_seq_limit.mp hx
    choose s hs using hf
    let liftCore (n : ℕ) : X := ⟨jet (s n), by
      change jet (s n) ∈ (X : Set Jnative)
      rw [hX]
      exact subset_closure (mem_range_self (s n))⟩
    have hUnderlying : Tendsto (fun n => (liftCore n).val) atTop (𝓝 x.val) :=
      hLimit.congr (fun n => (hs n).symm)
    have hLift : Tendsto liftCore atTop (𝓝 x) := tendsto_subtype_rng.mpr hUnderlying
    have hNative : Tendsto (fun n => zero (liftCore n).val) atTop (𝓝 (zero x.val)) :=
      (zero.continuous.tendsto x.val).comp hUnderlying
    have hChartRead : Tendsto (fun n => (Read (liftCore n)).1) atTop (𝓝 (Read x).1) :=
      (continuous_fst.tendsto (Read x)).comp ((Read.continuous.tendsto x).comp hLift)
    exact related_limit (fun hp => hPullBack (hp.filter_mono (ae_mono Measure.restrict_le_self)))
      Change hNative hChartRead (fun n => hCore (s n) (liftCore n) rfl)
  refine ⟨hCompleted,?_⟩
  intro x v hv
  constructor
  · intro h
    have hSame : ∀ᵐ z ∂mQ, x.val.ofLp 0 (c.symm z) = v (c.symm z) :=
      ((hCompleted x).symm.trans h).mono fun z hz => (Change z).injective hz
    have hf := hPullChart hSame
    filter_upwards [hf, ae_restrict_mem hPhysicalMeas] with p hp hpPhys
    change x.val.ofLp 0 (c.symm (c p)) = v (c.symm (c p)) at hp
    rwa [hLeft p hpPhys] at hp
  · intro h
    exact (hCompleted x).trans ((hPullBack h).mono fun z hz => congrArg (Change z) hz)

run_cmd recordBoundary "EXACT_ORDINARY_COMPLETED_ZERO_JET_AND_AE_IFF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet
