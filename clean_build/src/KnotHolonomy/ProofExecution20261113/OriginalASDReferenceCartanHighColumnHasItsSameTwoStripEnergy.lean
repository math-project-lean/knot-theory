import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanShellHasItsActualSmoothWeightedCoverJets
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanHighColumnHasItsSameTwoStripEnergy

universe u

open _root_.Topology
open scoped InnerProductSpace
open private zero_iterated_step from
  KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1509:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a4b7e0454eb3_B1509_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open scoped InnerProductSpace

private theorem smoothTransition_deriv_deriv_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv (deriv Real.smoothTransition) x = 0 := by
  have first_zero (t : ℝ) (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
    have hGerm : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℝ)) :=
      (eventually_gt_nhds ht).mono (fun _ h => Real.smoothTransition.one_of_one_le h.le)
    rw [hGerm.deriv_eq,deriv_const]
  have hGerm : deriv Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
    (eventually_gt_nhds hx).mono first_zero
  rw [hGerm.deriv_eq,deriv_const]

private theorem norm_restricted_slot_le
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] {μ : Measure P}
    (A : Set P) (f : Lp F 2 μ) (v : Lp F 2 (μ.restrict A))
    (hv : (fun q : P => v q) =ᵐ[μ.restrict A] fun q => f q) : ‖v‖ ≤ ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hv]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self)

run_cmd recordBoundary "PLATEAU_SECOND_DERIVATIVE_AND_L2_CONTRACTION_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_original_high_reference_cartan_column_is_supported_on_the_same_two_incoming_strips :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let fR := fun q : P => (S.weight q)⁻¹ • Δref cR q;
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
      let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Sob := fun k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
      let jet := fun (k : ℕ) (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
      let coeff := fun (T : Tensor) (j : ℕ) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j;
      ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
        (∀ k, (X k : Set (Jet k)) = Native k) →
        ∀ (encY : X 0 ≃ₜ Sob 0) (readY : X 0 → Tensor) (gRef : ℝ →L[ℝ] X 0),
          (∀ y, (encY y).val = y.val) →
          (∀ y, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 0 S.weight (encY y) (readY y)) →
          (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
          let strip := fun s : Bool × ℕ => {q : P | q ∈ region s.1 ∧
            readTime s.1 q ∈ Set.Ioo ((5/4 : ℝ) + s.2) (13/4 + s.2)};
          let allowed : Finset (Bool × ℕ) := {(false,0),(false,1)};
          let Z := fun j : ℕ => CovariantSobolev.JetValue (n := 4)
            (r := ASDDomains.coefficientDimension) 0 j;
          ∃ (core : ∀ k : ℕ, Core k) (gHigh : ∀ k : ℕ, ℝ →L[ℝ] X k),
            (∀ k, (core k).val.val = fR) ∧
            (∀ k (c : ℝ), (gHigh k c).val = c • jet k (core k)) ∧
            (∀ (k : ℕ) (down : X k →L[ℝ] X 0),
              (∀ y, (down y).val.ofLp 0 = y.val.ofLp 0) →
              down.comp (gHigh k) = gRef) ∧
            ∀ k : ℕ, ∃ D > (0 : ℝ), ∀ c : ℝ,
              ∃ slots : ∀ (j : Fin (k+1)) (s : Bool × ℕ), Lp (Z j.val) 2 (μ.restrict (strip s)),
                (∀ j s, (fun q : P => slots j s q) =ᵐ[μ.restrict (strip s)]
                  fun q => (gHigh k c).val.ofLp j q) ∧
                (∀ s ∉ allowed, ∀ j, slots j s = 0) ∧
                ∀ s : Bool × ℕ, (∑ j, ‖slots j s‖ ^ 2) ≤
                  D * c^2 * (if s ∈ allowed then (1 : ℝ) else 0) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  intro E g Dref ad hGeom hRegular Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj
    preferredTan fixedTan hFrames cyl em off region readTime hOpen hDis hRegion hTimeRead
    hReadHeight hTimeContinuous ζ hζ hζPar χ cR Δref fR J μ Aref b Tensor Jet Native Sob Core jet coeff
    X hX encY readY gRef hEnc hPhys hRef strip allowed Z
  obtain ⟨_,core,gHigh,_,hCore,hHigh,hDown⟩ :=
    OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain.the_original_reference_cartan_column_has_the_same_native_high_value_and_low_read
      S (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2) hGeom hRegular
      region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar X hX encY readY gRef hEnc hPhys hRef
  refine ⟨core,gHigh,hCore,hHigh,hDown,?_⟩
  run_tac liftM (recordBoundary "SAME_NATIVE_CARTAN_CORE_HIGH_COLUMN_AND_LOW_DESCENT")
  have hEnd :=
    (OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds.the_actual_positive_weight_and_reciprocal_have_all_normalized_physical_covariant_bounds_on_the_same_compact_body
      S hGeom (fun e => e = false) hRegular).1
  obtain ⟨hOutside,hInside,_,_⟩ :=
    OriginalASDReferenceCartanShellHasItsActualSmoothWeightedCoverJets.the_same_reference_cartan_column_has_its_literal_shell_and_all_local_weak_jets
      S hGeom hEnd hFrames region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar
  have hStripOpen (s : Bool × ℕ) : IsOpen (strip s) :=
    (hOpen s.1).inter (isOpen_Ioo.preimage (hTimeContinuous s.1))
  have hDeltaZero (s : Bool × ℕ) (hs : s ∉ allowed) (q : P) (hq : q ∈ strip s) :
      Δref cR q 0 = 0 := by
    rcases s with ⟨e,m⟩
    cases e with
    | true =>
      exact hOutside q (fun hqR => Set.disjoint_left.mp hDis hqR hq.1)
    | false =>
      have hm0 : m ≠ 0 := fun hm => hs (by simp [allowed,hm])
      have hm1 : m ≠ 1 := fun hm => hs (by simp [allowed,hm])
      have hm : 2 ≤ m := by omega
      have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have htq : (5/4 : ℝ) + m < readTime false q := hq.2.1
      obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq.1
      rw [hTimeRead false z hz ht] at htq
      have hzGt : (1 : ℝ) < z.2.val - 2 := by linarith
      rw [hInside z hz ht,smoothTransition_deriv_deriv_zero_of_one_lt hzGt,neg_zero,zero_smul]
  have hForceZero (s : Bool × ℕ) (hs : s ∉ allowed) (q : P) (hq : q ∈ strip s) :
      fR q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (S.weight q)⁻¹ • Δref cR q v = (0 : ASDAdjoint.Fiber E q)
    rw [show v = (0 : Fin 0 → Tan q) from Subsingleton.elim _ _,hDeltaZero s hs q hq]
    exact smul_zero _
  have hIter (s : Bool × ℕ) (hs : s ∉ allowed) (j : ℕ) :
      ∀ (Y : Fin (CovariantSobolev.tensorRank 0 j) →
          CovariantSobolev.VectorField (n := 4) (M := P)) (q : P), q ∈ strip s →
        CovariantSobolev.iteratedCovariantJet ad g Dref.val fR j Y q = 0 := by
    induction j with
    | zero =>
      intro Y q hq
      simp [CovariantSobolev.iteratedCovariantJet,hForceZero s hs q hq]
    | succ j ih => exact zero_iterated_step g Dref.val fR (hStripOpen s) j ih
  have hCoeffZero (s : Bool × ℕ) (hs : s ∉ allowed) (j : ℕ) (q : P) (hq : q ∈ strip s) :
      coeff fR j q = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    have h := hIter s hs j
      (fun l => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 l))) q hq
    change CovariantSobolev.jetAt ad g Dref.val fR j q
      (fun l => CovariantSobolev.metricFrame g q (i.1 l)) = 0 at h
    simp [coeff,CovariantSobolev.weightedJet,h]
  run_tac liftM (recordBoundary "EVERY_ACTUAL_COVARIANT_SLOT_VANISHES_OFF_THE_TWO_INCOMING_STRIPS")
  have hMeasured (k : ℕ) (c : ℝ) (j : Fin (k+1)) :
      (fun q : P => (gHigh k c).val.ofLp j q) =ᵐ[μ] fun q => c • coeff fR j.val q := by
    have hv : (gHigh k c).val.ofLp j = c • (jet k (core k)).ofLp j :=
      congrArg (fun x : Jet k => x.ofLp j) (hHigh k c)
    have hj : (fun q : P => (jet k (core k)).ofLp j q) =ᵐ[μ]
        coeff (core k).val.val j.val := ((core k).val.property.2 j).coeFn_toLp
    rw [hCore k] at hj
    rw [hv]
    exact (Lp.coeFn_smul c _).trans (hj.mono (fun q hq => congrArg (fun a : Z j.val => c • a) hq))
  have hStrips :=
    OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads
      S region readTime hOpen hDis hRegion hReadHeight hTimeContinuous
  intro k
  let F (c : ℝ) (j : Fin (k+1)) : Lp (Z j.val) 2 μ := (gHigh k c).val.ofLp j
  let energy : ℝ := ∑ j : Fin (k+1), ‖F 1 j‖ ^ 2
  have hEnergy : 0 ≤ energy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨1 + energy, by linarith,?_⟩
  intro c
  let slots (j : Fin (k+1)) (s : Bool × ℕ) : Lp (Z j.val) 2 (μ.restrict (strip s)) :=
    Classical.choose (hStrips.2.2 0 k j (F c j)) s
  have hSlot (j : Fin (k+1)) (s : Bool × ℕ) :
      (fun q : P => slots j s q) =ᵐ[μ.restrict (strip s)] fun q => F c j q :=
    (Classical.choose_spec (hStrips.2.2 0 k j (F c j))).1 s
  have hSlotZero (s : Bool × ℕ) (hs : s ∉ allowed) (j : Fin (k+1)) : slots j s = 0 := by
    apply Lp.ext
    have hz : (fun q : P => F c j q) =ᵐ[μ.restrict (strip s)] (fun _ => (0 : Z j.val)) := by
      filter_upwards [ae_restrict_of_ae (hMeasured k c j),ae_restrict_mem (hStripOpen s).measurableSet]
        with q hq hqs
      exact hq.trans ((congrArg (fun a : Z j.val => c • a) (hCoeffZero s hs j.val q hqs)).trans (smul_zero _))
    have hZeroLp : (fun q : P => (0 : Lp (Z j.val) 2 (μ.restrict (strip s))) q) =ᵐ[μ.restrict (strip s)]
        (fun _ => (0 : Z j.val)) := Lp.coeFn_zero (Z j.val) 2 (μ.restrict (strip s))
    exact (hSlot j s).trans (hz.trans hZeroLp.symm)
  refine ⟨slots,hSlot,hSlotZero,?_⟩
  have hScale (j : Fin (k+1)) : F c j = c • F 1 j := by
    have he : gHigh k c = c • gHigh k 1 := by
      simpa only [smul_eq_mul,mul_one] using (gHigh k).map_smul c (1 : ℝ)
    exact congrArg (fun x : X k => x.val.ofLp j) he
  have hSumEnergy : (∑ j : Fin (k+1), ‖F c j‖ ^ 2) = energy * c ^ 2 := by
    dsimp only [energy]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hScale j,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  intro s
  by_cases hs : s ∈ allowed
  · rw [ite_eq_left hs,mul_one]
    calc
      _ ≤ ∑ j : Fin (k+1), ‖F c j‖ ^ 2 := Finset.sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_restricted_slot_le (strip s) (F c j) (slots j s) (hSlot j s)) 2)
      _ = energy * c ^ 2 := hSumEnergy
      _ ≤ (1 + energy) * c ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · simp [hs,hSlotZero s hs]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanHighColumnHasItsSameTwoStripEnergy
