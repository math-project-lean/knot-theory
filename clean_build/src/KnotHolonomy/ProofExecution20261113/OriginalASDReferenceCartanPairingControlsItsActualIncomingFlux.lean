import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedPhysicalCartanColumnHasItsActualAntisymmetricGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanPairingControlsItsActualIncomingFlux

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1385:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c6f80c2d7c52_B1385_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration
open scoped InnerProductSpace

open Lean Elab Term in
elab "pinned1385% " mod:ident nm:ident : term => do
  let moduleName := Name.str (Name.str (Name.str .anonymous "KnotHolonomy") "ProofExecution20261113")
    (mod.getId.toString)
  let name := mkPrivateNameCore moduleName (moduleName ++ nm.getId)
  Lean.Meta.mkConstWithFreshMVarLevels name

private theorem step_second_zero_right {t : ℝ} (ht : 1 < t) :
    deriv (deriv Real.smoothTransition) t = 0 := by
  have hn : ∀ᶠ x in 𝓝 t, x ∈ Ioi (1 : ℝ) :=
    isOpen_Ioi.mem_nhds (show t ∈ Ioi (1 : ℝ) from ht)
  have h : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℝ)) :=
    hn.mono fun x hx =>
      Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < x from hx))
  have hconst : deriv (fun _ : ℝ => (1 : ℝ)) = (fun _ : ℝ => (0 : ℝ)) := by
    funext x
    simp only [deriv_const]
  rw [h.deriv.deriv.eq_of_nhds,hconst,deriv_const]

private theorem step_second_zero_left {t : ℝ} (ht : t < 0) :
    deriv (deriv Real.smoothTransition) t = 0 := by
  have hn : ∀ᶠ x in 𝓝 t, x ∈ Iio (0 : ℝ) :=
    isOpen_Iio.mem_nhds (show t ∈ Iio (0 : ℝ) from ht)
  have h : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) :=
    hn.mono fun x hx =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt (show x < 0 from hx))
  have hconst : deriv (fun _ : ℝ => (0 : ℝ)) = (fun _ : ℝ => (0 : ℝ)) := by
    funext x
    simp only [deriv_const]
  rw [h.deriv.deriv.eq_of_nhds,hconst,deriv_const]

private theorem step_second_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖deriv (deriv Real.smoothTransition) t‖ ≤ M := by
  have hs : ContDiff ℝ ((∞ : ℕ∞ω) + 1 + 1) Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv (deriv Real.smoothTransition)) := hs.deriv'.deriv'.continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun t => ?_⟩
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · exact (hM t h).trans (le_max_left _ _)
  · have hz : deriv (deriv Real.smoothTransition) t = 0 := by
      by_cases ht : t < 0
      · exact step_second_zero_left ht
      · exact step_second_zero_right (lt_of_not_ge (fun he => h ⟨le_of_not_gt ht,he⟩))
    rw [hz,norm_zero]
    exact le_max_right _ _

private theorem cutoff_eq_from_same_profile {P : Type*} (region : Set P)
    (cut cut' : P → ℝ) (hOut : ∀ q ∉ region, cut q = 0)
    (hOut' : ∀ q ∉ region, cut' q = 0) (hIn : EqOn cut cut' region) : cut = cut' := by
  funext q
  by_cases hq : q ∈ region
  · exact hIn hq
  · exact (hOut q hq).trans (hOut' q hq).symm

private theorem finite_incoming_strip {P F : Type*} [MeasurableSpace P] [MeasurableSpace F]
    (μ : Measure P) (s K : Set P) (hK : MeasurableSet K) (m : Measure F) [IsFiniteMeasure m]
    (c : F × ↥(Ioi (1 : ℝ)) → P) (hc : Measurable c)
    (hMap : Measure.map c (m.prod ((volume : Measure ℝ).comap (Subtype.val : ↥(Ioi (1 : ℝ)) → ℝ))) =
      μ.restrict s)
    (hi : ℝ) (hHeight : ∀ z, c z ∈ K → z.2.val ≤ hi) :
    μ (K ∩ s) < ⊤ := by
  let Time := ↥(Ioi (1 : ℝ))
  let dt := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ)
  let I : Set ℝ := Ioc 1 hi
  let tail : Set Time := Subtype.val ⁻¹' I
  have hPre : c ⁻¹' K ⊆ (univ : Set F) ×ˢ tail :=
    fun z hz => ⟨mem_univ _,z.2.property,hHeight z hz⟩
  have hTime : dt tail < ⊤ := by
    have hTimeMap : Measure.map (Subtype.val : Time → ℝ) dt =
        (volume : Measure ℝ).restrict (Ioi 1) :=
      map_comap_subtype_coe measurableSet_Ioi volume
    have hEq : dt tail = (volume : Measure ℝ) (I ∩ Ioi 1) := by
      rw [← Measure.map_apply measurable_subtype_coe (show MeasurableSet I from measurableSet_Ioc),
        hTimeMap,Measure.restrict_apply (show MeasurableSet I from measurableSet_Ioc)]
    rw [hEq]
    have hSub : I ∩ Ioi 1 ⊆ Icc (1 : ℝ) hi := fun _ hx => ⟨hx.1.1.le,hx.1.2⟩
    exact (measure_mono hSub).trans_lt isCompact_Icc.measure_lt_top
  have hProd : (m.prod dt) ((univ : Set F) ×ˢ tail) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top m univ) hTime
  rw [← Measure.restrict_apply hK,← hMap,Measure.map_apply hc hK]
  exact (measure_mono hPre).trans_lt hProd

set_option linter.style.haveILetI false in
private theorem shorter_restricted_bound {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure P) (s : Set P) (hs : MeasurableSet s) (hFin : μ s < ⊤)
    (f : P → F) (hm : Measurable f) (B : ℝ) (hB : ∀ p, ‖f p‖ ≤ B)
    (hZero : ∀ p ∉ s, f p = 0) : MemLp f 2 μ := by
  letI : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hFin.ne
  have xx : MemLp f 2 (μ.restrict s) :=
    MemLp.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have he : s.indicator f = f := by
    funext x
    by_cases h : x ∈ s
    · exact indicator_of_mem h _
    · exact (indicator_of_notMem h _).trans (hZero x h).symm
  simpa only [he] using (memLp_indicator_iff_restrict hs).2 xx

private theorem scalar_slot_norm {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    ‖(WithLp.toLp 2 (fun p : (Fin 0 → Fin 4) × Fin r => v p.2) :
      EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r))‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  simp

run_cmd recordBoundary "ACTUAL_FINITE_STRIP_AND_ORIGINAL_PROFILE_ESTIMATES"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 22000000 in
set_option synthInstance.maxHeartbeats 360000 in
theorem the_same_reference_cartan_pairing_equals_every_actual_incoming_cutoff_flux :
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
  let ab := Completion.Ambient disk;
  let cyl := UnitS3 × Completion.PositiveTime;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let φstep := Real.smoothTransition;
  let d := fun (u : P → ℝ) (q : P) => mvfderiv (𝓡 4) u q;
  let off := fun e z => endMap e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
    ∀ cutCyl : ∀ e, Cyl e ≃ₜ (region e : Set P),
      (∀ e (z : Cyl e),
        (((cutCyl e z).val : P).val : Completion.Ambient disk) =
        endMap e (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)) →
      (∀ e (z : Cyl e), r e (cutCyl e z).val = z.2.val) →
      (∀ e, Measure.map (fun z : Cyl e => (cutCyl e z).val) (cylVol e) =
        S.measure.restrict (region e)) →
    let μ := S.measure;
    let Dref := S.nativeAdjoint;
    let B := S.bundle;
    let Tensor := ASDAdjoint.CovariantTensor B 0;
    let Δ := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore B S.adjoint g S.reference.val.val Dref;
    ∀ (ζ : Tensor),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber B))) (region false) →
      (∀ q ∈ region false, ∀ i : Fin 4,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
    ∀ (χR : P → ℝ),
      (∀ q ∉ region false, χR q = 0) →
      (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
        χR (ASDGeometry.endPoint G false z hz) = φstep (z.2.val-2)) →
    let cR : Tensor := fun q => χR q • ζ q;
    let β := ASDDomains.coefficientBasis;
    let zero := fun (T : Tensor) => CovariantSobolev.weightedJet ad g Dref.val β
      (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : Tensor) => CovariantSobolev.weightedJet ad g Dref.val β
      (fun _ => 1) T (1 : ℕ);
    MemLp (grad cR) 2 μ →
    (∀ q ∉ region false, Δ cR q 0 = 0) →
    (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
      let q := ASDGeometry.endPoint G false z hz;
      Δ cR q 0 = (-deriv (deriv φstep) (z.2.val-2)) • ζ q 0) →
    ∀ (v : Tensor),
      CovariantSobolev.SmoothTensor ad v → ASDAdjoint.OrbifoldSmoothTensor B S.atlas 0 v →
      (∀ᵐ q : P ∂μ, Δ v q 0 = 0) →
    ∀ (σ : P → ℝ),
      (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
        let q := ASDGeometry.endPoint G false z hz;
        let T := ASDGeometry.endVector G false z hz (0,1);
        σ q = inner ℝ (Dref.val (fun p => v p 0) q T) (ζ q 0)) →
    ∀ (slope : ℝ → ℝ),
      (∀ t : Time, slope t.val = ∫ y : E false, σ (cutCyl false (y,t)).val ∂(baseVol false)) →
    let ρ := fun (n : ℕ) (t : ℝ) =>
      2 * (1 - φstep (t - (3 + (n : ℝ)))) * deriv φstep (t - (3 + (n : ℝ)));
    Integrable (fun q : P => inner ℝ (v q 0) (Δ cR q 0)) μ ∧
    ∀ n : ℕ,
      Integrable (fun t : ℝ => ρ n t * slope t) (volume : Measure ℝ) ∧
      (∫ t : ℝ, ρ n t * slope t) = (∫ q : P, inner ℝ (v q 0) (Δ cR q 0) ∂μ)


:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro ab cyl endMap g ad φstep d off hGeom Adj Tan AdjMap TanMap hAdj hTan
    region r hOpen hDisj hRegion hClock
  intro timeSet Time E Cyl baseVol timeVol cylVol cutCyl hActualCyl hTimeCyl hMapCyl
  intro μ Dref B Tensor Δ ζ hζ hζJet hζUnit χR hRoff hRtime cR β zero grad hGradR hΔoff hΔtime
  intro v hv hvOrb hHarm σ hσ slope hSlope ρ
  obtain ⟨Λ,_,hΛ,hCut,hχ,_,⟨D,hD,hDBound⟩,hAmbient,hCartan⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hGeom region r hOpen hDisj hRegion hClock
  obtain ⟨ΛF,_,hΛF,hCutF,_,_,_,hCartanFlux⟩ :=
    OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage.the_same_original_reference_cutoff_flux_is_its_signed_incoming_time_average
      S hGeom region r hOpen hDisj hRegion hClock cutCyl hActualCyl hTimeCyl hMapCyl
  let cut (e : Bool) (a : ℝ) (q : P) := Λ e a q.val
  let cutF (e : Bool) (a : ℝ) (q : P) := ΛF e a q.val
  let t0 (n : ℕ) : ℝ := 3 + (n : ℝ)
  have ht0 (n : ℕ) : 1 < t0 n := by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let χA (n : ℕ) (x : ab) := 1 - Λ false (t0 n) x - Λ true (t0 n) x
  let χ (n : ℕ) (q : P) := χA n q.val
  let χF (n : ℕ) (q : P) := 1 - cutF false (t0 n) q - cutF true (t0 n) q
  have hCutEq (e : Bool) (a : ℝ) (ha : 1 < a) : cutF e a = cut e a := by
    apply cutoff_eq_from_same_profile (region e)
    · intro q hq
      exact image_eq_zero_of_notMem_tsupport (fun hs => hq ((hCutF e a ha).2.1 hs))
    · intro q hq
      exact image_eq_zero_of_notMem_tsupport (fun hs => hq ((hCut e a ha).2.1 hs))
    · intro q hq
      obtain ⟨z,hz,ht,he⟩ := (hRegion e q).mp hq
      rw [← he]
      change ΛF e a (endMap e z) = Λ e a (endMap e z)
      exact ((hΛF e a ha).2.1 z).trans ((hΛ e a ha).2.1 z).symm
  have hRSame : χR = cut false 2 := by
    apply cutoff_eq_from_same_profile (region false) χR (cut false 2) hRoff
    · intro q hq
      exact image_eq_zero_of_notMem_tsupport (fun hs => hq ((hCut false 2 (by norm_num)).2.1 hs))
    · intro q hq
      obtain ⟨z,hz,ht,he⟩ := (hRegion false q).mp hq
      rw [← he]
      exact (hRtime z hz ht).trans ((hΛ false 2 (by norm_num)).2.1 z).symm
  have hChiSame (n : ℕ) : χF n = χ n := by
    funext q
    change 1 - cutF false (t0 n) q - cutF true (t0 n) q =
      1 - cut false (t0 n) q - cut true (t0 n) q
    rw [hCutEq false _ (ht0 n),hCutEq true _ (ht0 n)]
  have hcRM : cR = (fun q : P => cut false 2 q • ζ q) :=
    congrArg (fun χ₀ : P → ℝ => fun q : P => χ₀ q • ζ q) hRSame
  let cRF : Tensor := fun q : P => cutF false 2 q • ζ q
  have hcRF : cRF = cR := by
    change (fun q : P => cutF false 2 q • ζ q) = cR
    rw [hCutEq false 2 (by norm_num),← hcRM]
  have hcR : CovariantSobolev.SmoothTensor ad cR := by
    rw [hcRM]
    exact (hCartan ζ hζ hζJet).1
  have hcRoff (q : P) (hq : q ∉ region false) : cR q 0 = 0 := by
    change χR q • ζ q 0 = 0
    rw [hRoff q hq,zero_smul]
  have hUnit (q : P) : ‖cR q 0‖ ≤ 1 := by
    by_cases hq : q ∈ region false
    · have hBounds := ((hCut false 2 (by norm_num)).2.2.1 q)
      change ‖χR q • ζ q 0‖ ≤ 1
      rw [hRSame,norm_smul,Real.norm_eq_abs,abs_of_nonneg hBounds.1,hζUnit q hq,mul_one]
      exact hBounds.2
    · rw [hcRoff q hq,norm_zero]
      exact zero_le_one
  have hDeltaS : CovariantSobolev.SmoothTensor ad (Δ cR) :=
    original_scalar_native_delta_core_smooth B S.adjoint g S.reference.val.val Dref cR hcR
  obtain ⟨M,hM,hStep⟩ := step_second_bounded
  have hΔB (q : P) : ‖Δ cR q 0‖ ≤ M := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,he⟩ := (hRegion false q).mp hq
      have hΔ := hΔtime z hz ht
      dsimp only at hΔ
      rw [he] at hΔ
      rw [hΔ,norm_smul,norm_neg,hζUnit q hq,mul_one]
      exact hStep (z.2.val - 2)
    · rw [hΔoff q hq,norm_zero]
      exact hM
  have hPairAgree (n : ℕ) (q : P) :
      (χ n q)^2 * inner ℝ (v q 0) (Δ cR q 0) = inner ℝ (v q 0) (Δ cR q 0) := by
    by_cases hq : q ∈ region false
    · by_cases hr : r false q ≤ 3
      · have hTimeBound : (3 : ℝ) ≤ t0 n := by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have he := (hχ n).2.2.1 false q hq (hr.trans hTimeBound)
        change χ n q = 1 at he
        rw [he,one_pow,one_mul]
      · obtain ⟨z,hz,ht,hzq⟩ := (hRegion false q).mp hq
        have hTime := hClock false z hz ht
        rw [hzq] at hTime
        have hh : 1 < z.2.val - 2 := by linarith [lt_of_not_ge hr]
        have hd := hΔtime z hz ht
        dsimp only at hd
        rw [hzq,step_second_zero_right hh,neg_zero,zero_smul] at hd
        rw [hd,inner_zero_right,mul_zero]
    · rw [hΔoff q hq,inner_zero_right,mul_zero]
  run_tac liftM (recordBoundary "SAME_PHYSICAL_PROFILES_AND_ENTIRE_CARTAN_SOURCE_PAIRING")
  let k := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry k
  let gradIso (T : Tensor) (q : P) := iso (grad T q)
  let cutRead (a : P → ℝ) (T : Tensor) (q : P) := iso (WithLp.toLp 2
    (fun i : CovariantSobolev.JetIndex (n := 4) (r := k) 0 1 =>
      d a q (CovariantSobolev.metricFrame g q (i.1 ⟨0,by decide⟩)) *
        zero T q ((fun j => Fin.elim0 j),i.2)))
  let flux (a : P → ℝ) (T U : Tensor) (q : P) :=
    a q * inner ℝ (gradIso T q) (cutRead a U q)
  have hFlux (n : ℕ) (hp : Integrable (flux (χ n) cR v) μ) (hd : Integrable (flux (χ n) v cR) μ) :
      Integrable (fun t : ℝ => ρ n t * slope t) (volume : Measure ℝ) ∧
      2 * ((∫ q : P, flux (χ n) cR v q ∂μ) - ∫ q : P, flux (χ n) v cR q ∂μ) =
        ∫ t : ℝ, ρ n t * slope t := by
    have hh := (((hCartanFlux ζ hζ hζJet).2.2.2.2 v hv σ hσ).2 slope hSlope n)
    change Integrable (flux (χF n) cRF v) μ → Integrable (flux (χF n) v cRF) μ →
      Integrable (fun t : ℝ => ρ n t * slope t) (volume : Measure ℝ) ∧
      2 * ((∫ q : P, flux (χF n) cRF v q ∂μ) - ∫ q : P, flux (χF n) v cRF q ∂μ) =
        ∫ t : ℝ, ρ n t * slope t at hh
    rw [hChiSame n,hcRF] at hh
    exact hh hp hd
  let ZeroSlot := CovariantSobolev.JetValue (n := 4) (r := k) 0 0
  letI : MeasurableSpace ZeroSlot := borel ZeroSlot
  letI : BorelSpace ZeroSlot := ⟨rfl⟩
  have hZeroNorm (T : Tensor) (q : P) : ‖zero T q‖ = ‖T q 0‖ := by
    let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber B) ad q β
    have ee := ((pinned1385% OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
      actual_scalar_zero_and_first_jet_coordinates) B S.adjoint g Dref.val T q).1
    change zero T q = WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin k => F (T q 0) i.2) at ee
    rw [ee,scalar_slot_norm]
    exact F.norm_map _
  have hZeroOfValue (T : Tensor) (q : P) (h : T q 0 = 0) : zero T q = 0 := by
    apply norm_eq_zero.mp
    rw [hZeroNorm,h,norm_zero]
  have hZeroMeas (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) : Measurable (zero T) :=
    (OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 T hT (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))) 0
  have hcCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom hAdj hTan
  let Core := ASDDomains.OrbifoldCore B S.adjoint S.atlas g μ S.reference.val.val Dref 0 2
  let whole : P → ℝ := fun q => inner ℝ (v q 0) (Δ cR q 0)
  have hEach (n : ℕ) : Integrable whole μ ∧
      Integrable (fun t : ℝ => ρ n t * slope t) (volume : Measure ℝ) ∧
      (∫ t : ℝ, ρ n t * slope t) = ∫ q : P, whole q ∂μ := by
    obtain ⟨hχA,hχK,hχLifts,hχM,hχHeight⟩ := hAmbient n
    let C := tsupport (χA n)
    let s : Set P := (Subtype.val : P → ab) ⁻¹' C
    let μC := μ.restrict s
    have hsClosed : IsClosed s := (isClosed_tsupport (χA n)).preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → ab))
    have hs : MeasurableSet s := hsClosed.measurableSet
    let m := n+2
    obtain ⟨hηA,hηK,hηLifts,_,_⟩ := hAmbient m
    let ηA := χA m
    let η := χ m
    have hLarge : (4 : ℝ)+(n : ℝ) < t0 m := by dsimp [m,t0]; push_cast; linarith
    have hNo (e : Bool) (q : P) (hq : q ∈ s) : q.val ∉ tsupport (Λ e (t0 m)) := by
      intro h
      obtain ⟨z,hz,hqz⟩ := (hΛ e (t0 m) (ht0 m)).2.2 h
      change endMap e z = q.val at hqz
      have hqC : q.val ∈ tsupport (χA n) := hq
      have hzC : endMap e z ∈ tsupport (χA n) := hqz.symm ▸ hqC
      exact (not_le_of_gt hLarge) (hz.trans (hχHeight e z hzC))
    have hOneGerm (q : P) (hq : q ∈ s) : η =ᶠ[𝓝 q] (fun _ => 1) := by
      have hcont : Tendsto (Subtype.val : P → ab) (𝓝 q) (𝓝 q.val) := continuous_subtype_val.continuousAt
      have hOut (e : Bool) : (fun p : P => Λ e (t0 m) p.val) =ᶠ[𝓝 q] (fun _ => 0) :=
        hcont.eventually (notMem_tsupport_iff_eventuallyEq.mp (hNo e q hq))
      filter_upwards [hOut false,hOut true] with p hf ht
      change 1 - Λ false (t0 m) p.val - Λ true (t0 m) p.val = 1
      rw [hf,ht,sub_zero,sub_zero]
    let W : Tensor := fun q => η q • v q
    have hW : CovariantSobolev.SmoothTensor ad W :=
      original_smooth_scalar_mul_tensor B S.adjoint η (hχ m).1 0 v hv
    have hWOrb : ASDAdjoint.OrbifoldSmoothTensor B S.atlas 0 W := by
      intro a
      let A := S.atlas.charts a
      let F := ASDGeometry.uniformizingMap G ν A.chart
      obtain ⟨θ,hθ,hθRead,hθDeck⟩ := hvOrb a
      obtain ⟨hηL,hηDeck⟩ := hηLifts a
      refine ⟨fun x => ηA (F x) • θ x,hηL.smul hθ,?_,?_⟩
      · intro z y
        let q := ASDAdjoint.coverPoint ν A.chart z
        change ηA (F z.val) • θ z.val y =
          A.fiberIsometry z (η q • v q (fun i => ASDAdjoint.coverTangent ν A.chart z (y i)))
        rw [map_smul,hθRead z y]
        rfl
      · intro j x hx y
        have hd : ηA (F (ASDAdjoint.deckCoordinates ν j x)) = ηA (F x) := hηDeck j hx
        change ηA (F (ASDAdjoint.deckCoordinates ν j x)) •
          θ (ASDAdjoint.deckCoordinates ν j x)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) x (y i)) =
          A.isotropy j (ηA (F x) • θ x y)
        rw [map_smul,hd,hθDeck j x hx y]
    have hWZero (q : P) (hq : q.val ∉ tsupport ηA) : W q = 0 := by
      have hz : ηA q.val = 0 := image_eq_zero_of_notMem_tsupport hq
      change ηA q.val • v q = 0
      rw [hz]
      apply ContinuousMultilinearMap.ext
      intro y
      change (0 : ℝ) • v q y = 0
      exact zero_smul ℝ (v q y)
    obtain ⟨a,ha⟩ := hcCore W (tsupport ηA) hηK hWZero hW hWOrb
    have hWL0 : MemLp (zero W) 2 μ := by
      rw [← ha]
      exact a.val.property.2 ⟨0,by decide⟩
    have hWL1 : MemLp (grad W) 2 μ := by
      rw [← ha]
      exact a.val.property.2 ⟨1,by decide⟩
    have hSame0 (q : P) (hq : q ∈ s) : zero W q = zero v q := by
      have he := (hOneGerm q hq).eq_of_nhds
      have hw : W q 0 = v q 0 := by
        change η q • v q 0 = _
        rw [he,one_smul]
      have hWCoord := ((pinned1385% OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
        actual_scalar_zero_and_first_jet_coordinates) B S.adjoint g Dref.val W q).1
      have hvCoord := ((pinned1385% OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
        actual_scalar_zero_and_first_jet_coordinates) B S.adjoint g Dref.val v q).1
      rw [hw] at hWCoord
      exact hWCoord.trans hvCoord.symm
    have hSame1 (q : P) (hq : q ∈ s) : grad W q = grad v q := by
      have he : ∀ᶠ p in 𝓝 q, W p 0 = v p 0 :=
        (hOneGerm q hq).mono (fun p hp => by change η p • v p 0 = _; rw [hp,one_smul])
      have hWs := original_smooth_scalar_tensor_has_smooth_native_section B S.adjoint W hW
      have hvs := original_smooth_scalar_tensor_has_smooth_native_section B S.adjoint v hv
      have hc := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hWs q).mdifferentiableAt (by simp)) ((hvs q).mdifferentiableAt (by simp))
        (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) he
      apply PiLp.ext
      intro i
      have hWCoord := ((pinned1385% OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
        actual_scalar_zero_and_first_jet_coordinates) B S.adjoint g Dref.val W q).2 i
      have hvCoord := ((pinned1385% OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
        actual_scalar_zero_and_first_jet_coordinates) B S.adjoint g Dref.val v q).2 i
      rw [hc] at hWCoord
      exact hWCoord.trans hvCoord.symm
    have hAEOn : ∀ᵐ q ∂μC, q ∈ s := ae_restrict_mem hs
    have hv0 : MemLp (zero v) 2 μC :=
      MemLp.ae_eq (hAEOn.mono hSame0) (hWL0.restrict s)
    have hv1 : MemLp (gradIso v) 2 μC :=
      iso.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
        (MemLp.ae_eq (hAEOn.mono hSame1) (hWL1.restrict s))
    have hv2 : MemLp (zero (Δ v)) 2 μC := by
      have he : (fun _ : P => (0 : CovariantSobolev.JetValue 0 0)) =ᵐ[μC] zero (Δ v) := by
        filter_upwards [ae_restrict_of_ae (s := s) hHarm] with q hq
        exact (hZeroOfValue (Δ v) q hq).symm
      exact MemLp.ae_eq he MemLp.zero'
    run_tac liftM (recordBoundary "LATER_COMPACT_CORE_GIVES_V_AND_FIRST_JET_ON_THE_WHOLE_GREEN_SUPPORT")
    letI : IsFiniteMeasure (baseVol false) :=
      patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) false) (by exact_mod_cast hGeom.metric.1)
    let F : Cyl false → P := fun z => (cutCyl false z).val
    have hFM : Measurable F := (continuous_subtype_val.comp (cutCyl false).continuous).measurable
    have hHeight (z : Cyl false) (hz : F z ∈ s) : z.2.val ≤ 4 + (n : ℝ) := by
      let yz : cyl := (z.1.val,⟨z.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
      have he : (F z).val = endMap false yz := hActualCyl false z
      have hmem : (F z).val ∈ tsupport (χA n) := hz
      have hmem' : endMap false yz ∈ tsupport (χA n) := he ▸ hmem
      exact hχHeight false yz hmem'
    have hf : μ (s ∩ region false) < ⊤ :=
      finite_incoming_strip μ (region false) s hs (baseVol false) F hFM (hMapCyl false) _ hHeight
    have hfC : μC (region false) < ⊤ := by
      change μ.restrict s (region false) < ⊤
      rw [Measure.restrict_apply (hOpen false).measurableSet,Set.inter_comm]
      exact hf
    have hcr0 : MemLp (zero cR) 2 μC :=
      shorter_restricted_bound μC (region false) (hOpen false).measurableSet hfC
        (zero cR) (hZeroMeas cR hcR) 1 (fun q => (hZeroNorm cR q).trans_le (hUnit q))
        (fun q hq => hZeroOfValue cR q (hcRoff q hq))
    have hcr1 : MemLp (gradIso cR) 2 μC :=
      iso.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (hGradR.restrict s)
    have hcr2 : MemLp (zero (Δ cR)) 2 μC :=
      shorter_restricted_bound μC (region false) (hOpen false).measurableSet hfC
        (zero (Δ cR)) (hZeroMeas (Δ cR) hDeltaS) M (fun q => (hZeroNorm (Δ cR) q).trans_le (hΔB q))
        (fun q hq => hZeroOfValue (Δ cR) q (hΔoff q hq))
    have hLocal (T : Tensor) (hT : T ∈ ({v,cR} : Set Tensor)) :
        MemLp (zero T) 2 μC ∧ MemLp (gradIso T) 2 μC ∧ MemLp (zero (Δ T)) 2 μC := by
      rcases (show T = v ∨ T = cR from by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hT) with hvT|hcT
      · subst T
        exact ⟨hv0,hv1,hv2⟩
      · subst T
        exact ⟨hcr0,hcr1,hcr2⟩
    have hBnd : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ i q, |d (χ n) q (CovariantSobolev.metricFrame g q i)| ≤ B₀ :=
      ⟨D,hD.le,fun i q => hDBound n q _ (original_preferred_metric_frame_has_native_unit_length g q i)⟩
    have hDW : ∀ i, AEStronglyMeasurable (fun q : P => d (χ n) q (CovariantSobolev.metricFrame g q i)) μC :=
      fun i => (hχM i).aestronglyMeasurable
    have hGreen :=
      OriginalASDBoundedPhysicalCartanColumnHasItsActualAntisymmetricGreenFlux.the_same_bounded_physical_cartan_column_has_the_actual_signed_full_axis_green_flux
        S hTan hGeom S.reference Dref (χA n) hχA hχK (fun a => (hχLifts a).1)
        (hχ n).2.1 hDW hBnd v cR hv hvOrb hcR ⟨1,zero_le_one,fun q _ => hUnit q⟩ hHarm hLocal
    obtain ⟨hPair,hfp,hfd,he⟩ := hGreen
    have hEq : (fun q : P => (χ n q)^2 * inner ℝ (v q 0) (Δ cR q 0)) = whole :=
      funext (hPairAgree n)
    have hPairI : Integrable whole μ := by simpa only [← hEq] using hPair
    obtain ⟨hTime,hIntegral⟩ := hFlux n hfp hfd
    change (∫ q : P, (χ n q)^2 * inner ℝ (v q 0) (Δ cR q 0) ∂μ) =
      2 * ((∫ q : P, flux (χ n) cR v q ∂μ) - ∫ q : P, flux (χ n) v cR q ∂μ) at he
    rw [hEq] at he
    exact ⟨hPairI,hTime,hIntegral.symm.trans he.symm⟩
  exact ⟨(hEach 0).1,fun n => (hEach n).2⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanPairingControlsItsActualIncomingFlux
