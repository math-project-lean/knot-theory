import KnotHolonomy.ProofExecution20261113.OriginalASDAllLocalWeakWordsRecoverTheSameSmoothPhysicalColor
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
import KnotHolonomy.ProofExecution20261113.OriginalASDMovingCutoffHasItsExactIncomingCartanSlope

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1391:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_344422e699f6_B1391_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ r : ℕ,
  let E := Model 4;
  let F := ASDAdjoint.AdjointModel;
  let A := EuclideanSpace ℝ (Fin r);
  let dir : Fin 4 → E := fun i => EuclideanSpace.single i (1 : ℝ);
  let d := fun (v : E → A) (i : Fin 4) (x : E) => fderiv ℝ v x (dir i);
  ∀ (R : A ≃ₗᵢ[ℝ] F) (U : Set E), IsOpen U →
    let vol := (volume : Measure E);
    let μ := vol.restrict U;
    let L := Lp A 2 μ;
    let Test := fun v : E → A => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
    ∀ (u : L),
      (∀ r : ℕ, ∃ jets : List (Fin 4) → L,
        jets [] = u ∧
        ∀ (w : List (Fin 4)) (i : Fin 4), w.length < r →
          ∀ v, Test v →
            (∫ x : E, inner ℝ (jets (i :: w) x) (v x) ∂μ) =
              -(∫ x : E, inner ℝ (jets w x) (d v i x) ∂μ)) →
      ∀ (ρ φ : E → ℝ),
        ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
        ContDiffOn ℝ ∞ φ U → (∀ x ∈ U, 0 < φ x) →
      let physical := fun x : E => ((ρ x * φ x)⁻¹) • R (u x);
      ∃ s : E → F,
        ContDiffOn ℝ ∞ s U ∧
        (fun x : E => s x) =ᵐ[μ] physical ∧
        (∀ s' : E → F, ContinuousOn s' U → (fun x : E => s' x) =ᵐ[μ] physical →
          EqOn s' s U) ∧
        ∀ (g : E ≃ₗᵢ[ℝ] E) (k : F ≃ₗᵢ[ℝ] F),
          MapsTo g U U → MeasurePreserving g μ μ →
          (∀ x ∈ U, ρ (g x) = ρ x ∧ φ (g x) = φ x) →
          (fun x : E => k (R (u (g x)))) =ᵐ[μ] (fun x => R (u x)) →
          EqOn (fun x : E => k (s (g x))) s U


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_weak_density_and_native_weight_recover_the_unique_smooth_physical_local_value : literalOriginalJudgment := by
  classical
  intro r E F A dir d R U hU vol μ L Test u hJets ρ φ hρ hρpos hφ hφpos physical
  let LF := Lp F 2 μ
  let Rmap := R.toContinuousLinearEquiv.toContinuousLinearMap
  let invMap := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hMapped (v : L) : MemLp (fun x : E => R (v x)) 2 μ :=
    Rmap.comp_memLp' (Lp.memLp v)
  let lift (v : L) : LF := (hMapped v).toLp (fun x : E => R (v x))
  have hLift (v : L) : (fun x : E => lift v x) =ᵐ[μ] fun x => R (v x) :=
    (hMapped v).coeFn_toLp
  have hInner (a : A) (b : F) : inner ℝ (R a) b = inner ℝ a (R.symm b) := by
    simpa only [R.apply_symm_apply] using R.inner_map_map a (R.symm b)
  let TestF (v : E → F) : Prop := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U
  have hJetsF : ∀ n : ℕ, ∃ jets : List (Fin 4) → LF,
      jets [] = lift u ∧
      ∀ (w : List (Fin 4)) (i : Fin 4), w.length < n →
        ∀ v, TestF v →
          (∫ x : E, inner ℝ (jets (i :: w) x) (v x) ∂μ) =
            -(∫ x : E, inner ℝ (jets w x) (fderiv ℝ v x (dir i)) ∂μ) := by
    intro n
    obtain ⟨jets,hnil,hj⟩ := hJets n
    refine ⟨fun w => lift (jets w),congrArg lift hnil,?_⟩
    intro w i hw v hv
    let test : E → A := R.symm ∘ v
    have hTest : Test test := by
      refine ⟨invMap.contDiff.comp hv.1,?_,?_⟩
      · exact hv.2.1.comp_left R.symm.map_zero
      · exact (tsupport_comp_subset R.symm.map_zero v).trans hv.2.2
    have hDeriv (x : E) : d test i x = R.symm (fderiv ℝ v x (dir i)) := by
      have hvd := (hv.1.differentiable (by simp) x).hasFDerivAt
      have h := (invMap.hasFDerivAt (x := v x)).comp x hvd
      exact congrArg (fun D : E →L[ℝ] A => D (dir i)) h.fderiv
    have hLeft : (∫ x : E, inner ℝ (lift (jets (i :: w)) x) (v x) ∂μ) =
        ∫ x : E, inner ℝ (jets (i :: w) x) (test x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hLift (jets (i :: w))] with x hx
      exact (congrArg (fun z => inner ℝ z (v x)) hx).trans (hInner _ _)
    have hRight : (∫ x : E, inner ℝ (lift (jets w) x) (fderiv ℝ v x (dir i)) ∂μ) =
        ∫ x : E, inner ℝ (jets w x) (d test i x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hLift (jets w)] with x hx
      change inner ℝ (lift (jets w) x) (fderiv ℝ v x (dir i)) =
        inner ℝ (jets w x) (d test i x)
      rw [hx,hInner,hDeriv x]
    change (∫ x : E, inner ℝ (lift (jets (i :: w)) x) (v x) ∂μ) =
      -(∫ x : E, inner ℝ (lift (jets w) x) (fderiv ℝ v x (dir i)) ∂μ)
    rw [hLeft,hRight]
    exact hj w i hw test hTest
  run_tac liftM (recordBoundary "SAME_ORDERED_WEAK_JETS_TRANSPORTED_BY_ACTUAL_REAL_ISOMETRY")

  let weight (x : E) : ℝ := (ρ x * φ x)⁻¹
  have hWeight : ContDiffOn ℝ ∞ weight U :=
    (hρ.mul hφ).inv (fun x hx => (mul_pos (hρpos x hx) (hφpos x hx)).ne')
  have hLocal (a : U) : ∃ (V : Set E) (f : E → F),
      IsOpen V ∧ a.val ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧ f =ᵐ[vol.restrict V] physical := by
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds a.property)
    let χ : ContDiffBump a.val := ⟨δ/4,δ/2,by positivity,by linarith⟩
    let V := Metric.ball a.val (δ/4)
    have hOuter : Metric.closedBall a.val (δ/2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith : δ/2 < δ)).trans hball
    have hV : V ⊆ U :=
      (Metric.ball_subset_ball (by linarith : δ/4 ≤ δ)).trans hball
    have hSupport : tsupport (χ : E → ℝ) ⊆ U := by
      rw [χ.tsupport_eq]
      exact hOuter
    have hPlateau (x : E) (hx : x ∈ V) : χ x = 1 :=
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    obtain ⟨f,hf,_,_,hPlateauRead⟩ :=
      OriginalASDAllLocalWeakWordsRecoverTheSameSmoothPhysicalColor.the_same_actual_local_measured_word_jets_supply_a_smooth_physical_representative
        U hU (lift u) hJetsF χ χ.contDiff χ.hasCompactSupport hSupport
    let s := fun x => weight x • f x
    refine ⟨V,s,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),hV,
      (hWeight.mono hV).smul hf.contDiffOn,?_⟩
    have hOn : f =ᵐ[vol.restrict V] fun x => lift u x := hPlateauRead V hPlateau
    have hValue : (fun x => lift u x) =ᵐ[vol.restrict V] fun x => R (u x) :=
      ae_restrict_of_ae_restrict_of_subset hV (hLift u)
    filter_upwards [hOn,hValue] with x hx hx'
    exact congrArg (weight x • ·) (hx.trans hx')
  choose V f hVo hVa hVU hFc hFp using hLocal
  let s (x : E) : F := if hx : x ∈ U then f ⟨x,hx⟩ x else 0
  have hAgree (a : U) : EqOn s (f a) (V a) := by
    intro x hx
    have hxU : x ∈ U := hVU a hx
    let b : U := ⟨x,hxU⟩
    have hb : x ∈ V b := hVa b
    have hLeft : f b =ᵐ[vol.restrict (V b ∩ V a)] physical :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hFp b)
    have hRight : f a =ᵐ[vol.restrict (V b ∩ V a)] physical :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hFp a)
    have he := Measure.eqOn_open_of_ae_eq (hLeft.trans hRight.symm) ((hVo b).inter (hVo a))
      ((hFc b).continuousOn.mono inter_subset_left) ((hFc a).continuousOn.mono inter_subset_right)
    exact (show s x = f b x from dite_eq_left hxU).trans (he ⟨hb,hx⟩)
  have hs : ContDiffOn ℝ ∞ s U := by
    intro x hx
    let a : U := ⟨x,hx⟩
    have hxV : x ∈ V a := hVa a
    have hN := (hVo a).mem_nhds hxV
    have hEq : s =ᶠ[𝓝 x] f a :=
      (show ∀ᶠ z in 𝓝 x, z ∈ V a from hN).mono (fun _ hz => hAgree a hz)
    exact (((hFc a x hxV).contDiffAt hN).congr_of_eventuallyEq hEq).contDiffWithinAt
  have hCover : U ⊆ ⋃ a : U, V a :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hVa ⟨x,hx⟩⟩
  obtain ⟨t,ht,hCountableUnion⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hAll : U = ⋃ a : U, V a := le_antisymm hCover (iUnion_subset hVU)
  have hUnion : U = ⋃ a ∈ t, V a := hAll.trans hCountableUnion.symm
  have hsAE : s =ᵐ[μ] physical := by
    change s =ᵐ[vol.restrict U] physical
    rw [hUnion,ae_eq_restrict_biUnion_iff V ht s physical]
    intro a ha
    filter_upwards [hFp a, ae_restrict_mem (μ := vol) (hVo a).measurableSet] with x hx hxV
    exact (hAgree a hxV).trans hx
  run_tac liftM (recordBoundary "SMOOTH_PHYSICAL_VALUE_PATCHED_ON_COUNTABLY_MANY_OPEN_PLATEAUS")
  have hUnique (s' : E → F) (hCont : ContinuousOn s' U) (hRead : s' =ᵐ[μ] physical) :
      EqOn s' s U :=
    Measure.eqOn_open_of_ae_eq (hRead.trans hsAE.symm) hU hCont hs.continuousOn
  refine ⟨s,hs,hsAE,hUnique,?_⟩
  intro g k hMaps hMP hInvariant hDeck
  apply hUnique
  · exact k.continuous.comp_continuousOn (hs.continuousOn.comp g.continuous.continuousOn hMaps)
  · have hComp := hMP.quasiMeasurePreserving.ae_eq_comp hsAE
    filter_upwards [hComp,hDeck,ae_restrict_mem (μ := vol) hU.measurableSet] with x hx hd hxU
    have hw : weight (g x) = weight x := by
      obtain ⟨hρ',hφ'⟩ := hInvariant x hxU
      change (ρ (g x) * φ (g x))⁻¹ = (ρ x * φ x)⁻¹
      rw [hρ',hφ']
    change s (g x) = weight (g x) • R (u (g x)) at hx
    change k (s (g x)) = weight x • R (u x)
    rw [hx,map_smul,hw,hd]


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_weak_density_and_native_weight_recover_the_unique_smooth_physical_local_value

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative
