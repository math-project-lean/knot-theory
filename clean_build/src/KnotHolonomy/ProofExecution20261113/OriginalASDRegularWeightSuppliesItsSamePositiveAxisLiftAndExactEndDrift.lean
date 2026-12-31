import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ContractRevision20261020.PositiveWeights

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1225:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem exp_directional_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : V → ℝ} {x : V} (ht : DifferentiableAt ℝ t x) (a : ℝ) (v : V) :
    fderiv ℝ (fun y => Real.exp (a * t y)) x v =
      Real.exp (a * t x) * (a * fderiv ℝ t x v) := by
  have he := (ht.hasFDerivAt.const_mul a).exp.fderiv
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using DFunLike.congr_fun he v

private theorem reciprocal_end_jets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (O : Set V) (hO : IsOpen O) (t w : V → ℝ) (a : ℝ) (ht : ContDiffOn ℝ ∞ t O)
    (hExp : Set.EqOn w (fun x => Real.exp (a * t x)) O) :
    Set.EqOn (fun x => (w x)⁻¹) (fun x => Real.exp (-a * t x)) O ∧
      ∀ x ∈ O, ∀ v : V,
        (w x)⁻¹ * fderiv ℝ w x v = a * fderiv ℝ t x v ∧
        fderiv ℝ (fun y => (w y)⁻¹) x v = (-a) * (w x)⁻¹ * fderiv ℝ t x v := by
  have hInv : Set.EqOn (fun x => (w x)⁻¹) (fun x => Real.exp (-a * t x)) O := by
    intro x hx
    have h : w x = Real.exp (a * t x) := hExp hx
    change (w x)⁻¹ = Real.exp (-a * t x)
    rw [h, ← Real.exp_neg, neg_mul]
  refine ⟨hInv,?_⟩
  intro x hx v
  have hD : DifferentiableAt ℝ t x :=
    ((ht x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hw : w x = Real.exp (a * t x) := hExp hx
  have hwInv : (w x)⁻¹ = Real.exp (-a * t x) := hInv hx
  have hF : fderiv ℝ w x v =
      fderiv ℝ (fun y => Real.exp (a * t y)) x v :=
    DFunLike.congr_fun (hExp.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq v
  have hFInv : fderiv ℝ (fun y => (w y)⁻¹) x v =
      fderiv ℝ (fun y => Real.exp (-a * t y)) x v :=
    DFunLike.congr_fun (hInv.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq v
  refine ⟨?_,?_⟩
  · rw [hw, hF, exp_directional_jet hD a v, ← mul_assoc,
      inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  · rw [hFInv, exp_directional_jet hD (-a) v, ← hwInv]
    ring

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets :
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
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    S.EndWeightConditions reducible ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight ∧
    (∀ p : P, 0 < S.weight p ∧ S.weight p ≤ 1) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let Reads := fun (w : V → ℝ) =>
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z);
      ∃ w : V → ℝ,
        ContDiffOn ℝ ∞ w U ∧ Reads w ∧
        (∀ (k : ℤ) (z : V), z ∈ U → w (ASDAdjoint.deckCoordinates ν k z) = w z) ∧
        (∀ x ∈ U, 0 < w x) ∧
        (∀ w' : V → ℝ, ContinuousOn w' U → Reads w' → Set.EqOn w' w U) ∧
        ∀ e : Bool,
          let em := ASDGeometry.openEndMap (d := disk) e;
          let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
          let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
          Set.EqOn w (fun x => Real.exp (κ * time x)) O ∧
          Set.EqOn (fun x => (w x)⁻¹) (fun x => Real.exp (-κ * time x)) O ∧
          ∀ x ∈ O, ∀ v : V,
            (w x)⁻¹ * fderiv ℝ w x v = κ * fderiv ℝ time x v ∧
            fderiv ℝ (fun y => (w y)⁻¹) x v = (-κ) * (w x)⁻¹ * fderiv ℝ time x v := by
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
  intro hS reducible hReg
  have hOrig : S.EndWeightConditions reducible :=
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original S hReg
  have hData : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible S.delta S.weight := hReg
  have hRes : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) reducible S.delta S.weight := hData.1
  refine ⟨hOrig,hRes.1,hRes.2.1,?_⟩
  run_tac liftM (recordBoundary "SAME_REGULAR_END_WEIGHT_CONDITION")
  intro s C V U F Reads
  obtain ⟨w,hw,hRead,hDeck,hPos⟩ := hData.2 s
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hDense : U ⊆ closure Ω := fun _ hx =>
    KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actual_full_source_subset_closure_off_axis
      ν C.chart hx
  have hUnique (w' : V → ℝ) (hc : ContinuousOn w' U) (hRead' : Reads w') : Set.EqOn w' w U := by
    apply Set.EqOn.of_subset_closure (s := Ω)
    · intro x hx
      let z : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨x,hx⟩
      exact (hRead' z).trans (hRead z).symm
    · exact hc
    · exact hw.continuousOn
    · exact fun _ hx => hx.1
    · exact hDense
  refine ⟨w,hw,hRead,hDeck,hPos,hUnique,?_⟩
  run_tac liftM (recordBoundary "SAME_POSITIVE_AXIS_LIFT")
  intro e em O time κ
  obtain ⟨_gc,hEnd⟩ :=
    OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection.the_same_original_outward_time_has_its_unit_parallel_full_axis_direction
      S hS s e
  have hO : IsOpen O := hEnd.2.1
  have hTime : ContDiffOn ℝ ∞ time O := hEnd.2.2.1
  have hDenseO : O ⊆ closure (Ω ∩ O) := fun _ hx => hO.closure_inter ⟨hDense hx.1,hx⟩
  have hExp : Set.EqOn w (fun x => Real.exp (κ * time x)) O := by
    apply Set.EqOn.of_subset_closure (s := Ω ∩ O)
    · intro x hx
      let z : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨x,hx.1⟩
      obtain ⟨p,hTail,hEq⟩ := hx.2.2
      have hp : em p ∉ range (Completion.surfaceMap disk) := hEq.symm ▸ z.property.2
      have hpEq : ASDGeometry.endPoint G e p hp = ASDAdjoint.coverPoint ν C.chart z :=
        Subtype.ext hEq
      have hAtTime : time x = p.2.val := by
        calc
          _ = KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight
              disk (em p) :=
            congrArg
              (KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk)
              hEq.symm
          _ = _ :=
            KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_openEnd disk e p
      have hReadx : w x = S.weight (ASDAdjoint.coverPoint ν C.chart z) := hRead z
      change w x = Real.exp (κ * time x)
      rw [hReadx, ← hpEq, hRes.2.2.2 e p hTail hp, hAtTime]
      by_cases hr : reducible e <;> simp [κ,hr]
    · exact hw.continuousOn.mono inter_subset_left
    · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hTime.continuousOn)
    · exact inter_subset_right
    · exact hDenseO
  run_tac liftM (recordBoundary "ACTUAL_EXPONENTIAL_END_GERM")
  have hJets := reciprocal_end_jets O hO time w κ hTime hExp
  exact ⟨hO,hTime,hExp,hJets.1,hJets.2⟩

run_cmd recordBoundary "SAME_POSITIVE_AXIS_WEIGHT_AND_SIGNED_END_JETS"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
