import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4OriginalRotationPreservesRoundMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic


noncomputable section

set_option linter.style.haveILetI false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4OriginalRotationRoundL2Isometry

universe u

open Set Filter MeasureTheory Bundle KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology InnerProductSpace Bundle

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B565:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8baf5aaf31a6_B565_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B565" then
    IO.FS.withFile "B565_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem totalMkTransport (F : Type) {X : Type} {V : X → Type u}
    {p q : X} (h : p = q) (z : V p) :
    Bundle.TotalSpace.mk' F p z = Bundle.TotalSpace.mk' F q (h ▸ z) := by
  cases h
  rfl

private def fiberTransport {X : Type} {V : X → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    {p q : X} (h : p = q) : V p ≃ₗᵢ[ℂ] V q := by
  cases h
  exact LinearIsometryEquiv.refl ℂ (V p)

private theorem fiberTransport_apply {X : Type} {V : X → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    {p q : X} (h : p = q) (z : V p) :
    fiberTransport (V := V) h z = h ▸ z := by
  cases h
  rfl

private def bundleIsometry {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (forward backward : H → H)
    (hLeft : Function.LeftInverse backward forward)
    (hRight : Function.RightInverse backward forward)
    (hAdd : ∀ x y, forward (x + y) = forward x + forward y)
    (hSmul : ∀ (a : ℂ) x, forward (a • x) = a • forward x)
    (hNorm : ∀ x, ‖forward x‖ = ‖x‖) : H ≃ₗᵢ[ℂ] H :=
  { toLinearEquiv :=
      { toFun := forward
        invFun := backward
        left_inv := hLeft
        right_inv := hRight
        map_add' := hAdd
        map_smul' := hSmul }
    norm_map' := hNorm }

private abbrev Sphere := S4StereographicMetric.S4
private abbrev FiberModel := S4LocalTwistedCharts.TensorModel

private theorem pullbackRawByIsometry (V : Sphere → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace FiberModel V)] :
    letI : MeasurableSpace Sphere := S4RoundVolume.borelMeasurableSpace;
    let μ := S4RoundVolume.roundVolume;
    let T := Bundle.TotalSpace FiberModel V;
    let Raw := S4NativeRoundL2Quotient.RoundL2Raw V;
    ∀ (φ : Sphere → Sphere), MeasurePreserving φ μ μ → MeasurableEmbedding φ →
      ∀ (liftTotal : T → T), Continuous liftTotal →
        ∀ (e : ∀ p : Sphere, V (φ p) ≃ₗᵢ[ℂ] V p),
          (∀ (p : Sphere) (z : V (φ p)),
            liftTotal (Bundle.TotalSpace.mk' FiberModel (φ p) z) =
              Bundle.TotalSpace.mk' FiberModel p (e p z)) →
          ∃ pack : Raw → Raw,
            ∀ (s : Raw) (p : Sphere), (pack s).1 p = e p (s.1 (φ p)) := by
  intro μ T Raw φ hMeasure hEmbedding liftTotal hContinuous e hValue
  letI : MeasurableSpace Sphere := S4RoundVolume.borelMeasurableSpace
  letI : MeasurableSpace T := borel T
  letI : BorelSpace T := ⟨rfl⟩
  let pack (s : Raw) : Raw := by
    refine ⟨fun p => e p (s.1 (φ p)), ?_, ?_⟩
    · have hMeas : AEMeasurable
          (fun p : Sphere => Bundle.TotalSpace.mk' FiberModel p (s.1 p)) μ := s.2.1
      have hPull : AEMeasurable
          ((fun p : Sphere => Bundle.TotalSpace.mk' FiberModel p (s.1 p)) ∘ φ) μ :=
        (hMeasure.aemeasurable_comp_iff hEmbedding).2 hMeas
      exact (hContinuous.measurable.comp_aemeasurable' hPull).congr
        (Filter.Eventually.of_forall fun p => hValue p (s.1 (φ p)))
    · have hEnergy : Integrable (fun p : Sphere => ‖s.1 p‖ ^ 2) μ := s.2.2
      exact (hMeasure.integrable_comp_of_integrable hEnergy).congr
        (Filter.Eventually.of_forall fun p =>
          congrArg (fun r : ℝ => r ^ 2) ((e p).norm_map (s.1 (φ p))).symm)
  exact ⟨pack, fun _ _ => rfl⟩

run_cmd recordBoundary "GENERIC_MEASURE_PRESERVING_RAW_PACK_END"

private theorem dependentEqualityAt {X : Type} {V : X → Type u}
    (f g : (p : X) → V p) {p q : X} (hpq : p = q)
    (hp : f p = g p) : f q = g q := by
  cases hpq
  exact hp

private theorem forwardFiberAtRotation {X : Type} (F : Type) {V : X → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    (R L : X → X) (hR : ∀ p, R (L p) = p) (hL : ∀ p, L (R p) = p)
    (d : ∀ p, V p ≃ₗᵢ[ℂ] V (R p)) (s : (p : X) → V p) (p : X) :
    fiberTransport (V := V) (hR (R p)) (d (L (R p)) (s (L (R p)))) = d p (s p) := by
  apply Bundle.TotalSpace.mk_injective (F := F) (R p)
  rw [fiberTransport_apply]
  exact (totalMkTransport F (hR (R p)) (d (L (R p)) (s (L (R p))))).symm.trans
    (congrArg (fun q => Bundle.TotalSpace.mk' F (R q) (d q (s q))) (hL p))

run_cmd recordBoundary "FORWARD_FIBER_VALUE_END"

private theorem backwardTotalAtRotation {X : Type} (F : Type) {V : X → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    (R L : X → X) (hR : ∀ p, R (L p) = p) (hL : ∀ p, L (R p) = p)
    (d : ∀ p, V p ≃ₗᵢ[ℂ] V (R p)) (p : X) (z : V (R p)) :
    Bundle.TotalSpace.mk' F (L (R p)) ((d (L (R p))).symm ((hR (R p)).symm ▸ z)) =
      Bundle.TotalSpace.mk' F p ((d p).symm z) := by
  let act (q : Bundle.TotalSpace F V) : Bundle.TotalSpace F V :=
    Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)
  have hInjective : Function.Injective act := by
    have hRInjective : Function.Injective R := Function.LeftInverse.injective hL
    rintro ⟨p',z'⟩ ⟨q,w⟩ hEq
    have hpq : p' = q := hRInjective (congrArg (fun q' : Bundle.TotalSpace F V => q'.proj) hEq)
    subst q
    have hz : d p' z' = d p' w := Bundle.TotalSpace.mk_injective (F := F) (R p') hEq
    exact congrArg (Bundle.TotalSpace.mk' F p') ((d p').injective hz)
  apply hInjective
  change Bundle.TotalSpace.mk' F (R (L (R p)))
      (d (L (R p)) ((d (L (R p))).symm ((hR (R p)).symm ▸ z))) =
    Bundle.TotalSpace.mk' F (R p) (d p ((d p).symm z))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (totalMkTransport F (hR (R p)).symm z).symm

run_cmd recordBoundary "BACKWARD_FIBER_VALUE_END"

private theorem leftInverseFiber {X : Type} {V : X → Type u} {Q : Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    (R : X → X) (d : ∀ p, V p ≃ₗᵢ[ℂ] V (R p))
    (read : Q → (p : X) → V p) (forward backward : Q → Q)
    (hF : ∀ s p, read (forward s) (R p) = d p (read s p))
    (hB : ∀ s p, read (backward s) p = (d p).symm (read s (R p)))
    (s : Q) (p : X) : read (backward (forward s)) p = read s p := by
  rw [hB, hF, LinearIsometryEquiv.symm_apply_apply]

private theorem rightInverseFiber {X : Type} {V : X → Type u} {Q : Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    (R L : X → X) (hR : ∀ p, R (L p) = p)
    (d : ∀ p, V p ≃ₗᵢ[ℂ] V (R p))
    (read : Q → (p : X) → V p) (forward backward : Q → Q)
    (hF : ∀ s p, read (forward s) (R p) = d p (read s p))
    (hB : ∀ s p, read (backward s) p = (d p).symm (read s (R p)))
    (s : Q) (p : X) : read (forward (backward s)) p = read s p := by
  apply dependentEqualityAt (read (forward (backward s))) (read s) (hR p)
  rw [hF, hB, LinearIsometryEquiv.apply_symm_apply]

private theorem normOfFiberValue {X : Type} {V : X → Type u} {Q : Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    (L : X → X) (d : ∀ p, V (L p) ≃ₗᵢ[ℂ] V p)
    (read : Q → (p : X) → V p) (forward : Q → Q)
    (hF : ∀ s p, read (forward s) p = d p (read s (L p)))
    (s : Q) (p : X) : ‖read (forward s) p‖ = ‖read s (L p)‖ := by
  rw [hF]
  exact (d p).norm_map _

run_cmd recordBoundary "OPAQUE_POINTWISE_INVERSE_AND_NORM_END"

set_option linter.unusedTactic false in
private theorem rawActionsOfInverseBaseMaps :
  let S4 := S4StereographicMetric.S4;
  let TM := S4LocalTwistedCharts.TensorModel;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  let μ := S4RoundVolume.roundVolume;
  ∀ (V : S4 → Type u) [_f : ∀ p, NormedAddCommGroup (V p)]
    [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TM V)]
    (R Rinv : S4 → S4) (d : ∀ p : S4, V p ≃ₗᵢ[ℂ] V (R p))
    (hR : ∀ p : S4, R (Rinv p) = p) (_hL : ∀ p : S4, Rinv (R p) = p)
    (_hForwardMeasure : MeasurePreserving R μ μ)
    (_hInverseMeasure : MeasurePreserving Rinv μ μ),
    let T := Bundle.TotalSpace TM V;
    let dTotal := fun q : T => Bundle.TotalSpace.mk' TM (R q.proj) (d q.proj q.snd);
    let dInvTotal := fun q : T =>
      Bundle.TotalSpace.mk' TM (Rinv q.proj) ((d (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
    let Raw := S4NativeRoundL2Quotient.RoundL2Raw V;
    let fwPoint := fun (p : S4) => (d (Rinv p)).trans (fiberTransport (V := V) (hR p));
    Continuous dTotal →
    Continuous dInvTotal →
    ∃ forwardRaw backwardRaw : Raw → Raw,
      (∀ (s : Raw) (p : S4), (forwardRaw s).1 (R p) = d p (s.1 p)) ∧
      (∀ (s : Raw) (p : S4), (backwardRaw s).1 p = (d p).symm (s.1 (R p))) ∧
      (∀ (s : Raw) (p : S4), (forwardRaw s).1 p = fwPoint p (s.1 (Rinv p))) ∧
      (∀ (s : Raw) (p : S4), ‖(forwardRaw s).1 p‖ = ‖s.1 (Rinv p)‖) ∧
      (∀ (s : Raw) (p : S4), (backwardRaw (forwardRaw s)).1 p = s.1 p) ∧
      (∀ (s : Raw) (p : S4), (forwardRaw (backwardRaw s)).1 p = s.1 p) := by
  intro S4 TM μ V f iV topV R Rinv d hR hL hForwardMeasure hInverseMeasure T dTotal dInvTotal Raw fwPoint hdTotal hdInvTotal
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let rot : S4 ≃ᵐ S4 :=
    { toFun := R
      invFun := Rinv
      left_inv := hL
      right_inv := hR
      measurable_toFun := hForwardMeasure.measurable
      measurable_invFun := hInverseMeasure.measurable }
  obtain ⟨forwardRaw, hForwardRaw⟩ :=
    pullbackRawByIsometry V Rinv hInverseMeasure rot.symm.measurableEmbedding
      dTotal hdTotal fwPoint (by
        intro p z
        change Bundle.TotalSpace.mk' TM (R (Rinv p)) (d (Rinv p) z) =
          Bundle.TotalSpace.mk' TM p (fiberTransport (V := V) (hR p) (d (Rinv p) z))
        rw [fiberTransport_apply]
        exact totalMkTransport TM (hR p) (d (Rinv p) z))
  obtain ⟨backwardRaw, hBackwardRaw⟩ :=
    pullbackRawByIsometry V R hForwardMeasure rot.measurableEmbedding dInvTotal hdInvTotal
      (fun p => (d p).symm) (backwardTotalAtRotation TM R Rinv hR hL d)
  run_tac do
    liftM (recordBoundary "SAME_RAW_PULLBACKS_IN_BOTH_DIRECTIONS")
  have hForwardAtR (s : Raw) (p : S4) : (forwardRaw s).1 (R p) = d p (s.1 p) := by
    run_tac do
      liftM (recordBoundary "ENTER_LITERAL_RAW_FORWARD_VALUE")
    have hEval : (forwardRaw s).1 (R p) = fwPoint (R p) (s.1 (Rinv (R p))) :=
      hForwardRaw s (R p)
    run_tac do
      liftM (recordBoundary "MEASURED_RAW_EVAL_AT_ROTATED_POINT")
    have hFiber : fwPoint (R p) (s.1 (Rinv (R p))) = d p (s.1 p) :=
      @forwardFiberAtRotation S4 TM V f iV R Rinv hR hL d s.1 p
    exact hEval.trans hFiber
  run_tac do
    liftM (recordBoundary "LITERAL_RAW_VALUES_READY")
  let read (s : Raw) : (p : S4) → V p := s.1
  have hNorm (s : Raw) (p : S4) : ‖(forwardRaw s).1 p‖ = ‖s.1 (Rinv p)‖ :=
    @normOfFiberValue S4 V Raw f iV Rinv fwPoint read forwardRaw hForwardRaw s p
  have hLeft (s : Raw) (p : S4) : (backwardRaw (forwardRaw s)).1 p = s.1 p :=
    @leftInverseFiber S4 V Raw f iV R d read forwardRaw backwardRaw hForwardAtR hBackwardRaw s p
  have hRight (s : Raw) (p : S4) : (forwardRaw (backwardRaw s)).1 p = s.1 p :=
    @rightInverseFiber S4 V Raw f iV R Rinv hR d read forwardRaw backwardRaw hForwardAtR hBackwardRaw s p
  run_tac do
    liftM (recordBoundary "OPAQUE_INVERSE_AND_NORM_APPLIED")
  exact ⟨forwardRaw, backwardRaw, hForwardAtR, hBackwardRaw, hForwardRaw, hNorm, hLeft, hRight⟩

run_cmd recordBoundary "RAW_ACTIONS_AT_OPAQUE_BASE_MAPS_END"

private theorem quotientIsometryOfRawActions {Raw : Type u} (se : Setoid Raw)
    [NormedAddCommGroup (Quotient se)] [NormedSpace ℂ (Quotient se)]
    (forward backward : Raw → Raw)
    (hForward : ∀ s t, se.r s t → se.r (forward s) (forward t))
    (hBackward : ∀ s t, se.r s t → se.r (backward s) (backward t))
    (hLeft : ∀ s, se.r (backward (forward s)) s)
    (hRight : ∀ s, se.r (forward (backward s)) s)
    (hAdd : ∀ s t, ∃ r, Quotient.mk se r = Quotient.mk se s + Quotient.mk se t ∧
      Quotient.mk se (forward r) = Quotient.mk se (forward s) + Quotient.mk se (forward t))
    (hSmul : ∀ (a : ℂ) s, ∃ r, Quotient.mk se r = a • Quotient.mk se s ∧
      Quotient.mk se (forward r) = a • Quotient.mk se (forward s))
    (hNorm : ∀ s, ‖Quotient.mk se (forward s)‖ = ‖Quotient.mk se s‖) :
    ∃ U : Quotient se ≃ₗᵢ[ℂ] Quotient se,
      (∀ s, U (Quotient.mk se s) = Quotient.mk se (forward s)) ∧
      (∀ s, U.symm (Quotient.mk se s) = Quotient.mk se (backward s)) := by
  let forwardQ : Quotient se → Quotient se := Quotient.lift (fun s => Quotient.mk se (forward s))
    (fun s t h => Quotient.sound (hForward s t h))
  let backwardQ : Quotient se → Quotient se := Quotient.lift (fun s => Quotient.mk se (backward s))
    (fun s t h => Quotient.sound (hBackward s t h))
  have hLeftQ : Function.LeftInverse backwardQ forwardQ := by
    intro x
    refine Quotient.inductionOn x ?_
    intro s
    exact Quotient.sound (hLeft s)
  have hRightQ : Function.RightInverse backwardQ forwardQ := by
    intro x
    refine Quotient.inductionOn x ?_
    intro s
    exact Quotient.sound (hRight s)
  have hAddQ (x y : Quotient se) : forwardQ (x + y) = forwardQ x + forwardQ y := by
    refine Quotient.inductionOn₂ x y ?_
    intro s t
    obtain ⟨r, hr, hfr⟩ := hAdd s t
    change forwardQ (Quotient.mk se s + Quotient.mk se t) =
      Quotient.mk se (forward s) + Quotient.mk se (forward t)
    rw [← hr]
    exact hfr
  have hSmulQ (a : ℂ) (x : Quotient se) : forwardQ (a • x) = a • forwardQ x := by
    refine Quotient.inductionOn x ?_
    intro s
    obtain ⟨r, hr, hfr⟩ := hSmul a s
    change forwardQ (a • Quotient.mk se s) = a • Quotient.mk se (forward s)
    rw [← hr]
    exact hfr
  have hNormQ (x : Quotient se) : ‖forwardQ x‖ = ‖x‖ := by
    refine Quotient.inductionOn x ?_
    exact hNorm
  let U := bundleIsometry forwardQ backwardQ hLeftQ hRightQ hAddQ hSmulQ hNormQ
  exact ⟨U, fun _ => rfl, fun _ => rfl⟩

run_cmd recordBoundary "QUOTIENT_CONSTRUCTOR_DECLARATION_END"

set_option linter.unusedTactic false in
private theorem actionOfInverseBaseMaps :
  let S4 := S4StereographicMetric.S4;
  let TM := S4LocalTwistedCharts.TensorModel;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  let μ := S4RoundVolume.roundVolume;
  ∀ (V : S4 → Type u) [_f : ∀ p, NormedAddCommGroup (V p)]
    [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TM V)]
    (R Rinv : RoundS4CyclicGeometry.S4 → RoundS4CyclicGeometry.S4)
    (d : ∀ p : S4, V p ≃ₗᵢ[ℂ] V (R p))
    (hR : ∀ p : S4, R (Rinv p) = p) (_hL : ∀ p : S4, Rinv (R p) = p)
    (_hForwardMeasure : MeasurePreserving R μ μ)
    (_hInverseMeasure : MeasurePreserving Rinv μ μ),
    let T := Bundle.TotalSpace TM V;
    let dTotal := fun q : T => Bundle.TotalSpace.mk' TM (R q.proj) (d q.proj q.snd);
    let dInvTotal := fun q : T =>
      Bundle.TotalSpace.mk' TM (Rinv q.proj) ((d (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
    let Raw := S4NativeRoundL2Quotient.RoundL2Raw V;
    let se := S4NativeRoundL2Quotient.roundL2SectionSetoid V;
    let H := Quotient se;
    let mk := Quotient.mk se;
    ∀ (g : NormedAddCommGroup H),
    letI : NormedAddCommGroup H := g;
    ∀ (i : InnerProductSpace ℂ H),
    letI : InnerProductSpace ℂ H := i;
    Continuous dTotal →
    Continuous dInvTotal →
    (∀ s t : Raw, ∃ r : Raw, mk r = mk s + mk t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
    (∀ (a : ℂ) (s : Raw), ∃ r : Raw, mk r = a • mk s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
    (∀ s : Raw, ‖mk s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ s : Raw, ∃ t : Raw, U (mk s) = mk t ∧ ∀ p : S4, t.1 (R p) = d p (s.1 p)) ∧
      (∀ s : Raw, ∃ t : Raw, U.symm (mk s) = mk t ∧
        ∀ p : S4, t.1 p = (d p).symm (s.1 (R p))) := by
  intro S4 TM μ V f iV topV R Rinv d hR hL hForwardMeasure hInverseMeasure T dTotal dInvTotal Raw se H mk g
  letI : NormedAddCommGroup H := g
  intro i
  letI : InnerProductSpace ℂ H := i
  intro hdTotal hdInvTotal hAdd hSmul hNorm
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let rot : S4 ≃ᵐ S4 :=
    { toFun := R
      invFun := Rinv
      left_inv := hL
      right_inv := hR
      measurable_toFun := hForwardMeasure.measurable
      measurable_invFun := hInverseMeasure.measurable }
  let fwPoint (p : S4) : V (Rinv p) ≃ₗᵢ[ℂ] V p :=
    (d (Rinv p)).trans (fiberTransport (V := V) (hR p))
  obtain ⟨forwardRaw, backwardRaw, hFwAtR, hBwPoint, hFwPoint, hFwNorm, hBwFw, hFwBw⟩ :=
    @rawActionsOfInverseBaseMaps V f iV topV R Rinv d hR hL
      hForwardMeasure hInverseMeasure hdTotal hdInvTotal
  run_tac do
    liftM (recordBoundary "SAME_RAW_ACTION_BEFORE_QUOTIENT")
  have hSetoid (s t : Raw) : se.r s t ↔ ∀ᵐ p ∂μ, s.1 p = t.1 p :=
    S4NativeRoundL2Quotient.roundL2SectionSetoid_value V s t
  run_tac do
    liftM (recordBoundary "SAME_ORIGINAL_SETOID_AT_OPAQUE_MAPS")
  have hForwardRespect (s t : Raw) (h : se.r s t) : se.r (forwardRaw s) (forwardRaw t) := by
    apply (hSetoid _ _).2
    filter_upwards [hInverseMeasure.quasiMeasurePreserving.ae ((hSetoid s t).1 h)] with p hp
    rw [hFwPoint s p, hFwPoint t p, hp]
  have hBackwardRespect (s t : Raw) (h : se.r s t) : se.r (backwardRaw s) (backwardRaw t) := by
    apply (hSetoid _ _).2
    filter_upwards [hForwardMeasure.quasiMeasurePreserving.ae ((hSetoid s t).1 h)] with p hp
    rw [hBwPoint s p, hBwPoint t p, hp]
  have hLeftRaw (s : Raw) : se.r (backwardRaw (forwardRaw s)) s :=
    (hSetoid _ _).2 (Filter.Eventually.of_forall (hBwFw s))
  have hRightRaw (s : Raw) : se.r (forwardRaw (backwardRaw s)) s :=
    (hSetoid _ _).2 (Filter.Eventually.of_forall (hFwBw s))
  run_tac do
    liftM (recordBoundary "SAME_POINTWISE_RAW_INVERSES_AT_OPAQUE_MAPS")
  have hRawAdd (s t : Raw) : ∃ r : Raw, mk r = mk s + mk t ∧
      mk (forwardRaw r) = mk (forwardRaw s) + mk (forwardRaw t) := by
    obtain ⟨r, hr, hRaw⟩ := hAdd s t
    obtain ⟨q, hq, hImage⟩ := hAdd (forwardRaw s) (forwardRaw t)
    refine ⟨r, hr, ?_⟩
    rw [← hq]
    apply Quotient.sound
    apply (hSetoid _ _).2
    filter_upwards [hInverseMeasure.quasiMeasurePreserving.ae hRaw, hImage] with p hp hq'
    calc
      _ = fwPoint p (s.1 (Rinv p) + t.1 (Rinv p)) := (hFwPoint r p).trans (congrArg (fwPoint p) hp)
      _ = (forwardRaw s).1 p + (forwardRaw t).1 p := by
        rw [map_add, hFwPoint s p, hFwPoint t p]
      _ = _ := hq'.symm
  have hRawSmul (a : ℂ) (s : Raw) : ∃ r : Raw, mk r = a • mk s ∧
      mk (forwardRaw r) = a • mk (forwardRaw s) := by
    obtain ⟨r, hr, hRaw⟩ := hSmul a s
    obtain ⟨q, hq, hImage⟩ := hSmul a (forwardRaw s)
    refine ⟨r, hr, ?_⟩
    rw [← hq]
    apply Quotient.sound
    apply (hSetoid _ _).2
    filter_upwards [hInverseMeasure.quasiMeasurePreserving.ae hRaw, hImage] with p hp hq'
    calc
      _ = fwPoint p (a • s.1 (Rinv p)) := (hFwPoint r p).trans (congrArg (fwPoint p) hp)
      _ = a • (forwardRaw s).1 p := by rw [map_smul, hFwPoint s p]
      _ = _ := hq'.symm
  have hRawNorm (s : Raw) : ‖mk (forwardRaw s)‖ = ‖mk s‖ := by
    have hSq : ‖mk (forwardRaw s)‖ ^ 2 = ‖mk s‖ ^ 2 := by
      rw [hNorm (forwardRaw s), hNorm s]
      calc
        _ = ∫ p : S4, ‖s.1 (Rinv p)‖ ^ 2 ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun p =>
            congrArg (fun r : ℝ => r ^ 2) (hFwNorm s p))
        _ = _ := hInverseMeasure.integral_comp rot.symm.measurableEmbedding
          (fun p : S4 => ‖s.1 p‖ ^ 2)
    exact le_antisymm (le_of_sq_le_sq hSq.le (norm_nonneg _))
      (le_of_sq_le_sq hSq.ge (norm_nonneg _))
  run_tac do
    liftM (recordBoundary "SAME_RAW_ARITHMETIC_AND_ROUND_NORM")
  obtain ⟨U, hFwQ, hBwQ⟩ := quotientIsometryOfRawActions se forwardRaw backwardRaw
    hForwardRespect hBackwardRespect hLeftRaw hRightRaw hRawAdd hRawSmul hRawNorm
  run_tac do
    liftM (recordBoundary "SAME_ABSTRACT_QUOTIENT_ISOMETRY")
  have hForwardValue : ∀ s : Raw, ∃ t : Raw, U (mk s) = mk t ∧
      ∀ p : S4, t.1 (R p) = d p (s.1 p) :=
    fun s => ⟨forwardRaw s, hFwQ s, hFwAtR s⟩
  run_tac do
    liftM (recordBoundary "SAME_LITERAL_QUOTIENT_FORWARD_VALUE")
  have hBackwardValue : ∀ s : Raw, ∃ t : Raw, U.symm (mk s) = mk t ∧
      ∀ p : S4, t.1 p = (d p).symm (s.1 (R p)) :=
    fun s => ⟨backwardRaw s, hBwQ s, hBwPoint s⟩
  run_tac do
    liftM (recordBoundary "SAME_LITERAL_QUOTIENT_INVERSE_VALUE")
  exact ⟨U, hForwardValue, hBackwardValue⟩

run_cmd recordBoundary "OPAQUE_BASE_QUOTIENT_ISOMETRY_END"

private def exprHeadDescription (expr : Lean.Expr) : Lean.MetaM String := do
  let expr := expr.consumeMData
  let head := expr.getAppFn'
  let suffix := if expr.isApp then s!"/{expr.getAppNumArgs}" else ""
  let label ← match head.consumeMData with
    | .bvar index => pure s!"bvar[{index}]"
    | .fvar id => do
        let decl ← id.getDecl
        pure s!"fvar({decl.userName}, let={decl.isLet}, binder={reprStr decl.binderInfo})"
    | .mvar _ => pure "mvar"
    | .sort level => pure s!"sort({reprStr level})"
    | .const name levels => pure s!"const({name}, levels={reprStr levels})"
    | .app .. => pure "app"
    | .lam name _ _ info => pure s!"lambda({name}, {reprStr info})"
    | .forallE name _ _ info => pure s!"forall({name}, {reprStr info})"
    | .letE name _ _ _ nondep => pure s!"let({name}, nondep={nondep})"
    | .lit _ => pure "literal"
    | .mdata _ _ => pure "metadata"
    | .proj name index _ => pure s!"projection({name}, {index})"
  return label ++ suffix

private def preferFirstShapeDifference (a b : Lean.MetaM (Option String)) :
    Lean.MetaM (Option String) := do
  if let some message ← a then
    return some message
  b

private partial def firstShapeDifference
    (expected inferred : Lean.Expr) (path : String) (fuel : Nat) :
    Lean.MetaM (Option String) := do
  let expected := expected.consumeMData
  let inferred := inferred.consumeMData
  if expected.equal inferred then
    return none
  if fuel == 0 then
    return some s!"{path}: depth limit"
  let next part a b := firstShapeDifference a b (path ++ "/" ++ part) (fuel - 1)
  let describe : Lean.MetaM (Option String) := do
    let e ← exprHeadDescription expected
    let i ← exprHeadDescription inferred
    return some s!"{path}: expected={e}; inferred={i}"
  match expected, inferred with
  | .app f a, .app g b =>
      preferFirstShapeDifference (next "fn" f g) (next "arg" a b)
  | .lam _ a b i, .lam _ c d j
  | .forallE _ a b i, .forallE _ c d j =>
      if i != j then describe
      else preferFirstShapeDifference (next "domain" a c) (next "body" b d)
  | .letE _ a v b i, .letE _ c w d j =>
      if i != j then describe
      else
        let valuesAndBodies := preferFirstShapeDifference (next "letValue" v w) (next "letBody" b d)
        preferFirstShapeDifference (next "letType" a c) valuesAndBodies
  | .proj s i a, .proj t j b =>
      if s == t && i == j then next "projection" a b else describe
  | _, _ => describe

set_option linter.unusedTactic false in
theorem original_native_action_isometric_on_the_same_round_l2_quotient :
  let S4 := S4StereographicMetric.S4;
  let TM := S4LocalTwistedCharts.TensorModel;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  let μ := S4RoundVolume.roundVolume;
  ∀ (V : S4 → Type u) [f : ∀ p, NormedAddCommGroup (V p)]
    [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TM V)]
    (θ : ℝ),
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
    ∀ (d : ∀ p : S4, V p ≃ₗᵢ[ℂ] V (R p)),
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
    let T := Bundle.TotalSpace TM V;
    let dTotal := fun q : T => Bundle.TotalSpace.mk' TM (R q.proj) (d q.proj q.snd);
    let dInvTotal := fun q : T =>
      Bundle.TotalSpace.mk' TM (Rinv q.proj) ((d (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
    let Raw := S4NativeRoundL2Quotient.RoundL2Raw V;
    let se := S4NativeRoundL2Quotient.roundL2SectionSetoid V;
    let H := Quotient se;
    let mk := Quotient.mk se;
    ∀ (g : NormedAddCommGroup H),
    letI : NormedAddCommGroup H := g;
    ∀ (i : InnerProductSpace ℂ H),
    letI : InnerProductSpace ℂ H := i;
    Continuous dTotal →
    Continuous dInvTotal →
    (∀ s t : Raw, ∃ r : Raw, mk r = mk s + mk t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
    (∀ (a : ℂ) (s : Raw), ∃ r : Raw, mk r = a • mk s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
    (∀ s : Raw, ‖mk s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ s : Raw, ∃ t : Raw, U (mk s) = mk t ∧ ∀ p : S4, t.1 (R p) = d p (s.1 p)) ∧
      (∀ s : Raw, ∃ t : Raw, U.symm (mk s) = mk t ∧
        ∀ p : S4, t.1 p = (d p).symm (s.1 (R p))) := by
  intro S4 TM μ V f iV topV θ R Rinv d hR
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  have hL (p : S4) : Rinv (R p) = p := by
    change RoundS4CyclicGeometry.sphereRotate (-θ) (RoundS4CyclicGeometry.sphereRotate θ p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel,
      RoundS4CyclicGeometry.sphereRotate_zero]
  have hMeasure (t : ℝ) : MeasurePreserving (RoundS4CyclicGeometry.sphereRotate t) μ μ := by
    obtain ⟨L, hLValue, hChart, hLebesgue, hDensity, hRound⟩ :=
      S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume t
    exact hRound
  have hForwardMeasure : MeasurePreserving R μ μ := hMeasure θ
  have hInverseMeasure : MeasurePreserving Rinv μ μ := hMeasure (-θ)
  run_tac do
    liftM (recordBoundary "NATIVE_ROTATION_SPECIALIZATION_READY")
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let names := #["V", "f", "iV", "topV", "R", "Rinv", "d", "hR", "hL",
      "hForwardMeasure", "hInverseMeasure"]
    let args : Array (Lean.TSyntax `term) := names.map fun name =>
      ⟨(Lean.mkIdent (Lean.Name.mkSimple name)).raw⟩
    let generic := Lean.mkIdent ``actionOfInverseBaseMaps
    let application ← `(term| @$generic:ident $args:term*)
    let proof ← Lean.instantiateMVars
      (← Lean.Elab.Tactic.elabTermForApply application (mayPostpone := false))
    liftM (recordBoundary "NATIVE_OPAQUE_APPLICATION_ELABORATED")
    let expected ← Lean.instantiateMVars (← goal.getType)
    let inferred ← Lean.instantiateMVars (← Lean.Meta.inferType proof)
    let expected ← Lean.Meta.zetaReduce expected
    let inferred ← Lean.Meta.zetaReduce inferred
    if let some difference ← firstShapeDifference expected inferred "root" 72 then
      liftM (recordBoundary ("CYCLIC_DOMAIN_R1_FIRST_ZETA_DIFFERENCE:" ++ difference))
      throwError ("B565 native opaque application first structural difference: " ++ difference)
    liftM (recordBoundary "CYCLIC_DOMAIN_R1_TELESCOPES_MATCH_WITHOUT_DELTA")
    if (← goal.isAssigned) || proof.hasMVar then
      throwError "B565 expected a closed application in an unassigned public goal"
    -- The unchanged public theorem and exact application remain kernel-checked.
    goal.assign proof
    liftM (recordBoundary "CYCLIC_DOMAIN_OPAQUE_TERM_SUBMITTED_TO_KERNEL")
    Lean.Elab.Tactic.replaceMainGoal []

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalRotationRoundL2Isometry
