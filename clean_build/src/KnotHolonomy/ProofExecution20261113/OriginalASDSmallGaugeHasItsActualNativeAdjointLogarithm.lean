import KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsActualSmallAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let A := ASDAdjoint.AdjointModel;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let scalar := fun a : X => (trace a).re / 2;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let conj := fun (U : V ≃ₗᵢ[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap));
  let Exp := fun x : A => ofOp (NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd V x));
  ∃ (projL : X →L[ℝ] A) (Log : X → A) (r t s C : ℝ),
    0 < r ∧ 0 < t ∧ t < s ∧ 0 < C ∧
    (∀ a, (projL a).val = skew a - (((trace (skew a)) / 2 : ℂ) • I)) ∧
    (∀ x : A, projL x.val = x) ∧ projL I = 0 ∧ Log I = 0 ∧
    (∀ x : A, SU (Exp x)) ∧
    ContDiffOn ℝ ∞ Log (Metric.ball I (2 * r)) ∧ HasFDerivAt Log projL I ∧
    (∀ a ∈ Metric.ball I r, ‖Log a‖ < s) ∧
    (∀ a ∈ Metric.ball I r, SU a →
      0 < scalar a ∧ a = scalar a • I + (projL a).val ∧ Exp (Log a) = a ∧
        ∀ x : A, ‖x‖ < s → Exp x = a → x = Log a) ∧
    (∀ x : A, ‖x‖ < t → Exp x ∈ Metric.ball I r ∧ Log (Exp x) = x) ∧
    (∀ a b, a ∈ Metric.closedBall I r → b ∈ Metric.closedBall I r →
      ‖Log a - Log b‖ ≤ C * ‖a - b‖) ∧
    (∀ n : ℕ, ∃ Cn ≥ (0 : ℝ), ∀ a ∈ Metric.closedBall I r,
      ‖iteratedFDeriv ℝ n Log a‖ ≤ Cn) ∧
    (∀ (U : V ≃ₗᵢ[ℂ] V), SU (ofOp U.toContinuousLinearMap) →
      ∀ a ∈ Metric.ball I r, SU a →
        conj U a ∈ Metric.ball I r ∧ (Log (conj U a)).val = conj U (Log a).val) ∧
    (∀ a ∈ Metric.ball I r, SU a →
      adj a ∈ Metric.ball I r ∧ Log (adj a) = - Log a) ∧
    let J := S.adjoint;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    let Gauge := ASDWeightedGauge.ContinuousGauge E;
    let AV := ASDAdjoint.Fiber E;
    let frame := fun (a : M) => trivializationAt X Y a;
    let read := fun (a q : M) (h : q ∈ (frame a).baseSet) => (frame a).continuousLinearEquivAt ℝ q h;
    let T := fun (v : Gauge) (q : M) =>
      (show Y q from (v.map q).toContinuousLinearMap);
    let Iq := fun q : M => (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).symm
      (ContinuousLinearMap.id ℂ (E.Fiber q));
    let Small := fun (v : Gauge) => ∀ q : M, ‖T v q - Iq q‖ ≤ r / 2;
    ∃ logNative : Gauge → ASDAdjoint.Section E,
      (∀ v : Gauge, Small v →
        Continuous (fun q : M => (⟨q, logNative v q⟩ : TotalSpace A AV)) ∧
        (∀ (a q : M) (hq : q ∈ (frame a).baseSet),
          ASDAdjoint.AdjointFiber.toEnd V (Log (read a q hq (T v q))) =
            ASDAdjoint.conjugateInFrame E q (H.unitaryFrame a q hq) (logNative v q)) ∧
        (∀ q : M, ‖logNative v q‖ < s ∧
          NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (logNative v q)) =
            (v.map q).toContinuousLinearMap) ∧
        ∀ ξ : ASDAdjoint.Section E, (∀ q : M, ‖ξ q‖ < s ∧
          NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (ξ q)) =
            (v.map q).toContinuousLinearMap) → ξ = logNative v) ∧
      (∀ u v : Gauge, Small u → Small v → ∀ q : M,
        ‖logNative u q - logNative v q‖ ≤ C * ‖T u q - T v q‖) ∧
      (∀ v : ASDConfiguration.SmoothGauge E,
        let vg := ASDWeightedGauge.ContinuousGauge.ofSmooth E v;
        Small vg → ASDAdjoint.SmoothSection E J (logNative vg)) ∧
      ∀ v : ASDConfiguration.SmoothGauge E,
        let vg := ASDWeightedGauge.ContinuousGauge.ofSmooth E v;
        Small vg →
        (∀ a : Completion.Surface disk,
          let C := S.atlas.charts a;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          ∃ f : Model 4 → V →L[ℂ] V,
            ContDiffOn ℝ ∞ f U ∧
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (w : V),
              f z.val w = C.unitaryFrame z
                (v.map (ASDAdjoint.coverPoint ν C.chart z) ((C.unitaryFrame z).symm w))) ∧
            (∀ z ∈ U, SU (ofOp (f z)) ∧ ‖ofOp (f z) - I‖ ≤ r / 2) ∧
            ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ w : V,
              f (ASDAdjoint.deckCoordinates ν k z) w =
                ASDAdjoint.deckUnitaryAction ν C.ell k
                  (f z (ASDAdjoint.deckUnitaryAction ν C.ell (-k) w))) →
        ASDAdjoint.OrbifoldSmoothSection E S.atlas J (logNative vg)


open private determinantPair OriginalSU2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

open private alternating_pair_in_unitary_frame deck_action_has_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

open private same_end_tensor_restricts_smoothly_to_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

open private originalEnd_sectionSmooth_of_itsActualRealHom from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction

private abbrev ModelSU := SU2Model
private abbrev ModelEnd := ASDWeightedGauge.EndModel
private abbrev ModelAdj := ASDAdjoint.AdjointModel
private abbrev ComplexOperator := ModelSU →L[ℂ] ModelSU
private abbrev RealOperator := ModelSU →L[ℝ] ModelSU
private abbrev fixedBasis := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private def fromColumn (i : Fin 2) : ModelSU →L[ℂ] ComplexOperator :=
  ContinuousLinearMap.smulRightL ℂ ModelSU ModelSU (fixedBasis.coord i).toContinuousLinearMap

private theorem rebuild_operator (F : ComplexOperator) :
    (∑ i : Fin 2, fromColumn i (F (fixedBasis i))) = F := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  change (∑ i : Fin 2, fixedBasis.repr v i • F (fixedBasis i)) = F v
  simp_rw [← map_smul]
  rw [← map_sum, fixedBasis.sum_repr]

set_option linter.style.haveILetI false in
private theorem actual_gauge_forward_hom_reads :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion;
      let M := ASDGeometry.Complement G;
      let E := S.bundle;
      let H := S.endGeometry;
      let W := E.Fiber;
      let Y := ASDWeightedGauge.EndFiber E;
      letI := G.ambientCharts;
      letI := G.ambientManifold;
      letI := H.fiberBundle;
      letI := H.vectorBundle;
      letI := H.smoothBundle;
      letI : ∀ q : M, NormedAddCommGroup (W q) := FramedSU2Bundle.normedFiber E;
      letI : ∀ q : M, InnerProductSpace ℂ (W q) := FramedSU2Bundle.hermitianFiber E;
      letI : ∀ q : M, NormedSpace ℝ (W q) := FramedSU2Bundle.realNormedFiber E;
      letI : ∀ q : M, IsScalarTower ℝ ℂ (W q) := FramedSU2Bundle.scalarTower E;
      letI : ∀ q : M, FiniteDimensional ℂ (W q) := ASDAdjoint.fiberFiniteDimensional E;
      letI : ∀ q : M, CompleteSpace (W q) := ASDAdjoint.fiberCompleteSpace E;
      ∀ (g : ASDWeightedGauge.EndSection E),
        let action := fun p : TotalSpace ModelSU W =>
          (⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd (W p.proj) (g p.proj) p.snd⟩ : TotalSpace ModelSU W);
        (Continuous action → Continuous (fun q => (⟨q,g q⟩ : TotalSpace ModelEnd Y))) ∧
        (ContMDiff ((𝓡 4).prod 𝓘(ℝ,ModelSU)) ((𝓡 4).prod 𝓘(ℝ,ModelSU)) ∞ action →
          ASDWeightedGauge.SmoothEndSection E H g) := by
  classical
  intro K disk ν omega S G M E H W Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (W q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (W q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (W q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (W q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (W q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (W q) := ASDAdjoint.fiberCompleteSpace E
  letI : ContMDiffVectorBundle ∞ ModelSU W (𝓡 4) := originalFiberSmooth E
  intro g action
  let e (q : M) := trivializationAt ModelSU W q
  have hq (q : M) : q ∈ (e q).baseSet := mem_baseSet_trivializationAt _ _ q
  let native (x : M) : W x →L[ℂ] W x := ASDAdjoint.FrobeniusEnd.toEnd (W x) (g x)
  let σ (q : M) (i : Fin 2) (x : M) : W x := (e q).symmL ℂ x (fixedBasis i)
  let col (q : M) (i : Fin 2) (x : M) : ModelSU := (e q ⟨x,native x (σ q i x)⟩).2
  let rebuild (q x : M) : ComplexOperator := ∑ i : Fin 2, fromColumn i (col q i x)
  let R : ComplexOperator →L[ℝ] RealOperator :=
    ContinuousLinearMap.restrictScalarsL ℂ ModelSU ModelSU ℝ ℝ
  have hs (q : M) (i : Fin 2) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ModelSU)) ∞
        (fun x => (⟨x,σ q i x⟩ : TotalSpace ModelSU W)) (e q).baseSet := by
    apply ((e q).contMDiffOn_section_iff (e q).open_baseSet subset_rfl).mpr
    apply contMDiffOn_const.congr
    intro x hx
    rw [← (e q).continuousLinearMapAt_apply_of_mem ℂ hx]
    exact (e q).continuousLinearMapAt_symmL hx (fixedBasis i)
  have coordinate_complex (q x : M) (hx : x ∈ (e q).baseSet) :
      ContinuousLinearMap.inCoordinates ModelSU W ModelSU W q x q x (native x) = rebuild q x := by
    rw [← rebuild_operator (ContinuousLinearMap.inCoordinates ModelSU W ModelSU W q x q x (native x))]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fromColumn i)
    change (e q).continuousLinearMapAt ℂ x (native x (σ q i x)) = _
    exact (e q).continuousLinearMapAt_apply_of_mem ℂ hx _
  have coordinate_real (q x : M) (hx : x ∈ (e q).baseSet) :
      ContinuousLinearMap.inCoordinates ModelSU W ModelSU W q x q x ((native x).restrictScalars ℝ) =
        R (rebuild q x) := by
    rw [← coordinate_complex q x hx]
    apply ContinuousLinearMap.ext
    intro w
    change (e q).continuousLinearMapAt ℝ x (native x ((e q).symmL ℝ x w)) =
      (e q).continuousLinearMapAt ℂ x (native x ((e q).symmL ℂ x w))
    rw [(e q).symmL_apply hx,(e q).symmL_apply hx,
      (e q).continuousLinearMapAt_apply_of_mem ℝ hx,
      (e q).continuousLinearMapAt_apply_of_mem ℂ hx]
  constructor
  · intro hC
    apply continuous_induced_rng.mpr
    change Continuous (fun x : M => (⟨x,native x⟩ :
      TotalSpace ComplexOperator (fun q : M => W q →L[ℂ] W q)))
    rw [continuous_iff_continuousAt]
    intro q
    apply (continuousAt_hom_bundle (RingHom.id ℂ)
      (fun x : M => (⟨x,native x⟩ : TotalSpace ComplexOperator (fun q : M => W q →L[ℂ] W q)))).mpr
    refine ⟨continuousAt_id,?_⟩
    have hcol (i : Fin 2) : ContinuousAt (col q i) q := by
      have hσ := ((hs q i).contMDiffAt ((e q).open_baseSet.mem_nhds (hq q))).continuousAt
      have hAct : ContinuousAt (fun x => (⟨x,native x (σ q i x)⟩ : TotalSpace ModelSU W)) q :=
        hC.continuousAt.comp hσ
      exact (((e q).continuousAt ((e q).mem_source.mpr (hq q))).comp hAct).snd
    have hRebuild : ContinuousAt (rebuild q) q := by
      change ContinuousAt (fun x => ∑ i : Fin 2, fromColumn i (col q i x)) q
      simp only [Fin.sum_univ_two]
      exact ((fromColumn 0).continuous.continuousAt.comp (hcol 0)).add
        ((fromColumn 1).continuous.continuousAt.comp (hcol 1))
    apply hRebuild.congr_of_eventuallyEq
    filter_upwards [(e q).open_baseSet.mem_nhds (hq q)] with x hx
    exact coordinate_complex q x hx
  · intro hS
    apply originalEnd_sectionSmooth_of_itsActualRealHom S g
    intro q
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id,?_⟩
    have hcol (i : Fin 2) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ModelSU) ∞ (col q i) q := by
      apply (ContMDiffOn.contMDiffAt ?_ ((e q).open_baseSet.mem_nhds (hq q)))
      apply ((e q).contMDiffOn_section_iff (e q).open_baseSet subset_rfl).mp
      exact hS.comp_contMDiffOn (hs q i)
    have hRebuild : ContMDiffAt (𝓡 4) 𝓘(ℝ,ComplexOperator) ∞ (rebuild q) q :=
      ContMDiffAt.sum fun i _ =>
        ((fromColumn i).restrictScalars ℝ).contDiff.comp_contMDiffAt (hcol i)
    apply (R.contDiff.comp_contMDiffAt hRebuild).congr_of_eventuallyEq
    filter_upwards [(e q).open_baseSet.mem_nhds (hq q)] with x hx
    exact coordinate_real q x hx

private theorem actual_su_in_unitary_frame {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : W ≃ₗᵢ[ℂ] ModelSU) (D : W [⋀^Fin 2]→L[ℂ] ℂ) (hD : D ≠ 0)
    (g : W → W) (hH : ∀ v w, inner ℂ (g v) (g w) = inner ℂ v w)
    (hDet : ∀ v w : W, D ![g v,g w] = D ![v,w]) :
    (∀ v w : ModelSU, inner ℂ (e (g (e.symm v))) (e (g (e.symm w))) = inner ℂ v w) ∧
      ∀ v w : ModelSU,
        determinantPair (e (g (e.symm v))) (e (g (e.symm w))) = determinantPair v w := by
  refine ⟨?_,?_⟩
  · intro v w
    rw [e.inner_map_map,hH,e.symm.inner_map_map]
  · obtain ⟨c,hc⟩ := alternating_pair_in_unitary_frame e D.toAlternatingMap
    have hc₀ : c ≠ 0 := by
      intro hz
      apply hD
      apply ContinuousAlternatingMap.ext
      intro x
      have hx : ![x 0,x 1] = x := by
        funext i
        fin_cases i <;> rfl
      change D.toAlternatingMap x = 0
      rw [← hx,hc,hz,zero_mul]
    intro v w
    apply mul_left_cancel₀ hc₀
    calc
      _ = D.toAlternatingMap ![g (e.symm v),g (e.symm w)] := (hc _ _).symm
      _ = D.toAlternatingMap ![e.symm v,e.symm w] := hDet _ _
      _ = c * determinantPair v w := by
        simpa only [e.apply_symm_apply] using hc (e.symm v) (e.symm w)

private theorem unitary_frame_map_exp {W Z : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z] [CompleteSpace Z]
    (e : W ≃ₗᵢ[ℂ] Z) (g : W →L[ℂ] W) :
    e.conjStarAlgEquiv (NormedSpace.exp g) = NormedSpace.exp (e.conjStarAlgEquiv g) := by
  let : NormedAlgebra ℚ (W →L[ℂ] W) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Z →L[ℂ] Z) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp e.conjStarAlgEquiv
    e.conjStarAlgEquiv.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional g

private theorem small_half_ball {r : ℝ} (hr : 0 < r) {x c : ModelEnd}
    (h : ‖x - c‖ ≤ r / 2) : x ∈ Metric.ball c r :=
  Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact h.trans_lt (half_lt_self hr))

set_option linter.style.haveILetI false in
theorem the_same_small_original_gauge_has_one_actual_native_adjoint_logarithm :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro A op ofOp I adj trace scalar skew twoDet SU conj Exp
  obtain ⟨projL,Log,r,t,s,C,hr,ht,hts,hC,hProj,hProjFix,hProjI,hLogI,hExpSU,hSmooth,
      hDerivative,hSmallLog,hLocal,hSmallExp,hLipschitz,hBounds,hCov,hAdj⟩ :=
    OriginalASDEndHasItsActualSmallAdjointLogarithm.the_original_end_su2_has_its_smooth_equivariant_small_adjoint_logarithm
  refine ⟨projL,Log,r,t,s,C,hr,ht,hts,hC,hProj,hProjFix,hProjI,hLogI,hExpSU,hSmooth,hDerivative,
    hSmallLog,hLocal,hSmallExp,hLipschitz,hBounds,hCov,hAdj,?_⟩
  intro J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Gauge AV frame read T Iq Small
  let eqv := ASDAdjoint.FrobeniusEnd.operatorEquiv V
  let native (q : M) := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q)
  let adOp := ASDAdjoint.AdjointFiber.toEnd V
  let nativeAdj (q : M) := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
  have adOp_injective : Injective adOp := fun _ _ h => Subtype.ext h
  have expOp (x : A) : op (Exp x) = NormedSpace.exp (adOp x) := eqv.apply_symm_apply _
  have self (q : M) : q ∈ (frame q).baseSet := mem_baseSet_trivializationAt X Y q
  let unitary (a q : M) (h : q ∈ (frame a).baseSet) := H.unitaryFrame a q h
  let select (q : M) := unitary q q (self q)
  have readOp (a q : M) (hq : q ∈ (frame a).baseSet) (g : Y q) :
      op (read a q hq g) = (unitary a q hq).conjStarAlgEquiv (native q g) :=
    H.frame_conjugation a q hq g
  have chartValue (a q : M) (hq : q ∈ (frame a).baseSet) (g : Y q) :
      (frame a ⟨q,g⟩).2 = read a q hq g := by
    rw [← (frame a).continuousLinearMapAt_apply_of_mem ℝ hq]
    exact (congrFun ((frame a).coe_continuousLinearEquivAt_eq (R := ℝ) hq) g).symm
  have readId (a q : M) (h : q ∈ (frame a).baseSet) : read a q h (Iq q) = I := by
    apply eqv.injective
    change op (read a q h (Iq q)) = op I
    rw [readOp]
    have hn : native q (Iq q) = 1 :=
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).apply_symm_apply _
    have hm : op I = 1 := eqv.apply_symm_apply _
    rw [hn,hm,map_one]
  have readNorm (a q : M) (h : q ∈ (frame a).baseSet) (g : Y q) :
      ‖read a q h g‖ = ‖g‖ := EndTensorBorelReadout.trivialization_norm E H a q h g
  have native_SU (v : Gauge) (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V) (g : X)
      (hg : op g = U.conjStarAlgEquiv (native q (T v q))) : SU g := by
    have hAct (w : V) : op g w = U (v.map q (U.symm w)) :=
      congrArg (fun L : V →L[ℂ] V => L w) hg
    have hS := actual_su_in_unitary_frame U (E.bundle.determinant q.val)
      (E.bundle.determinant_nonzero q.val) (fun x => v.map q x)
      (v.hermitian q) (v.determinant q)
    refine ⟨?_,?_⟩
    · intro w w'
      rw [hAct w,hAct w']
      exact hS.1 w w'
    · intro w w'
      rw [hAct w,hAct w']
      exact hS.2 w w'
  have readSmall (v : Gauge) (hv : Small v) (a q : M) (hq : q ∈ (frame a).baseSet) :
      ‖read a q hq (T v q) - I‖ ≤ r / 2 := by
    rw [← readId a q hq,← map_sub,readNorm]
    exact hv q
  have readBall (v : Gauge) (hv : Small v) (a q : M) (hq : q ∈ (frame a).baseSet) :
      read a q hq (T v q) ∈ Metric.ball I r := small_half_ball hr (readSmall v hv a q hq)
  have frameSU (v : Gauge) (a q : M) (hq : q ∈ (frame a).baseSet) :
      SU (read a q hq (T v q)) := native_SU v q (unitary a q hq) _ (readOp a q hq (T v q))
  let iso (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V) := AdjointUnitaryConjugation.adjointConjugation E q U
  have isoOp (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V) (ξ : AV q) :
      adOp (iso q U ξ) = U.conjStarAlgEquiv (nativeAdj q ξ) :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q U) ξ
  let inFrame (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V) (g : X) : AV q := (iso q U).symm (Log g)
  have inFrameOp (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V) (g : X) :
      U.conjStarAlgEquiv (nativeAdj q (inFrame q U g)) = adOp (Log g) :=
    (isoOp q U _).symm.trans (congrArg adOp ((iso q U).apply_symm_apply (Log g)))
  have inFrame_exp (v : Gauge) (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V)
      (g : X) (hg : op g = U.conjStarAlgEquiv (native q (T v q)))
      (hb : g ∈ Metric.ball I r) (hSU : SU g) :
      ‖inFrame q U g‖ < s ∧ NormedSpace.exp (nativeAdj q (inFrame q U g)) = native q (T v q) := by
    refine ⟨?_,?_⟩
    · change ‖(iso q U).symm (Log g)‖ < s
      rw [(iso q U).symm.norm_map]
      exact hSmallLog g hb
    · apply U.conjStarAlgEquiv.injective
      calc
        _ = NormedSpace.exp (U.conjStarAlgEquiv (nativeAdj q (inFrame q U g))) :=
          unitary_frame_map_exp U _
        _ = NormedSpace.exp (adOp (Log g)) := congrArg NormedSpace.exp (inFrameOp q U g)
        _ = op (Exp (Log g)) := (expOp _).symm
        _ = op g := congrArg op (hLocal g hb hSU).2.2.1
        _ = _ := hg
  let picked (v : Gauge) (q : M) := read q q (self q) (T v q)
  let logNative (v : Gauge) : ASDAdjoint.Section E := fun q => inFrame q (select q) (picked v q)
  have native_exp (v : Gauge) (hv : Small v) (q : M) :
      ‖logNative v q‖ < s ∧ NormedSpace.exp (nativeAdj q (logNative v q)) = native q (T v q) :=
    inFrame_exp v q (select q) (picked v q) (readOp q q (self q) (T v q))
      (readBall v hv q q (self q)) (frameSU v q q (self q))
  have unique_at (v : Gauge) (hv : Small v) (q : M) (ξ : AV q)
      (hs : ‖ξ‖ < s) (he : NormedSpace.exp (nativeAdj q ξ) = native q (T v q)) :
      ξ = logNative v q := by
    let U := select q
    let F := iso q U
    let g := picked v q
    have hNorm : ‖F ξ‖ < s := by rw [F.norm_map]; exact hs
    have hExp : Exp (F ξ) = g := by
      apply eqv.injective
      change op (Exp (F ξ)) = op g
      rw [expOp]
      calc
        NormedSpace.exp (adOp (F ξ)) = NormedSpace.exp (U.conjStarAlgEquiv (nativeAdj q ξ)) :=
          congrArg NormedSpace.exp (isoOp q U ξ)
        _ = U.conjStarAlgEquiv (NormedSpace.exp (nativeAdj q ξ)) := (unitary_frame_map_exp _ _).symm
        _ = op g := (congrArg U.conjStarAlgEquiv he).trans (readOp q q (self q) (T v q)).symm
    have hEq := (hLocal g (readBall v hv q q (self q)) (frameSU v q q (self q))).2.2.2
      (F ξ) hNorm hExp
    apply F.injective
    change F ξ = F (F.symm (Log g))
    rw [F.apply_symm_apply]
    exact hEq
  have arbitrary_read (v : Gauge) (hv : Small v) (q : M) (U : E.Fiber q ≃ₗᵢ[ℂ] V)
      (g : X) (hg : op g = U.conjStarAlgEquiv (native q (T v q)))
      (hb : g ∈ Metric.ball I r) (hSU : SU g) :
      adOp (Log g) = U.conjStarAlgEquiv (nativeAdj q (logNative v q)) := by
    have h := inFrame_exp v q U g hg hb hSU
    have hEq := unique_at v hv q (inFrame q U g) h.1 h.2
    rw [← hEq]
    exact (inFrameOp q U g).symm
  have all_reads (v : Gauge) (hv : Small v) (a q : M) (hq : q ∈ (frame a).baseSet) :
      adOp (Log (read a q hq (T v q))) =
        ASDAdjoint.conjugateInFrame E q (unitary a q hq) (logNative v q) :=
    arbitrary_read v hv q (unitary a q hq) _ (readOp a q hq (T v q))
      (readBall v hv a q hq) (frameSU v a q hq)
  let logEnd (v : Gauge) : ASDWeightedGauge.EndSection E := fun q => (logNative v q).val
  have actual_read (v : Gauge) (hv : Small v) (a q : M) (hq : q ∈ (frame a).baseSet) :
      read a q hq (logEnd v q) = (Log (read a q hq (T v q))).val := by
    apply eqv.injective
    change op (read a q hq (logEnd v q)) = adOp (Log (read a q hq (T v q)))
    exact (readOp a q hq (logEnd v q)).trans (all_reads v hv a q hq).symm
  have coord_log (v : Gauge) (hv : Small v) (a x : M) (hx : x ∈ (frame a).baseSet) :
      (frame a ⟨x,logEnd v x⟩).2 = (Log ((frame a ⟨x,T v x⟩).2)).val := by
    rw [chartValue a x hx,chartValue a x hx,actual_read v hv a x hx]
  have in_smooth_ball (v : Gauge) (hv : Small v) (q : M) :
      (frame q ⟨q,T v q⟩).2 ∈ Metric.ball I (2 * r) := by
    rw [chartValue q q (self q)]
    exact Metric.ball_subset_ball (by linarith) (readBall v hv q q (self q))
  have cont_log (v : Gauge) (hv : Small v) :
      Continuous (fun q : M => (⟨q,logNative v q⟩ : TotalSpace A AV)) := by
    have ht : Continuous (fun q : M => (⟨q,T v q⟩ : TotalSpace X Y)) :=
      (actual_gauge_forward_hom_reads S (T v)).1 v.continuous
    have hEnd : Continuous (fun q : M => (⟨q,logEnd v q⟩ : TotalSpace X Y)) := by
      rw [continuous_iff_continuousAt]
      intro q
      apply (FiberBundle.continuousAt_section X q).mpr
      let c (x : M) : X := (frame q ⟨x,T v x⟩).2
      have hRead : ContinuousAt c q :=
        (FiberBundle.continuousAt_section X q).mp (ht.continuousAt (x := q))
      have hAt : ContinuousAt Log (c q) := hSmooth.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (in_smooth_ball v hv q))
      have hComp : ContinuousAt (fun x : M => Log (c x)) q := hAt.comp (f := c) hRead
      have hVal : ContinuousAt (fun x : M => (Log (c x)).val) q :=
        continuous_subtype_val.continuousAt.comp (f := fun x : M => Log (c x)) hComp
      apply hVal.congr_of_eventuallyEq
      filter_upwards [(frame q).open_baseSet.mem_nhds (self q)] with x hx
      exact coord_log v hv q x hx
    let W := fun q : M => E.Fiber q →L[ℂ] E.Fiber q
    let forgetEnd (p : TotalSpace X Y) : TotalSpace ComplexOperator W :=
      ⟨p.proj,native p.proj p.snd⟩
    let forgetAdj (p : TotalSpace A AV) : TotalSpace ComplexOperator W :=
      ⟨p.proj,nativeAdj p.proj p.snd⟩
    have hp : Continuous (forgetEnd ∘ fun q : M => (⟨q,logEnd v q⟩ : TotalSpace X Y)) :=
      (continuous_induced_rng (f := forgetEnd)).mp hEnd
    exact (continuous_induced_rng (f := forgetAdj)).mpr hp
  have smooth_log (v : ASDConfiguration.SmoothGauge E)
      (hv : Small (ASDWeightedGauge.ContinuousGauge.ofSmooth E v)) :
      ASDAdjoint.SmoothSection E J (logNative (ASDWeightedGauge.ContinuousGauge.ofSmooth E v)) := by
    let vg := ASDWeightedGauge.ContinuousGauge.ofSmooth E v
    have hg : ASDWeightedGauge.SmoothEndSection E H (T vg) :=
      (actual_gauge_forward_hom_reads S (T vg)).2 v.smooth
    have hEnd : ASDWeightedGauge.SmoothEndSection E H (logEnd vg) := by
      intro q
      let e := frame q
      apply (e.contMDiffAt_section_iff (self q)).mpr
      let c (x : M) : X := (e ⟨x,T vg x⟩).2
      have hRead : ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ c q :=
        (e.contMDiffAt_section_iff (self q)).mp (hg q)
      have hAt : ContDiffAt ℝ ∞ Log (c q) := hSmooth.contDiffAt
        (Metric.isOpen_ball.mem_nhds (in_smooth_ball vg hv q))
      have hComp : ContMDiffAt (𝓡 4) 𝓘(ℝ,A) ∞ (fun x : M => Log (c x)) q :=
        hAt.comp_contMDiffAt (f := c) hRead
      let incl := (ASDAdjoint.adjointSubmodule V).subtypeL
      have hIncl : ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ (fun x : M => incl (Log (c x))) q :=
        incl.contDiff.comp_contMDiffAt (f := fun x : M => Log (c x)) hComp
      apply hIncl.congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds (self q)] with x hx
      exact coord_log vg hv q x hx
    let Tan := TangentSpace (𝓡 4) (M := M)
    let a : CovariantSobolev.Tensor (n := 4) (V := Y) 0 :=
      fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Tan q) (logEnd vg q)
    have ha : CovariantSobolev.SmoothTensor X a := by
      apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H a).mpr
      intro U hU W hW
      exact hEnd.contMDiffOn
    have hm (q : M) (args : Fin 0 → Tan q) :
        a q args ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := (logNative vg q).property
    let b : ASDAdjoint.CovariantTensor E 0 :=
      fun q => (a q).codRestrict (ASDAdjoint.adjointSubmodule (E.Fiber q)) (hm q)
    have hb : CovariantSobolev.SmoothTensor A b :=
      (same_end_tensor_restricts_smoothly_to_adjoint S 0 a ha hm).1
    apply contMDiffOn_univ.mp
    exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J b hb Set.univ isOpen_univ
      Fin.elim0 (fun j => Fin.elim0 j)
  refine ⟨logNative,?_,?_,smooth_log,?_⟩
  · intro v hv
    exact ⟨cont_log v hv,all_reads v hv,native_exp v hv,
      fun ξ hξ => funext fun q => unique_at v hv q (ξ q) (hξ q).1 (hξ q).2⟩
  · intro w v hw hv q
    let U := select q
    let F := iso q U
    have hNative : ‖logNative w q - logNative v q‖ = ‖Log (picked w q) - Log (picked v q)‖ := by
      change ‖F.symm (Log (picked w q)) - F.symm (Log (picked v q))‖ = _
      rw [← map_sub,F.symm.norm_map]
    have hRead : ‖picked w q - picked v q‖ = ‖T w q - T v q‖ := by
      change ‖read q q (self q) (T w q) - read q q (self q) (T v q)‖ = _
      rw [← map_sub,readNorm]
    rw [hNative,← hRead]
    exact hLipschitz _ _ (Metric.ball_subset_closedBall (readBall w hw q q (self q)))
      (Metric.ball_subset_closedBall (readBall v hv q q (self q)))
  · intro v vg hv hOrb
    refine ⟨smooth_log v hv,?_⟩
    intro a
    let C := S.atlas.charts a
    let U := ASDGeometry.uniformizingSource G ν C.chart
    obtain ⟨f,hF,hFRead,hFSmall,hFDeck⟩ := hOrb a
    let model (z : Model 4) := ofOp (f z)
    have hModel (z : Model 4) (hz : z ∈ U) : model z ∈ Metric.ball I r :=
      small_half_ball hr (hFSmall z hz).2
    have modelOp (z : Model 4) : op (model z) = f z := eqv.apply_symm_apply _
    refine ⟨fun z => Log (model z),?_,?_,?_⟩
    · have hOf : ContDiff ℝ ∞ (fun g : V →L[ℂ] V => ofOp g) :=
        (eqv.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
      exact hSmooth.comp (hOf.comp_contDiffOn hF)
        (fun z hz => Metric.ball_subset_ball (by linarith) (hModel z hz))
    · intro z
      let q := ASDAdjoint.coverPoint ν C.chart z
      let U := C.unitaryFrame z
      have hOp : op (model z.val) = U.conjStarAlgEquiv (native q (T vg q)) := by
        rw [modelOp]
        apply ContinuousLinearMap.ext
        exact hFRead z
      apply adOp_injective
      exact (arbitrary_read vg hv q U _ hOp (hModel z.val z.property.1)
        (hFSmall z.val z.property.1).1).trans (C.frame_conjugation z (logNative vg q)).symm
    · intro k z hz
      let z' := ASDAdjoint.deckCoordinates ν k z
      have hz' : z' ∈ U := C.deck_source k z hz
      obtain ⟨D,hD,hDInv⟩ := deck_action_has_unitary_frame ν C.ell k
      have hFrame : f z' = D.conjStarAlgEquiv (f z) := by
        apply ContinuousLinearMap.ext
        intro w
        change f z' w = D (f z (D.symm w))
        rw [hD,hDInv]
        exact hFDeck k z hz w
      let y := C.isotropy k (Log (model z))
      have hY : adOp y = D.conjStarAlgEquiv (adOp (Log (model z))) := by
        apply ContinuousLinearMap.ext
        intro w
        change adOp (C.isotropy k (Log (model z))) w = D (adOp (Log (model z)) (D.symm w))
        rw [hD,hDInv]
        exact C.isotropy_actual k (Log (model z)) w
      have hExp : Exp y = model z' := by
        apply eqv.injective
        change op (Exp y) = op (model z')
        have hBaseExp : Exp (Log (model z)) = model z :=
          (hLocal (model z) (hModel z hz) (hFSmall z hz).1).2.2.1
        calc
          op (Exp y) = NormedSpace.exp (adOp y) := expOp y
          _ = NormedSpace.exp (D.conjStarAlgEquiv (adOp (Log (model z)))) :=
            congrArg NormedSpace.exp hY
          _ = D.conjStarAlgEquiv (NormedSpace.exp (adOp (Log (model z)))) :=
            (unitary_frame_map_exp D _).symm
          _ = D.conjStarAlgEquiv (op (Exp (Log (model z)))) :=
            congrArg D.conjStarAlgEquiv (expOp _).symm
          _ = D.conjStarAlgEquiv (op (model z)) :=
            congrArg (fun g : X => D.conjStarAlgEquiv (op g)) hBaseExp
          _ = f z' := (congrArg D.conjStarAlgEquiv (modelOp z)).trans hFrame.symm
          _ = op (model z') := (modelOp z').symm
      have hBound : ‖y‖ < s := by
        change ‖C.isotropy k (Log (model z))‖ < s
        rw [(C.isotropy k).norm_map]
        exact hSmallLog _ (hModel z hz)
      exact ((hLocal (model z') (hModel z' hz') (hFSmall z' hz').1).2.2.2 y hBound hExp).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
