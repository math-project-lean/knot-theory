import KnotHolonomy.ProofExecution20261113.OriginalASDTrueCAndIncomingAngularModesSupplyTheirWeightedNormalInverses
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasActualSmoothFiniteModeCutoffApproximants

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1263:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e763c246e74c_B1263_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem bounded_value_lift
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : Y →L[ℝ] V) (hread : Function.Injective read) (output : Y → V)
    (valueMap outputMap : X →L[ℝ] V) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ x : X, ∃ y : Y, read y = valueMap x ∧ output y = outputMap x ∧
      ‖y‖ ≤ ‖valueMap x‖ + k * ‖outputMap x‖) :
    ∃ (C : ℝ) (Z : X →L[ℝ] Y), 0 < C ∧ ‖Z‖ ≤ C ∧
      ∀ x : X, read (Z x) = valueMap x ∧ output (Z x) = outputMap x := by
  choose z hVal hOut hBound using h
  let Z₀ : X →ₗ[ℝ] Y :=
    { toFun := z
      map_add' := fun x y => hread <| by
        rw [hVal, map_add read, hVal x, hVal y, map_add]
      map_smul' := fun s x => hread <| by
        change read (z (s • x)) = read (s • z x)
        rw [hVal, map_smul read, hVal x, map_smul] }
  let C := 1 + ‖valueMap‖ + k * ‖outputMap‖
  have hC : 0 < C := by unfold C; positivity
  have hNorm (x : X) : ‖Z₀ x‖ ≤ C * ‖x‖ := by
    change ‖z x‖ ≤ C * ‖x‖
    calc
      ‖z x‖ ≤ ‖valueMap x‖ + k * ‖outputMap x‖ := hBound x
      _ ≤ ‖valueMap‖ * ‖x‖ + k * (‖outputMap‖ * ‖x‖) :=
        add_le_add (valueMap.le_opNorm x) (mul_le_mul_of_nonneg_left (outputMap.le_opNorm x) hk)
      _ = (‖valueMap‖ + k * ‖outputMap‖) * ‖x‖ := by ring
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg x)
  let Z := Z₀.mkContinuous C hNorm
  exact ⟨C,Z,hC,Z₀.mkContinuous_norm_le hC.le hNorm,fun x => ⟨hVal x,hOut x⟩⟩

private def cutoffCLM (L : 𝓢(Spatial, ℂ)) : SpatialL2 →L[ℂ] SpatialL2 :=
  ∑ j : Fin 3, ((spatialCoefficient j).compLpL 2 (volume : Measure Spatial)).comp
    (schwartzL2Product (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} L))

private theorem cutoffCLM_apply (L : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
    cutoffCLM L u = cutoffCommutator L u := by
  simp only [cutoffCLM, cutoffCommutator, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

run_cmd recordBoundary "EXACT_LINEAR_SELECTION_AND_CUTOFF"

private theorem closed_graph_time_representative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (graph : Submodule ℝ (X × X)) (hgraph : IsClosed (graph : Set (X × X)))
    (dt : Measure ℝ) (u g : ℝ → X) (hu : MemLp u 2 dt) (hg : MemLp g 2 dt)
    (h : ∀ᵐ t ∂dt, (u t,g t) ∈ graph) :
    ∃ p : ℝ → graph, MemLp p 2 dt ∧ (∀ᵐ t ∂dt, (p t).val = (u t,g t)) ∧
      eLpNorm p 2 dt ≤ eLpNorm u 2 dt + eLpNorm g 2 dt := by
  classical
  let p (t : ℝ) : graph := if ht : (u t,g t) ∈ graph then ⟨(u t,g t),ht⟩ else 0
  have hp : (fun t => (p t).val) =ᵐ[dt] fun t => (u t,g t) := by
    filter_upwards [h] with t ht
    simp only [p,dite_eq_left ht]
  have hMp : AEStronglyMeasurable p dt :=
    (hgraph.isClosedEmbedding_subtypeVal.isEmbedding.aestronglyMeasurable_comp_iff).mp
      ((hu.aestronglyMeasurable.prodMk hg.aestronglyMeasurable).congr hp.symm)
  have hNorm : ∀ᵐ t ∂dt, ‖p t‖ ≤ ‖‖u t‖ + ‖g t‖‖ := by
    filter_upwards [hp] with t ht
    change ‖(p t).val‖ ≤ ‖‖u t‖ + ‖g t‖‖
    rw [ht, Prod.norm_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hSum : MemLp (fun t => ‖u t‖ + ‖g t‖) 2 dt := hu.norm.add hg.norm
  refine ⟨p,hSum.mono hMp hNorm,hp,?_⟩
  calc
    eLpNorm p 2 dt ≤ eLpNorm (fun t => ‖u t‖ + ‖g t‖) 2 dt := eLpNorm_mono_ae hMp hNorm
    _ ≤ eLpNorm (fun t => ‖u t‖) 2 dt + eLpNorm (fun t => ‖g t‖) 2 dt :=
      eLpNorm_add_le (by norm_num)
    _ = eLpNorm u 2 dt + eLpNorm g 2 dt := by rw [eLpNorm_norm _ hu.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable]

run_cmd recordBoundary "EXACT_CLOSED_GRAPH_MEASURABLE_SELECTION"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
set_option maxHeartbeats 1500000 in
theorem the_actual_angular_graph_has_its_joint_measured_arclength_H1_lift :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) (R S : ℝ),
  0 < R → ∀ hR : R ≤ innerRadius K, R ≤ S →
  ∀ (conn : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
    let A := conn.val;
    let hA := conn.property.1;
    let hreg := conn.property.2;
    ∀ (q : ℚ), (n : ℝ) * (q : ℝ) = (ell : ℝ) →
    ∀ (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
      (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)),
      NativeCollarNormalForm K A (q : ℝ) beta S →
      ∀ (chi : 𝓢(Spatial, ℝ)), HasCompactSupport (chi : Spatial → ℝ) →
        tsupport chi ⊆ tubeArclengthSpatialRegion K c R →
        let hν : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn;
        let Hn := FixedCone.H K (n : ℝ);
        let Graph := (maximalHessian K hν z₀ A hA hreg).graph;
        let dt := (volume : Measure ℝ);
        let U := wholeRegularCoverL2Map K hn ell z₀ b hR;
        let B := regularLongitudeMultiplier K R beta hbeta (nativeLongitudeBound K beta hbeta)
          (nativeLongitudeBound_spec K beta hbeta);
        let Rloc := fun v : Hn => complexifyRealL2 (regularArclengthL2 K c R (U v));
        let G := fun v w : Hn => complexifyRealL2 (regularArclengthL2 K c R (U w - B (U v)));
        let L := realSchwartz chi;
        letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1;
        ∃ (C : ℝ) (Z : Graph →L[ℝ] SpatialH1),
          0 < C ∧ ‖Z‖ ≤ C ∧
          (∀ p : Graph, EuclideanDerivatives.value (Z p) = schwartzL2Product L (Rloc p.val.1) ∧
            spatialH1Operator (Z p) = schwartzL2Product L (G p.val.1 p.val.2) +
              cutoffCommutator L (Rloc p.val.1)) ∧
          ∀ (u g : ℝ → Hn), MemLp u 2 dt → MemLp g 2 dt →
            (∀ᵐ t ∂dt, (u t,g t) ∈ Graph) →
            ∃ p : ℝ → Graph,
              MemLp p 2 dt ∧ (∀ᵐ t ∂dt, (p t).val = (u t,g t)) ∧
              MemLp (fun t => Z (p t)) 2 dt ∧
              eLpNorm (fun t => Z (p t)) 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
              ∀ᵐ t ∂dt,
                EuclideanDerivatives.value (Z (p t)) = schwartzL2Product L (Rloc (u t)) ∧
                spatialH1Operator (Z (p t)) = schwartzL2Product L (G (u t) (g t)) +
                  cutoffCommutator L (Rloc (u t)) := by
  intro K n hn ell z₀ b c R S hR0 hR hRS conn A hA hreg q hcompat beta hbeta hcollar
    chi hc hs hν Hn Graph dt U B Rloc G L
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1
  let fst : Graph →L[ℝ] Hn := (ContinuousLinearMap.fst ℝ Hn Hn).comp Graph.subtypeL
  let snd : Graph →L[ℝ] Hn := (ContinuousLinearMap.snd ℝ Hn Hn).comp Graph.subtypeL
  let chart := complexifyRealL2.comp (regularArclengthPullbackCLM K c R)
  let uRead : Graph →L[ℝ] SpatialL2 := chart.comp (U.comp fst)
  let gRead : Graph →L[ℝ] SpatialL2 := chart.comp (U.comp snd - B.comp (U.comp fst))
  let m := (schwartzL2Product L).restrictScalars ℝ
  let valueMap : Graph →L[ℝ] SpatialL2 := m.comp uRead
  let outputMap : Graph →L[ℝ] SpatialL2 :=
    m.comp gRead + ((cutoffCLM L).restrictScalars ℝ).comp uRead
  let read : SpatialH1 →L[ℝ] SpatialL2 := EuclideanDerivatives.value.restrictScalars ℝ
  have hRead : Function.Injective read := EuclideanDerivatives.value_injective
  have huRead (p : Graph) : uRead p = Rloc p.val.1 := rfl
  have hgRead (p : Graph) : gRead p = G p.val.1 p.val.2 := rfl
  have hv (p : Graph) : valueMap p = schwartzL2Product L (Rloc p.val.1) :=
    congrArg (schwartzL2Product L) (huRead p)
  have ho (p : Graph) : outputMap p =
      schwartzL2Product L (G p.val.1 p.val.2) + cutoffCommutator L (Rloc p.val.1) := by
    change schwartzL2Product L (gRead p) + cutoffCLM L (uRead p) = _
    rw [huRead, hgRead, cutoffCLM_apply]
  have hLocal (p : Graph) : ∃ v : SpatialH1,
      read v = valueMap p ∧ spatialH1Operator v = outputMap p ∧
      ‖v‖ ≤ ‖valueMap p‖ + (2 * Real.pi)⁻¹ * ‖outputMap p‖ := by
    rw [hv,ho]
    exact native_maximal_arclength_local_H1 K hn ell z₀ b c hR0 hR hRS
      A hA hreg q hcompat beta hbeta hcollar p.val.1 p.val.2 p.property chi hc hs
  run_tac liftM (recordBoundary "SAME_NATIVE_ARCLENGTH_VALUES_AND_OUTPUTS")
  obtain ⟨C,Z,hC,hZ,hVal⟩ := bounded_value_lift read hRead spatialH1Operator valueMap outputMap
    ((2 * Real.pi)⁻¹) (by positivity) hLocal
  have hOriginal (p : Graph) : EuclideanDerivatives.value (Z p) =
      schwartzL2Product L (Rloc p.val.1) ∧ spatialH1Operator (Z p) =
        schwartzL2Product L (G p.val.1 p.val.2) + cutoffCommutator L (Rloc p.val.1) :=
    ⟨(hVal p).1.trans (hv p),(hVal p).2.trans (ho p)⟩
  refine ⟨C,Z,hC,hZ,hOriginal,?_⟩
  intro u g hu hg hGraph
  have hClosed : IsClosed (Graph : Set (Hn × Hn)) := maximalHessian_isClosed K hν z₀ A hA hreg
  obtain ⟨p,hp,hpRead,hpNorm⟩ := closed_graph_time_representative Graph hClosed dt u g hu hg hGraph
  have hZMem : MemLp (fun t => Z (p t)) 2 dt := Z.comp_memLp' hp
  have hZN : ∀ᵐ t ∂dt, ‖Z (p t)‖ ≤ C * ‖p t‖ :=
    Filter.Eventually.of_forall fun t =>
      (Z.le_opNorm (p t)).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))
  have hTimeBound : eLpNorm (fun t => Z (p t)) 2 dt ≤
      ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) :=
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm p 2 dt :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hZMem.aestronglyMeasurable hZN 2
      _ ≤ _ := mul_le_mul_of_nonneg_left hpNorm zero_le
  refine ⟨p,hp,hpRead,hZMem,hTimeBound,?_⟩
  filter_upwards [hpRead] with t ht
  have H := hOriginal (p t)
  rw [ht] at H
  exact H

run_cmd recordBoundary "SAME_H1_AND_AE_TIME_PROFILE"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles
