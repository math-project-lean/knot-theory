import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighPhysicalValueIsUniformlySmallBeyondOneHeight
import KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 30000000

open AdjointHigherCovariantJets AdjointTensorChartReadout
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes

universe u

private theorem continuous_tensor_norm :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ {p : ℕ} (g : ASDGeometry.Metric G)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      Continuous (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
          ASDDomains.coefficientBasis (T q)‖) := by
  classical
  intro K disk G E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro p g T hT
  let F := ASDAdjoint.AdjointModel
  let P := ASDGeometry.Complement G
  let H : P → ℝ := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) F g q ASDDomains.coefficientBasis (T q)‖
  change Continuous H
  rw [continuous_iff_continuousAt]
  intro a
  let χ := extChartAt (𝓡 4) a
  let tr := trivializationAt F (ASDAdjoint.Fiber E) a
  let U := χ.source ∩ tr.baseSet
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) a).inter tr.open_baseSet
  have ha : a ∈ U := ⟨mem_extChartAt_source a, mem_baseSet_trivializationAt F _ a⟩
  have hχ : ContinuousOn χ U :=
    (continuousOn_extChartAt a).mono inter_subset_left
  have hdom : MapsTo χ U (chartDomain E J a) := by
    intro q hq
    refine ⟨χ.map_source hq.1, ?_⟩
    change χ.symm (χ q) ∈ tr.baseSet
    rw [χ.left_inv hq.1]
    exact hq.2
  let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let L := localReadout E J g a bF T
  have hL : ContinuousOn L (chartDomain E J a) :=
    (localReadout_smooth E J g a bF T hT).continuousOn
  have hc : ContinuousOn (fun q => ‖L (χ q)‖) U := (hL.comp hχ hdom).norm
  have he : EqOn H (fun q => ‖L (χ q)‖) U := by
    intro q hq
    have hnorm : ‖L (χ q)‖ = H (χ.symm (χ q)) :=
      localReadout_norm_oldCFC E J g a bF ASDDomains.coefficientBasis T (χ q) (hdom hq)
    exact (hnorm.trans (congrArg H (χ.left_inv hq.1))).symm
  exact (hc.congr he).continuousAt (hU.mem_nhds ha)

private theorem continuous_unit_weight_jet_norm :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (Z : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
      ∀ j : ℕ, Continuous (fun q => ‖CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q‖) := by
  classical
  intro K disk G E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g A D Z hZ j
  let T := smoothJetTensor E J g A D Z hZ j
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    smoothJetTensor_smooth E J g A D Z hZ j
  have heq (q : ASDGeometry.Complement G) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) Z j q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) := by
    have hjet : CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val Z j q =
        fun v => T q v := (smoothJetTensor_full_value E J g A D Z hZ j q).symm
    exact (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q (T q) hjet).trans (one_smul ℝ _)
  simp only [heq]
  exact continuous_tensor_norm E J g T hT

theorem the_physical_jet_norm_is_continuous_and_every_selected_slot_vanishes :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (Z : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ j : ℕ, Continuous (fun q => ‖row j q‖)) ∧
    ((∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      let h := fun q : P => actualCompletedHeight disk q.val;
      ∃ H : ℝ, 3 ≤ H ∧
        ∀ q : P, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan q₀ Z hZ row
  have hc : ∀ j : ℕ, Continuous (fun q => ‖row j q‖) :=
    continuous_unit_weight_jet_norm E J g A D Z hZ
  refine ⟨hc, ?_⟩
  intro hrows n ε hε h
  obtain ⟨H, hH, _, hpoint⟩ :=
    OriginalTheSameHighPhysicalValueIsUniformlySmallBeyondOneHeight.the_same_high_physical_value_is_uniformly_small_beyond_one_height
      S hGeom hAdj hTan q₀ Z hrows n ε hε
  let _ : Measure.IsOpenPosMeasure μ :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  have hpos : ∀ O : Set P, IsOpen O → O.Nonempty → O ⊆ univ → μ O ≠ 0 :=
    fun _ hO hne _ => hO.measure_ne_zero μ hne
  have hsq : ∀ i : Fin (n + 1), ContinuousOn (fun q => ‖row i.val q‖ ^ 2) univ :=
    fun i => ((hc i.val).pow 2).continuousOn
  refine ⟨H, hH, ?_⟩
  intro q hq
  exact hpoint univ isOpen_univ hpos hsq q (mem_univ q) hq

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (Z : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ j : ℕ, Continuous (fun q => ‖row j q‖)) ∧
    ((∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      let h := fun q : P => actualCompletedHeight disk q.val;
      ∃ H : ℝ, 3 ≤ H ∧
        ∀ q : P, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) := the_physical_jet_norm_is_continuous_and_every_selected_slot_vanishes.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes
