import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
universe u
set_option linter.style.haveILetI false

section FrameSmoothBridge

section AdjBridge
open private adjointCoordinates adjointCoordinates_smoothAt frameSet_self
  transitionToFrame transitionInverse_apply transitionInverse_smoothAt
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private theorem adj_coord_of_section_smoothAt
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (T : ASDAdjoint.Section E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun x => adjointCoordinates E q x (T x)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  exact adjointCoordinates_smoothAt E J q q (frameSet_self E q) T ∞ le_rfl hT

private theorem adj_section_of_coord_smoothAt
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (T : ASDAdjoint.Section E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun x => adjointCoordinates E q x (T x)) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hcoordA
  let eJ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hqJ : q ∈ eJ.baseSet := mem_baseSet_trivializationAt _ _ q
  have hinv := transitionInverse_smoothAt E J q q q (frameSet_self E q) hqJ
  rw [Bundle.contMDiffAt_section (IB := 𝓡 4) (E := ASDAdjoint.Fiber E) q]
  apply (hinv.clm_apply hcoordA).congr_of_eventuallyEq
  filter_upwards [eJ.open_baseSet.mem_nhds hqJ] with x hx
  have h1 := transitionInverse_apply E J q q x hx (adjointCoordinates E q x (T x))
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  exact (eJ.continuousLinearMapAt_apply_of_mem (R := ℝ) hx (T x)).symm.trans h1.symm

end AdjBridge

section EndBridge
open private coordinate endCoordinates_smoothAt frameSet_self
  transitionToFrame transitionInverse_apply transitionInverse_smoothAt
  from KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction

private theorem end_coord_of_section_smoothAt
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
    (T : ASDWeightedGauge.EndSection E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel) ∞
      (fun x => coordinate E q x (T x)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro hT
  exact endCoordinates_smoothAt E H q q (frameSet_self E q) T ∞ le_rfl hT

private theorem end_section_of_coord_smoothAt
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
    (T : ASDWeightedGauge.EndSection E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel) ∞
      (fun x => coordinate E q x (T x)) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro hcoordE
  let eH := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q
  have hqH : q ∈ eH.baseSet := mem_baseSet_trivializationAt _ _ q
  have hinv := transitionInverse_smoothAt E H q q q (frameSet_self E q) hqH
  rw [Bundle.contMDiffAt_section (IB := 𝓡 4) (E := ASDWeightedGauge.EndFiber E) q]
  apply (hinv.clm_apply hcoordE).congr_of_eventuallyEq
  filter_upwards [eH.open_baseSet.mem_nhds hqH] with x hx
  have h1 := transitionInverse_apply E H q q x hx (coordinate E q x (T x))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h1
  exact (eH.continuousLinearMapAt_apply_of_mem (R := ℝ) hx (T x)).symm.trans h1.symm

end EndBridge

open private smoothOriginalSection_surjective_at coordinate
  from KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
open private adjointCoordinates
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private def adjointToEndTensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {p : ℕ}
    (T : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  exact (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL.compContinuousMultilinearMap (T q)

private theorem adjointSection_contMDiffAt_iff_endSection
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (H : ASDWeightedGauge.EndGeometry E) (T : ASDAdjoint.Section E)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q ↔
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, (T x).val⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let incM : ASDAdjoint.AdjointModel →L[ℝ] ASDWeightedGauge.EndModel :=
    (ASDAdjoint.adjointSubmodule SU2Model).subtypeL
  let projM : ASDWeightedGauge.EndModel →L[ℝ] ASDAdjoint.AdjointModel :=
    (ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto
  constructor
  · intro hT
    have hcoordA := adj_coord_of_section_smoothAt E J T q hT
    have hcoordE : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel) ∞
        (fun x => coordinate E q x (T x).val) q :=
      incM.contMDiff.contMDiffAt.comp q hcoordA
    exact end_section_of_coord_smoothAt E H (fun x => (T x).val) q hcoordE
  · intro hT
    have hcoordE := end_coord_of_section_smoothAt E H (fun x => (T x).val) q hT
    have hcoordA : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
        (fun x => adjointCoordinates E q x (T x)) q := by
      have hp := projM.contMDiff.contMDiffAt.comp q hcoordE
      apply hp.congr_of_eventuallyEq
      filter_upwards with x
      exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (adjointCoordinates E q x (T x))).symm
    exact adj_section_of_coord_smoothAt E J T q hcoordA

private theorem smoothTensor_adjoint_iff_end
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (H : ASDWeightedGauge.EndGeometry E) {p : ℕ}
    (T : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ↔
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (adjointToEndTensor E T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  rw [AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T,
    EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H (adjointToEndTensor E T)]
  constructor
  · intro h U hU Y hY q hq
    exact (((adjointSection_contMDiffAt_iff_endSection E J H (fun x => T x (fun i => Y i x)) q).mp
      ((h U hU Y hY q hq).contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt)
  · intro h U hU Y hY q hq
    exact (((adjointSection_contMDiffAt_iff_endSection E J H (fun x => T x (fun i => Y i x)) q).mpr
      ((h U hU Y hY q hq).contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt)

private theorem adjoint_end_nativeDerivative_eq
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (H : ASDWeightedGauge.EndGeometry E) (Aref : E.NativeConnection)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
    (DE : ASDWeightedGauge.NativeEndConnection E H Aref)
    (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    (Dref.val T q v).val = DE.val (fun x => (T x).val) q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  have hTE : ASDWeightedGauge.SmoothEndSection E H (fun x => (T x).val) :=
    fun x => (adjointSection_contMDiffAt_iff_endSection E J H T x).mp (hT x)
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  ext w
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q w
  rw [← hsq]
  have h1 := Dref.property.2 T s hT hs q v
  have h2 := DE.property.2 (fun x => (T x).val) s hTE hs q v
  exact h1.trans h2.symm

private theorem endFirstTensor_adjointToEndTensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (H : ASDWeightedGauge.EndGeometry E) (g : ASDGeometry.Metric G)
    (Aref : E.NativeConnection)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
    (DE : ASDWeightedGauge.NativeEndConnection E H Aref) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hTE : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (adjointToEndTensor E T)),
    (fun q => EndHigherCovariantJets.endFirstTensor E H g DE.val (adjointToEndTensor E T) hTE q) =
      adjointToEndTensor E (fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T hT hTE
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  choose X hX hXq using fun i => original_global_smooth_vector_field_with_value q (v i)
  have hmd (i : Fin (p + 1)) := ((hX i) q).mdifferentiableAt (by simp)
  have h1 := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g DE.val
    (adjointToEndTensor E T) hTE q X hmd
  have h2 := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g Dref.val
    T hT q X hmd
  simp_rw [hXq] at h1 h2
  change EndHigherCovariantJets.endFirstTensor E H g DE.val (adjointToEndTensor E T) hTE q v =
    (AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q v).val
  rw [← h1, ← h2]
  let σ : ASDAdjoint.Section E := fun x => T x (fun i => X i.succ x)
  have hσ : ASDAdjoint.SmoothSection E J σ :=
    contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT univ
      isOpen_univ (fun i => X i.succ) (fun i => (hX i.succ).contMDiffOn))
  have hD := adjoint_end_nativeDerivative_eq E J H Aref Dref DE σ hσ q (X 0 q)
  simp only [CovariantSobolev.covariantStep]
  change DE.val (fun x => (σ x).val) q (X 0 q) - _ = (Dref.val σ q (X 0 q) - _).val
  rw [← hD]
  change (Dref.val σ q (X 0 q)).val - ∑ i, ((T q _).val) =
    (Dref.val σ q (X 0 q)).val - (∑ i, T q _).val
  congr 1
  exact (AddSubmonoidClass.coe_finsetSum _ _).symm

private theorem adjoint_end_smoothJetTensor_eq
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (H : ASDWeightedGauge.EndGeometry E) (g : ASDGeometry.Metric G)
    (Aref : E.NativeConnection)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
    (DE : ASDWeightedGauge.NativeEndConnection E H Aref) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hTE : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (adjointToEndTensor E T))
      (k : ℕ),
    EndHigherCovariantJets.smoothEndJetTensor E H g Aref DE (adjointToEndTensor E T) hTE k =
      adjointToEndTensor E (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T hT hTE k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [EndHigherCovariantJets.smoothEndJetTensor_succ, AdjointHigherCovariantJets.smoothJetTensor_succ]
    let m := CovariantSobolev.tensorRank p k
    let SmoothEnd := {U : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) m //
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel U}
    let step (U : SmoothEnd) := fun q => EndHigherCovariantJets.endFirstTensor E H g DE.val U.val U.property q
    let JA := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT k
    let hJA := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT k
    let hJE' := (smoothTensor_adjoint_iff_end E J H JA).mp hJA
    let U₁ : SmoothEnd := ⟨EndHigherCovariantJets.smoothEndJetTensor E H g Aref DE (adjointToEndTensor E T) hTE k,
      EndHigherCovariantJets.smoothEndJetTensor_smooth E H g Aref DE (adjointToEndTensor E T) hTE k⟩
    let U₂ : SmoothEnd := ⟨adjointToEndTensor E JA, hJE'⟩
    have he : U₁ = U₂ := Subtype.ext ih
    exact (congrArg step he).trans (endFirstTensor_adjointToEndTensor E J H g Aref Dref DE JA hJA hJE')

private theorem adjoint_end_weightedJet_norm_eq
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (H : ASDWeightedGauge.EndGeometry E) (g : ASDGeometry.Metric G)
    (Aref : E.NativeConnection)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
    (DE : ASDWeightedGauge.NativeEndConnection E H Aref) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (k : ℕ) (q : ASDGeometry.Complement G),
    ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) T k q‖ =
    ‖CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (adjointToEndTensor E T) k q‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T hT k q
  have hTE := (smoothTensor_adjoint_iff_end E J H T).mp hT
  have hA := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T k q
    (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT k q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT k q).symm
  have hE := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDWeightedGauge.EndModel g DE.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
    (adjointToEndTensor E T) k q
    (EndHigherCovariantJets.smoothEndJetTensor E H g Aref DE (adjointToEndTensor E T) hTE k q)
    (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g Aref DE (adjointToEndTensor E T) hTE k q).symm
  simp only [one_smul] at hA hE
  rw [hA, hE, adjoint_end_smoothJetTensor_eq E J H g Aref Dref DE T hT hTE k]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let bE := CFCMetricReadout.originalMetricONB g q
  rw [CFCMetricReadout.originalTensorReadout_norm_sq ASDAdjoint.AdjointModel g q
      ASDDomains.coefficientBasis bE _,
    CFCMetricReadout.originalTensorReadout_norm_sq ASDWeightedGauge.EndModel g q
      ASDWeightedGauge.endCoefficientBasis bE _]
  apply Finset.sum_congr rfl
  intro a _
  congr 1

end FrameSmoothBridge

open private conjugate_mem conjugateLinearEquiv conjugate_norm
  from KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

open private originalDeckUnitaryAction_hasLiteralEquivalence
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

open private originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  splits splitNil pack pack_zero rank_normal split_packed leftDirections rightDirections
  parts list_splits list_get_eval
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

open private end_model_adjoint model_unitary_apply_adjoint
  smooth_gauge_inverse smooth_gauge_inverse_orbifold
  endModelProduct end_block_slot end_block_product end_block_product_apply
  preferred_end_coefficient_product CFCBlock CFCWord CFCFiber endRank
  actual_end_tensor_subtracts_smoothly same_original_scalar_regional_windows_glue
  original_scalar_compact_chart_estimate actual_native_end_tensor_regional_sobolev
  bounded_factor_l2 bounded_factor_read bounded_factor_bound bounded_factor_tendsto
  same_four_bilinear_limit finite_list_lp_sum_ae finite_list_lp_sum_tendsto
  original_smooth_end_tensor_star end_star_slots frobenius_star
  gauge_point_inverse_continuous actual_same_core_has_native_slot_limits
  EndReadoutSequence MeasuredEndSlotConvergence BoundedEndZeroConvergence
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

open private extend_core_point_read originalTensorReadout_bijective
  pointTensorOfReadout readout_pointTensor pointTensor_readout
  from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

/-! ## Section 2: Pointwise unitary conjugation and orbifold smoothness -/

section PointwiseConjugation

private def gaugeUnitaryEquiv
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (u : ASDWeightedGauge.ContinuousGauge E)
    (q : ASDGeometry.Complement G) : E.Fiber q ≃ₗᵢ[ℂ] E.Fiber q where
  toLinearEquiv := (u.map q).toLinearEquiv
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    exact congrArg (fun z : ℂ => RCLike.re z) (u.hermitian q v v)

private def conjAdjointFiber
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (u : ASDWeightedGauge.ContinuousGauge E)
    (q : ASDGeometry.Complement G) : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.Fiber E q where
  toLinearEquiv := conjugateLinearEquiv (gaugeUnitaryEquiv E u q)
  norm_map' := conjugate_norm (gaugeUnitaryEquiv E u q)

private theorem conjAdjointFiber_toEnd
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (u : ASDWeightedGauge.ContinuousGauge E)
    (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q) (t : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (conjAdjointFiber E u q T) t =
      u.map q (ASDAdjoint.AdjointFiber.toEnd _ T ((u.map q).symm t)) := rfl

private def conjAdjointTensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (u : ASDWeightedGauge.ContinuousGauge E)
    (a : ASDAdjoint.CovariantTensor E 1) : ASDAdjoint.CovariantTensor E 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  exact (conjAdjointFiber E u q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap (a q)

private theorem model_unitary_conj_mem (A : ASDAdjoint.EndModel)
    (hA : ∀ v w : SU2Model, inner ℂ (A v) (A w) = inner ℂ v w)
    (T : ASDAdjoint.AdjointModel) :
    (show ASDWeightedGauge.EndModel from A.comp ((ASDAdjoint.AdjointFiber.toEnd _ T).comp A.adjoint)) ∈
      ASDAdjoint.adjointSubmodule SU2Model := by
  obtain ⟨hLeft, hRight⟩ := model_unitary_apply_adjoint A hA
  let U : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
    { toFun := A
      invFun := A.adjoint
      left_inv := hLeft
      right_inv := hRight
      map_add' := map_add A
      map_smul' := map_smul A
      norm_map' := fun v => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
        exact congrArg (fun z : ℂ => RCLike.re z) (hA v v) }
  have hEq : U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd _ T) =
      A.comp ((ASDAdjoint.AdjointFiber.toEnd _ T).comp A.adjoint) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [← hEq]
  exact conjugate_mem U T

private def modelAdjointProjection : ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.AdjointModel :=
  (ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto.comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ)

private theorem modelAdjointProjection_of_mem (A : ASDAdjoint.EndModel)
    (hA : (show ASDWeightedGauge.EndModel from A) ∈ ASDAdjoint.adjointSubmodule SU2Model) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model (modelAdjointProjection A) = A := by
  let a : ASDAdjoint.AdjointModel := ⟨A, hA⟩
  exact congrArg (ASDAdjoint.AdjointFiber.toEnd SU2Model)
    ((ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto_mem_subspace_eq_self a)

private theorem conjAdjointTensor_orbifold
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {ν : ℕ} {omega : ℝ} (E : FramedSU2Bundle.{u} disk G)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (u : ASDConfiguration.SmoothGauge E)
    (hu : ASDWeightedGauge.OrbifoldSmoothGauge E atlas u)
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : ASDAdjoint.OrbifoldSmoothTensor E atlas 1 a) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas 1
      (conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u) a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  let C := atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  obtain ⟨f, hf, hfp, hfu, hfe⟩ := hu s
  obtain ⟨g, hg, hgp, hge⟩ := ha s
  let toE : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.EndModel :=
    ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let B4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let curry1 := continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel
  let g1 : Model 4 → (Model 4 →L[ℝ] ASDAdjoint.AdjointModel) := fun z => curry1 (g z)
  let term1 (i : Fin 4) (z : Model 4) : Model 4 →L[ℝ] ASDAdjoint.AdjointModel :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).smulRight
      (modelAdjointProjection (f z * toE (g1 z (B4 i)) * end_model_adjoint (f z)))
  let H1 : Model 4 → (Model 4 →L[ℝ] ASDAdjoint.AdjointModel) := fun z => ∑ i : Fin 4, term1 i z
  let h : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel :=
    fun z => curry1.symm (H1 z)
  have hh : ContDiffOn ℝ ∞ h U := by
    have hg1 : ContDiffOn ℝ ∞ g1 U :=
      curry1.toContinuousLinearEquiv.contDiff.comp_contDiffOn hg
    have hfAdj : ContDiffOn ℝ ∞ (fun z => end_model_adjoint (f z)) U :=
      end_model_adjoint.contDiff.comp_contDiffOn hf
    have hH1 : ContDiffOn ℝ ∞ H1 U := by
      apply ContDiffOn.sum
      intro i _
      have hgi : ContDiffOn ℝ ∞ (fun z => toE (g1 z (B4 i))) U :=
        toE.contDiff.comp_contDiffOn (hg1.clm_apply contDiffOn_const)
      have hprod : ContDiffOn ℝ ∞ (fun z => f z * toE (g1 z (B4 i)) * end_model_adjoint (f z)) U :=
        (hf.mul hgi).mul hfAdj
      have hst : ContDiffOn ℝ ∞ (fun z => modelAdjointProjection (f z * toE (g1 z (B4 i)) * end_model_adjoint (f z))) U :=
        modelAdjointProjection.contDiff.comp_contDiffOn hprod
      exact ((ContinuousLinearMap.smulRightL ℝ (Model 4) ASDAdjoint.AdjointModel)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i)).contDiff.comp_contDiffOn hst
    exact curry1.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hH1
  have hval (z : Model 4) (hz : z ∈ U) (v : Fin 1 → Model 4) :
      ASDAdjoint.AdjointFiber.toEnd _ (h z v) =
        (f z).comp ((ASDAdjoint.AdjointFiber.toEnd _ (g z v)).comp (f z).adjoint) := by
    have hv_sum : v 0 = ∑ i : Fin 4, (v 0).ofLp i • B4 i := by
      simpa only [B4, EuclideanSpace.basisFun_repr] using (B4.sum_repr (v 0)).symm
    have hgz : g z v = ∑ i : Fin 4, (v 0).ofLp i • g1 z (B4 i) := by
      have hv0 : v = fun _ => v 0 := funext fun j => congrArg v (Subsingleton.elim j 0)
      calc
        g z v = g1 z (v 0) := by rw [hv0]; rfl
        _ = g1 z (∑ i : Fin 4, (v 0).ofLp i • B4 i) := congrArg (g1 z) hv_sum
        _ = ∑ i : Fin 4, (v 0).ofLp i • g1 z (B4 i) := by simp only [map_sum, map_smul]
    have hh_eq : h z v = modelAdjointProjection (f z * toE (g z v) * end_model_adjoint (f z)) := by
      have hv1 : h z v = H1 z (v 0) := rfl
      rw [hv1]
      change (∑ i : Fin 4, term1 i z) (v 0) = _
      rw [sum_apply, hgz, map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hT1 : term1 i z (v 0) = (v 0).ofLp i •
          modelAdjointProjection (f z * toE (g1 z (B4 i)) * end_model_adjoint (f z)) := rfl
      rw [hT1, map_smul]
      have hsm : f z * ((v 0).ofLp i • toE (g1 z (B4 i))) * end_model_adjoint (f z) =
          (v 0).ofLp i • (f z * toE (g1 z (B4 i)) * end_model_adjoint (f z)) := by
        apply ContinuousLinearMap.ext
        intro x
        change f z ((v 0).ofLp i • toE (g1 z (B4 i)) ((f z).adjoint x)) =
          (v 0).ofLp i • f z (toE (g1 z (B4 i)) ((f z).adjoint x))
        rw [← IsScalarTower.algebraMap_smul ℂ ((v 0).ofLp i), map_smul,
          IsScalarTower.algebraMap_smul]
      rw [hsm, map_smul]
    have hMulEq : f z * toE (g z v) * end_model_adjoint (f z) =
        (f z).comp ((ASDAdjoint.AdjointFiber.toEnd _ (g z v)).comp (f z).adjoint) := by
      apply ContinuousLinearMap.ext; intro x; rfl
    rw [hh_eq, hMulEq]
    exact modelAdjointProjection_of_mem _ (model_unitary_conj_mem (f z) (fun x y => (hfu z hz x y).1) (g z v))
  refine ⟨h, hh, ?_, ?_⟩
  · intro z v
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (h z.val v) =
      ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z
        (conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u) a
          (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))))
    rw [hval z.val z.property.1 v, C.frame_conjugation]
    let Uz := C.unitaryFrame z
    let q := ASDAdjoint.coverPoint ν C.chart z
    have hfq (x : SU2Model) : f z.val x = Uz (u.map q (Uz.symm x)) := hfp z x
    obtain ⟨hL, _⟩ := model_unitary_apply_adjoint (f z.val) (fun x y => (hfu z.val z.property.1 x y).1)
    have hfadj (x : SU2Model) : (f z.val).adjoint x = Uz ((u.map q).symm (Uz.symm x)) := by
      let y := Uz ((u.map q).symm (Uz.symm x))
      have hy : f z.val y = x := by
        rw [hfq]
        simp only [y, LinearIsometryEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
      exact (congrArg (f z.val).adjoint hy.symm).trans (hL y)
    have hgq (x : SU2Model) : ASDAdjoint.AdjointFiber.toEnd _ (g z.val v) x =
        Uz (ASDAdjoint.AdjointFiber.toEnd _
          (a q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) (Uz.symm x)) := by
      rw [hgp z v, C.frame_conjugation]
      rfl
    apply ContinuousLinearMap.ext
    intro x
    change f z.val (ASDAdjoint.AdjointFiber.toEnd _ (g z.val v) ((f z.val).adjoint x)) =
      Uz (u.map q (ASDAdjoint.AdjointFiber.toEnd _
        (a q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) ((u.map q).symm (Uz.symm x))))
    rw [hfadj x, hgq, LinearIsometryEquiv.symm_apply_apply, hfq, LinearIsometryEquiv.symm_apply_apply]
  · intro k z hz v
    obtain ⟨d, hd, hd'⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell k
    let z' := ASDAdjoint.deckCoordinates ν k z
    have hkz : z' ∈ U := C.deck_source k z hz
    have hCancel (w : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell (-k)
        (ASDAdjoint.deckUnitaryAction ν C.ell k w) = w := by
      rw [← hd, ← hd', ContinuousLinearEquiv.symm_apply_apply]
    have hCancel' (w : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell k
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) w) = w := by
      rw [← hd, ← hd', ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨_, hR⟩ := model_unitary_apply_adjoint (f z) (fun x y => (hfu z hz x y).1)
    obtain ⟨hL', _⟩ := model_unitary_apply_adjoint (f z') (fun x y => (hfu z' hkz x y).1)
    have hfadj_deck (x : SU2Model) : (f z').adjoint x =
        ASDAdjoint.deckUnitaryAction ν C.ell k ((f z).adjoint (ASDAdjoint.deckUnitaryAction ν C.ell (-k) x)) := by
      let y := ASDAdjoint.deckUnitaryAction ν C.ell k
        ((f z).adjoint (ASDAdjoint.deckUnitaryAction ν C.ell (-k) x))
      have hy : f z' y = x := by
        rw [hfe k z hz y]
        dsimp [y]
        rw [hCancel, hR, hCancel']
      exact (congrArg (f z').adjoint hy.symm).trans (hL' y)
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _
        (h z' (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i))) =
      ASDAdjoint.AdjointFiber.toEnd _ (C.isotropy k (h z v))
    rw [hval z' hkz _, hge k z hz v]
    apply ContinuousLinearMap.ext
    intro x
    change f z' (ASDAdjoint.AdjointFiber.toEnd _ (C.isotropy k (g z v)) ((f z').adjoint x)) =
      ASDAdjoint.AdjointFiber.toEnd _ (C.isotropy k (h z v)) x
    rw [hfadj_deck x, C.isotropy_actual, C.isotropy_actual, hCancel, hfe k z hz, hCancel, hval z hz v]
    rfl

end PointwiseConjugation

/-! ## Section 3: Exact ordered Leibniz slots for general `(p, r)` End-tensor products -/

section GeneralEndProductSlots

private def tensor_left_word (p r : ℕ) {n : ℕ} (s : OrderedSplit n)
    (v : CFCWord (CovariantSobolev.tensorRank (p + r) n)) :
    CFCWord (CovariantSobolev.tensorRank p (OrderedSplit.left s)) :=
  let sp := split_packed p r n v
  pack p (OrderedSplit.left s) (leftDirections s sp.choose) sp.choose_spec.choose

private def tensor_right_word (p r : ℕ) {n : ℕ} (s : OrderedSplit n)
    (v : CFCWord (CovariantSobolev.tensorRank (p + r) n)) :
    CFCWord (CovariantSobolev.tensorRank r (OrderedSplit.right s)) :=
  let sp := split_packed p r n v
  pack r (OrderedSplit.right s) (rightDirections s sp.choose) sp.choose_spec.choose_spec.choose

private theorem append_map_gen {X Y : Type*} (f : X → Y) {p r : ℕ}
    (u : Fin p → X) (w : Fin r → X) :
    Fin.append (f ∘ u) (f ∘ w) = f ∘ Fin.append u w := by
  funext k
  change Fin.append (f ∘ u) (f ∘ w) k = f (Fin.append u w k)
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

private theorem pack_map_gen {X Y : Type*} (f : X → Y) (p n : ℕ)
    (d : Fin n → X) (u : Fin p → X) :
    pack p n (f ∘ d) (f ∘ u) = f ∘ pack p n d u := by
  funext i
  exact congrFun (append_map_gen f d u) (Fin.cast (rank_normal p n) i)

private def end_tensor_read_product (p r : ℕ) {n : ℕ} (d : ℕ)
    (B : CFCFiber d →L[ℝ] CFCFiber d →L[ℝ] CFCFiber d) (s : OrderedSplit n) :
    CFCBlock d (CovariantSobolev.tensorRank p (OrderedSplit.left s)) →L[ℝ]
      CFCBlock d (CovariantSobolev.tensorRank r (OrderedSplit.right s)) →L[ℝ]
      CFCBlock d (CovariantSobolev.tensorRank (p + r) n) :=
  end_block_product d _ _ _ B (tensor_left_word p r s) (tensor_right_word p r s)

private theorem smooth_end_product_has_actual_ordered_slots :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let g := S.metricData.metric;
  let D := S.nativeEnd;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let d := ASDWeightedGauge.endCoefficientDimension;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  let R := fun {p : ℕ} (T : Tensor p) (j : ℕ) =>
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T j;
  ∀ (p r : ℕ) (a : Tensor p) (c : Tensor r),
    CovariantSobolev.SmoothTensor F a → CovariantSobolev.SmoothTensor F c →
    ∃ w : Tensor (p + r),
      CovariantSobolev.SmoothTensor F w ∧
      (∀ (q : P) (u : Fin p → TangentSpace (𝓡 4) q) (v : Fin r → TangentSpace (𝓡 4) q),
        w q (Fin.append u v) = originalEndMultiplication (E.Fiber q) (a q u) (c q v)) ∧
      ∀ (j : ℕ) (q : P), R w j q =
        ((splits j).map fun s =>
          end_tensor_read_product p r d (endModelProduct d b) s
            (R a (OrderedSplit.left s) q) (R c (OrderedSplit.right s) q)).sum := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E g D H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V b d Tensor R p r a c ha hc
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry F (V := V) q b
  let B := endModelProduct d b
  let Tan := TangentSpace (𝓡 4) (M := P)
  let atJet {m : ℕ} (T : Tensor m) (j : ℕ) (q : P) := CovariantSobolev.jetAt F g D.val T j q
  let Z (q : P) := CovariantSobolev.metricFrame g q
  let M (q : P) := originalEndMultiplication (E.Fiber q)
  obtain ⟨w, hw, hFormula⟩ := originalNativeEndTensorProduct_allOrderedJets S p r a c ha hc
  have hOrder (q : P) (j : ℕ) (dr : Fin j → Tan q) (u : Fin p → Tan q) (v : Fin r → Tan q) :
      atJet w j q (pack (p + r) j dr (Fin.append u v)) =
      ((splits j).map fun s =>
        M q (atJet a (OrderedSplit.left s) q (pack p _ (leftDirections s dr) u))
          (atJet c (OrderedSplit.right s) q (pack r _ (rightDirections s dr) v))).sum := by
    have h := hFormula q j dr u v
    rw [← list_splits j dr, List.map_map] at h
    refine h.trans (congrArg List.sum ?_)
    apply List.map_congr_left
    intro s _
    exact congrArg₂ (fun (x y : V q) => M q x y)
      (list_get_eval (atJet a · q) (leftDirections s dr) u)
      (list_get_eval (atJet c · q) (rightDirections s dr) v)
  refine ⟨w, hw, ?_, ?_⟩
  · intro q u v
    have hz := hOrder q 0 Fin.elim0 u v
    change atJet w 0 q (pack (p + r) 0 Fin.elim0 (Fin.append u v)) =
      M q (atJet a 0 q (pack p 0 (leftDirections splitNil Fin.elim0) u))
        (atJet c 0 q (pack r 0 (rightDirections splitNil Fin.elim0) v)) + 0 at hz
    simp only [pack_zero, add_zero] at hz
    change w q (fun l => FiberBundle.extend (Model 4) (Fin.append u v l) q) =
      M q (a q (fun l => FiberBundle.extend (Model 4) (u l) q))
        (c q (fun l => FiberBundle.extend (Model 4) (v l) q)) at hz
    simp only [FiberBundle.extend_apply_self] at hz
    exact hz
  · intro j q
    apply PiLp.ext
    intro i
    let v₀ : CFCWord (CovariantSobolev.tensorRank (p + r) j) := i.1
    let sp := split_packed p r j v₀
    let dd := sp.choose
    let uL := sp.choose_spec.choose
    let uR := sp.choose_spec.choose_spec.choose
    have hv₀ : pack (p + r) j dd (Fin.append uL uR) = v₀ :=
      sp.choose_spec.choose_spec.choose_spec
    have hArg : pack (p + r) j (Z q ∘ dd) (Fin.append (Z q ∘ uL) (Z q ∘ uR)) = Z q ∘ v₀ := by
      rw [append_map_gen, pack_map_gen, hv₀]
    have hEqs := hOrder q j (Z q ∘ dd) (Z q ∘ uL) (Z q ∘ uR)
    rw [hArg] at hEqs
    have hSlot {m : ℕ} (T : Tensor m) (n : ℕ) (ζ : CFCWord (CovariantSobolev.tensorRank m n)) :
        end_block_slot d (CovariantSobolev.tensorRank m n) ζ (R T n q) =
          CF q (atJet T n q (Z q ∘ ζ)) := by
      apply PiLp.ext
      intro l
      simp only [R, CovariantSobolev.weightedJet, one_mul]
      rfl
    have hCFC := preferred_end_coefficient_product S q
    let coord : V q →L[ℝ] ℝ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i.2).comp (CF q).toContinuousLinearMap
    change (R w j q) i = _
    have hAt : (R w j q) i = coord (atJet w j q (Z q ∘ v₀)) := by
      simp only [R, CovariantSobolev.weightedJet, one_mul]
      rfl
    rw [hAt, hEqs, map_list_sum, List.map_map]
    let proj := PiLp.proj (𝕜 := ℝ) 2
      (fun _ : (CFCWord (CovariantSobolev.tensorRank (p + r) j) × Fin d) => ℝ) i
    change _ = proj (((splits j).map (fun s => end_tensor_read_product p r d B s
      (R a (OrderedSplit.left s) q) (R c (OrderedSplit.right s) q))).sum)
    rw [map_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, end_tensor_read_product]
    have hLeft : pack p (OrderedSplit.left s) (leftDirections s (Z q ∘ dd)) (Z q ∘ uL) =
        Z q ∘ tensor_left_word p r s v₀ := by
      change pack p (OrderedSplit.left s) (Z q ∘ leftDirections s dd) (Z q ∘ uL) = _
      exact pack_map_gen (Z q) p (OrderedSplit.left s) (leftDirections s dd) uL
    have hRight : pack r (OrderedSplit.right s) (rightDirections s (Z q ∘ dd)) (Z q ∘ uR) =
        Z q ∘ tensor_right_word p r s v₀ := by
      change pack r (OrderedSplit.right s) (Z q ∘ rightDirections s dd) (Z q ∘ uR) = _
      exact pack_map_gen (Z q) r (OrderedSplit.right s) (rightDirections s dd) uR
    rw [hLeft, hRight]
    let x := atJet a (OrderedSplit.left s) q (Z q ∘ tensor_left_word p r s v₀)
    let y := atJet c (OrderedSplit.right s) q (Z q ∘ tensor_right_word p r s v₀)
    change (CF q (M q x y)).ofLp i.2 =
      ((end_block_product d _ _ _ B (tensor_left_word p r s) (tensor_right_word p r s)
        (R a (OrderedSplit.left s) q) (R c (OrderedSplit.right s) q)).ofLp i)
    rw [end_block_product_apply, hSlot, hSlot]
    exact congrArg (fun u : CFCFiber d => u i.2) (hCFC x y)

end GeneralEndProductSlots

/-! ## Section 4A: End Sobolev L⁴ bounds, general `(p, r)` product bounds/limits, and core inverse -/

section EndSobolevAndProducts

private instance lpFourFactLocal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem smoothEndJetTensor_sub
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let H := S.endGeometry
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeEnd
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
    let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
      CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k
    ∀ (p : ℕ) (T U : Tensor p) (hT : CovariantSobolev.SmoothTensor F T)
      (hU : CovariantSobolev.SmoothTensor F U),
    ∃ hSub : CovariantSobolev.SmoothTensor F (T - U),
      ∀ (k : ℕ),
        EndHigherCovariantJets.smoothEndJetTensor E H g A D (T - U) hSub k =
          EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k -
            EndHigherCovariantJets.smoothEndJetTensor E H g A D U hU k ∧
        RE (T - U) k = RE T k - RE U k := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let b := ASDWeightedGauge.endCoefficientBasis
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let read {m : ℕ} (W : Tensor m) (q : P) :=
    CFCMetricReadout.originalTensorReadout F g q b (W q)
  have hRead {p : ℕ} (W : Tensor p) (hW : CovariantSobolev.SmoothTensor F W) (k : ℕ) :
      read (EndHigherCovariantJets.smoothEndJetTensor E H g A D W hW k) =
        CovariantSobolev.weightedJet F g D.val b (fun _ => 1) W k := by
    funext q
    apply PiLp.ext
    intro i
    have he := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D W hW k q)
      (fun a => CovariantSobolev.metricFrame g q (i.1 a))
    change CovariantSobolev.metricFiberCoefficient F b q
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D W hW k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F b q
        (CovariantSobolev.jetAt F g D.val W k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2
    rw [he, one_mul]
  have hLin {m : ℕ} (X Y : Tensor m) : read (X - Y) = read X - read Y := by
    funext q
    exact map_sub (CFCMetricReadout.originalTensorReadout (V := V) (p := m) F g q b) (X q) (Y q)
  intro p T U hT hU
  obtain ⟨hSub, _⟩ := actual_end_tensor_subtracts_smoothly S p T U hT hU
  refine ⟨hSub, ?_⟩
  have hJet (k : ℕ) :
      EndHigherCovariantJets.smoothEndJetTensor E H g A D (T - U) hSub k =
        EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k -
          EndHigherCovariantJets.smoothEndJetTensor E H g A D U hU k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [EndHigherCovariantJets.smoothEndJetTensor_succ,
          EndHigherCovariantJets.smoothEndJetTensor_succ,
          EndHigherCovariantJets.smoothEndJetTensor_succ]
      let m := CovariantSobolev.tensorRank p k
      let JT := EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k
      let JU := EndHigherCovariantJets.smoothEndJetTensor E H g A D U hU k
      let hJT := EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT k
      let hJU := EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D U hU k
      obtain ⟨hD, hFirst⟩ := actual_end_tensor_subtracts_smoothly S m JT JU hJT hJU
      let SmoothSub := {W : Tensor m // CovariantSobolev.SmoothTensor F W}
      let step (W : SmoothSub) := EndHigherCovariantJets.endFirstTensor E H g D.val W.val W.property
      let W₁ : SmoothSub := ⟨EndHigherCovariantJets.smoothEndJetTensor E H g A D (T - U) hSub k,
        EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D (T - U) hSub k⟩
      let W₂ : SmoothSub := ⟨JT - JU, hD⟩
      exact (congrArg step (Subtype.ext ih : W₁ = W₂)).trans hFirst
  intro k
  refine ⟨hJet k, ?_⟩
  rw [← hRead (T - U) hSub k, ← hRead T hT k, ← hRead U hU k, hJet k, hLin]

private theorem end_tensor_sobolev_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let H := S.endGeometry
    let g := S.metricData.metric
    let D := S.nativeEnd
    let μ := S.measure
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
    let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
      CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k
    ∃ C_sob : ℝ, 0 < C_sob ∧
      ∀ (p k : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor F T)
        (h0 : MemLp (RE T k) 2 μ) (h1 : MemLp (RE T (k + 1)) 2 μ),
      ∃ h4 : MemLp (RE T k) 4 μ,
        ‖h4.toLp (RE T k)‖ ≤ C_sob * (‖h0.toLp (RE T k)‖ + ‖h1.toLp (RE T (k + 1))‖) := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let μ := S.measure
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let b := ASDWeightedGauge.endCoefficientBasis
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let RE {p : ℕ} (T : Tensor p) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T k
  let read {m : ℕ} (W : Tensor m) (q : P) :=
    CFCMetricReadout.originalTensorReadout F g q b (W q)
  have hRead {p : ℕ} (W : Tensor p) (hW : CovariantSobolev.SmoothTensor F W) (k : ℕ) :
      read (EndHigherCovariantJets.smoothEndJetTensor E H g A D W hW k) = RE W k := by
    funext q
    apply PiLp.ext
    intro i
    have he := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D W hW k q)
      (fun a => CovariantSobolev.metricFrame g q (i.1 a))
    change CovariantSobolev.metricFiberCoefficient F b q
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D W hW k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F b q
        (CovariantSobolev.jetAt F g D.val W k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2
    rw [he, one_mul]
  have hScalar := same_original_scalar_regional_windows_glue S hGeom
    (original_scalar_compact_chart_estimate S hGeom)
  obtain ⟨C, hC, hCpos, hSob⟩ := actual_native_end_tensor_regional_sobolev S hScalar
  refine ⟨C.toReal, ENNReal.toReal_pos hCpos.ne' hC, ?_⟩
  intro p k T hT h0 h1
  let Jk := EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k
  have hJk : CovariantSobolev.SmoothTensor F Jk :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT k
  let first := EndHigherCovariantJets.endFirstTensor E H g D.val Jk hJk
  have hFirstEq : first = EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT (k + 1) :=
    (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D T hT k).symm
  have hFirstRead : read first = RE T (k + 1) :=
    (congrArg (fun W : Tensor (CovariantSobolev.tensorRank p k + 1) => read W) hFirstEq).trans
      (hRead T hT (k + 1))
  have hs := hSob (CovariantSobolev.tensorRank p k) Jk hJk
  change MemLp (read Jk) 2 μ → MemLp (read first) 2 μ →
    eLpNorm (read Jk) 4 μ ≤ C * (eLpNorm (read Jk) 2 μ + eLpNorm (read first) 2 μ) at hs
  rw [hRead T hT k, hFirstRead] at hs
  have hEst := hs h0 h1
  have h4 : MemLp (RE T k) 4 μ :=
    hEst.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨h0.eLpNorm_ne_top, h1.eLpNorm_ne_top⟩)))
  refine ⟨h4, ?_⟩
  have hR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨h0.eLpNorm_ne_top, h1.eLpNorm_ne_top⟩)) hEst
  rw [ENNReal.toReal_mul, ENNReal.toReal_add h0.eLpNorm_ne_top h1.eLpNorm_ne_top] at hR
  simpa only [Lp.norm_toLp] using hR

private theorem end_tensor_L4_tendsto_of_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let H := S.endGeometry
    let g := S.metricData.metric
    let D := S.nativeEnd
    let μ := S.measure
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let d := ASDWeightedGauge.endCoefficientDimension
    let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
    let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
      CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k
    ∀ (p k : ℕ) (T : ℕ → Tensor p) (hT : ∀ n, CovariantSobolev.SmoothTensor F (T n))
      (h0 : ∀ n, MemLp (RE (T n) k) 2 μ) (h1 : ∀ n, MemLp (RE (T n) (k + 1)) 2 μ)
      (V0 : Lp (CFCBlock d (CovariantSobolev.tensorRank p k)) 2 μ)
      (V1 : Lp (CFCBlock d (CovariantSobolev.tensorRank p (k + 1))) 2 μ),
      Tendsto (fun n => (h0 n).toLp (RE (T n) k)) atTop (𝓝 V0) →
      Tendsto (fun n => (h1 n).toLp (RE (T n) (k + 1))) atTop (𝓝 V1) →
      ∃ (w : ℕ → Lp (CFCBlock d (CovariantSobolev.tensorRank p k)) 4 μ)
        (W : Lp (CFCBlock d (CovariantSobolev.tensorRank p k)) 4 μ),
        Tendsto w atTop (𝓝 W) ∧ ∀ n, (w n : P → _) =ᵐ[μ] RE (T n) k := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let D := S.nativeEnd
  let μ := S.measure
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let d := ASDWeightedGauge.endCoefficientDimension
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let RE {p : ℕ} (T : Tensor p) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k
  obtain ⟨C, hC, hSob⟩ := end_tensor_sobolev_L4 S hGeom
  intro p k T hT h0 h1 V0 V1 hLim0 hLim1
  have hFour (n : ℕ) := hSob p k (T n) (hT n) (h0 n) (h1 n)
  let w (n : ℕ) : Lp (CFCBlock d (CovariantSobolev.tensorRank p k)) 4 μ :=
    (hFour n).choose.toLp (RE (T n) k)
  have hw_ae (n : ℕ) : (w n : P → _) =ᵐ[μ] RE (T n) k := (hFour n).choose.coeFn_toLp
  have hDiff (n m : ℕ) :
      ‖w n - w m‖ ≤ C * (‖(h0 n).toLp (RE (T n) k) - (h0 m).toLp (RE (T m) k)‖ +
        ‖(h1 n).toLp (RE (T n) (k + 1)) - (h1 m).toLp (RE (T m) (k + 1))‖) := by
    obtain ⟨hSub, hSubEq⟩ := smoothEndJetTensor_sub S p (T n) (T m) (hT n) (hT m)
    have hREsub (j : ℕ) : RE (T n - T m) j = RE (T n) j - RE (T m) j := (hSubEq j).2
    have h0sub : MemLp (RE (T n - T m) k) 2 μ := by
      rw [hREsub k]
      exact (h0 n).sub (h0 m)
    have h1sub : MemLp (RE (T n - T m) (k + 1)) 2 μ := by
      rw [hREsub (k + 1)]
      exact (h1 n).sub (h1 m)
    obtain ⟨h4sub, hBnd⟩ := hSob p k (T n - T m) hSub h0sub h1sub
    have hEqW : w n - w m = h4sub.toLp (RE (T n - T m) k) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (w n) (w m), hw_ae n, hw_ae m, h4sub.coeFn_toLp]
        with q hq hn hm hs
      change (w n - w m) q = h4sub.toLp (RE (T n - T m) k) q
      rw [hq, Pi.sub_apply, hn, hm, hs]
      exact (congrFun (hREsub k) q).symm
    have hEq0 : (h0 n).toLp (RE (T n) k) - (h0 m).toLp (RE (T m) k) =
        h0sub.toLp (RE (T n - T m) k) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((h0 n).toLp _) ((h0 m).toLp _),
        (h0 n).coeFn_toLp, (h0 m).coeFn_toLp, h0sub.coeFn_toLp] with q hq hn hm hs
      change ((h0 n).toLp (RE (T n) k) - (h0 m).toLp (RE (T m) k)) q =
        h0sub.toLp (RE (T n - T m) k) q
      rw [hq, Pi.sub_apply, hn, hm, hs]
      exact (congrFun (hREsub k) q).symm
    have hEq1 : (h1 n).toLp (RE (T n) (k + 1)) - (h1 m).toLp (RE (T m) (k + 1)) =
        h1sub.toLp (RE (T n - T m) (k + 1)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((h1 n).toLp _) ((h1 m).toLp _),
        (h1 n).coeFn_toLp, (h1 m).coeFn_toLp, h1sub.coeFn_toLp] with q hq hn hm hs
      change ((h1 n).toLp (RE (T n) (k + 1)) - (h1 m).toLp (RE (T m) (k + 1))) q =
        h1sub.toLp (RE (T n - T m) (k + 1)) q
      rw [hq, Pi.sub_apply, hn, hm, hs]
      exact (congrFun (hREsub (k + 1)) q).symm
    rw [hEqW, hEq0, hEq1]
    exact hBnd
  have hCauchy : CauchySeq w := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hd : 0 < ε / (2 * C) := div_pos hε (mul_pos (by norm_num) hC)
    obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.mp hLim0.cauchySeq (ε / (2 * C)) hd
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hLim1.cauchySeq (ε / (2 * C)) hd
    refine ⟨max N0 N1, fun n hn m hm => ?_⟩
    have ha := hN0 n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have hb := hN1 n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm] at ha hb ⊢
    refine (hDiff n m).trans_lt ?_
    rw [lt_div_iff₀ (mul_pos (by norm_num) hC)] at ha hb
    nlinarith only [hC, ha, hb]
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨w, W, hW, hw_ae⟩

section GenProductBoundsAndConvergence

variable {P : Type*} [MeasurableSpace P] (μ : Measure P) (d : ℕ)

private abbrev GenEndSeq (d p : ℕ) (P : Type*) :=
  ℕ → (k : ℕ) → P → CFCBlock d (CovariantSobolev.tensorRank p k)

private def GenSlotConv (p : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : GenEndSeq d p P) (k : ℕ) : Prop :=
  ∃ (v : ℕ → Lp (CFCBlock d (CovariantSobolev.tensorRank p k)) q μ)
    (V : Lp (CFCBlock d (CovariantSobolev.tensorRank p k)) q μ),
    Tendsto v atTop (𝓝 V) ∧ ∀ n, (v n : P → CFCBlock d (CovariantSobolev.tensorRank p k)) =ᵐ[μ] f n k

private def GenZeroBoundConv (p : ℕ) (f : GenEndSeq d p P) (k : ℕ := 0) : Prop :=
  ∃ (C : ℝ) (U : P → CFCBlock d (CovariantSobolev.tensorRank p k)),
    0 ≤ C ∧ AEStronglyMeasurable U μ ∧
    (∀ n, AEStronglyMeasurable (f n k) μ) ∧
    (∀ᵐ q ∂μ, ‖U q‖ ≤ C) ∧
    (∀ n, ∀ᵐ q ∂μ, ‖f n k q‖ ≤ C) ∧
    (∀ᵐ q ∂μ, Tendsto (fun n => f n k q) atTop (𝓝 (U q)))

private theorem gen_orders_add {n : ℕ} (s : OrderedSplit n) :
    OrderedSplit.left s + OrderedSplit.right s = n := by
  simpa using Fintype.card_congr (OrderedSplit.order s)

private theorem gen_mixed_order_product_convergence
    (p r m j : ℕ) (hj : 0 < j) (hjm : j ≤ m) (s : OrderedSplit j)
    (B : CFCFiber d →L[ℝ] CFCFiber d →L[ℝ] CFCFiber d)
    (f : GenEndSeq d p P) (g : GenEndSeq d r P)
    (hf₀ : GenZeroBoundConv μ d p f)
    (hg₀ : GenZeroBoundConv μ d r g)
    (hf₂ : ∀ k, 0 < k → k ≤ m → GenSlotConv μ d p 2 f k)
    (hg₂ : ∀ k, 0 < k → k ≤ m → GenSlotConv μ d r 2 g k)
    (hf₄ : ∀ k, 0 < k → k < m → GenSlotConv μ d p 4 f k)
    (hg₄ : ∀ k, 0 < k → k < m → GenSlotConv μ d r 4 g k) :
    ∃ (v : ℕ → Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ)
      (V : Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ),
      Tendsto v atTop (𝓝 V) ∧
      ∀ n, (v n : P → CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) =ᵐ[μ]
        fun q => end_tensor_read_product p r d B s
          (f n (OrderedSplit.left s) q) (g n (OrderedSplit.right s) q) := by
  let k := OrderedSplit.left s
  let l := OrderedSplit.right s
  let M := end_tensor_read_product p r d B s
  have hkl : k + l = j := gen_orders_add s
  have hk : k ≤ m := by omega
  have hl : l ≤ m := by omega
  change ∃ (v : ℕ → Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ)
      (V : Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ),
    Tendsto v atTop (𝓝 V) ∧
    ∀ n, (v n : P → CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) =ᵐ[μ]
      fun q => M (f n k q) (g n l q)
  by_cases h0 : k = 0
  · have hzero : GenZeroBoundConv μ d p f k := by rw [h0]; exact hf₀
    obtain ⟨C, U, hC, hU, hf, hUB, hfB, hLim⟩ := hzero
    obtain ⟨v, V, hv, hRead⟩ := hg₂ l (by omega) hl
    refine ⟨fun n => bounded_factor_l2 μ M (f n k) (hf n) C hC (hfB n) (v n),
      bounded_factor_l2 μ M U hU C hC hUB V,
      bounded_factor_tendsto μ M (fun n => f n k) U hf hU C hC hfB hUB hLim v V hv, ?_⟩
    intro n
    filter_upwards [bounded_factor_read μ M (f n k) (hf n) C hC (hfB n) (v n), hRead n]
      with q hq hq'
    simpa only [hq'] using hq
  by_cases h1 : l = 0
  · have hzero : GenZeroBoundConv μ d r g l := by rw [h1]; exact hg₀
    obtain ⟨C, U, hC, hU, hg, hUB, hgB, hLim⟩ := hzero
    obtain ⟨v, V, hv, hRead⟩ := hf₂ k (by omega) hk
    refine ⟨fun n => bounded_factor_l2 μ M.flip (g n l) (hg n) C hC (hgB n) (v n),
      bounded_factor_l2 μ M.flip U hU C hC hUB V,
      bounded_factor_tendsto μ M.flip (fun n => g n l) U hg hU C hC hgB hUB hLim v V hv, ?_⟩
    intro n
    filter_upwards [bounded_factor_read μ M.flip (g n l) (hg n) C hC (hgB n) (v n), hRead n]
      with q hq hq'
    simpa only [hq', ContinuousLinearMap.flip_apply] using hq
  · obtain ⟨v, V, hv, hvRead⟩ := hf₄ k (by omega) (by omega)
    obtain ⟨w, W, hw, hwRead⟩ := hg₄ l (by omega) (by omega)
    obtain ⟨z, Z0, hz, hRead⟩ := same_four_bilinear_limit μ M v V hv w W hw
    refine ⟨z, Z0, hz, ?_⟩
    intro n
    filter_upwards [hRead n, hvRead n, hwRead n] with q hq hf hg
    exact hq.trans (congrArg₂ (fun x y => M x y) hf hg)

private theorem gen_exact_order_product_convergence
    (p r m j : ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (B : CFCFiber d →L[ℝ] CFCFiber d →L[ℝ] CFCFiber d)
    (f : GenEndSeq d p P) (g : GenEndSeq d r P)
    (hf₀ : GenZeroBoundConv μ d p f)
    (hg₀ : GenZeroBoundConv μ d r g)
    (hf₂ : ∀ k, 0 < k → k ≤ m → GenSlotConv μ d p 2 f k)
    (hg₂ : ∀ k, 0 < k → k ≤ m → GenSlotConv μ d r 2 g k)
    (hf₄ : ∀ k, 0 < k → k < m → GenSlotConv μ d p 4 f k)
    (hg₄ : ∀ k, 0 < k → k < m → GenSlotConv μ d r 4 g k) :
    ∃ (v : ℕ → Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ)
      (V : Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ),
      Tendsto v atTop (𝓝 V) ∧
      ∀ n, (v n : P → CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) =ᵐ[μ] fun q =>
        ((splits j).map fun s => end_tensor_read_product p r d B s
          (f n (OrderedSplit.left s) q) (g n (OrderedSplit.right s) q)).sum := by
  choose v V hv hRead using fun s => gen_mixed_order_product_convergence μ d p r m j hj hjm s B f g
    hf₀ hg₀ hf₂ hg₂ hf₄ hg₄
  refine ⟨fun n => ((splits j).map fun s => v s n).sum, ((splits j).map V).sum,
    finite_list_lp_sum_tendsto μ (splits j) v V hv, ?_⟩
  intro n
  have hOn (l : List (OrderedSplit j)) : ∀ᵐ q ∂μ, ∀ s ∈ l, v s n q =
      end_tensor_read_product p r d B s (f n (OrderedSplit.left s) q) (g n (OrderedSplit.right s) q) := by
    induction l with
    | nil => exact Eventually.of_forall (by simp)
    | cons s l ih =>
      filter_upwards [hRead s n, ih] with q hq hAll x hx
      rcases List.mem_cons.mp hx with hxs | hxl
      · subst x; exact hq
      · exact hAll x hxl
  filter_upwards [finite_list_lp_sum_ae μ (splits j) (fun s => v s n), hOn (splits j)] with q hq hAll
  refine hq.trans (congrArg List.sum ?_)
  exact List.map_congr_left hAll

private theorem gen_single_split_l2_bound
    (p r m j : ℕ) (hpr : p = 0 ∨ r = 0) (hjm : j ≤ m) (s : OrderedSplit j)
    (B : CFCFiber d →L[ℝ] CFCFiber d →L[ℝ] CFCFiber d)
    (f : (k : ℕ) → P → CFCBlock d (CovariantSobolev.tensorRank p k))
    (g : (k : ℕ) → P → CFCBlock d (CovariantSobolev.tensorRank r k))
    (Cf0 Cg0 Nf2 Ng2 Nf4 Ng4 : ℝ)
    (hCf0 : 0 ≤ Cf0) (hCg0 : 0 ≤ Cg0) (hNf2 : 0 ≤ Nf2) (hNg2 : 0 ≤ Ng2)
    (hNf4 : 0 ≤ Nf4) (hNg4 : 0 ≤ Ng4)
    (hf0 : AEStronglyMeasurable (f 0) μ ∧ ∀ᵐ q ∂μ, ‖f 0 q‖ ≤ Cf0)
    (hg0 : AEStronglyMeasurable (g 0) μ ∧ ∀ᵐ q ∂μ, ‖g 0 q‖ ≤ Cg0)
    (hf2 : ∀ k, (0 < k ∨ r = 0) → k ≤ m → ∃ h : MemLp (f k) 2 μ, ‖h.toLp (f k)‖ ≤ Nf2)
    (hg2 : ∀ l, (0 < l ∨ p = 0) → l ≤ m → ∃ h : MemLp (g l) 2 μ, ‖h.toLp (g l)‖ ≤ Ng2)
    (hf4 : ∀ k, 0 < k → k < m → ∃ h : MemLp (f k) 4 μ, ‖h.toLp (f k)‖ ≤ Nf4)
    (hg4 : ∀ l, 0 < l → l < m → ∃ h : MemLp (g l) 4 μ, ‖h.toLp (g l)‖ ≤ Ng4) :
    ∃ v : Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ,
      (v : P → CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) =ᵐ[μ]
        (fun q => end_tensor_read_product p r d B s
          (f (OrderedSplit.left s) q) (g (OrderedSplit.right s) q)) ∧
      ‖v‖ ≤ ‖end_tensor_read_product p r d B s‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) := by
  let k := OrderedSplit.left s
  let l := OrderedSplit.right s
  let M := end_tensor_read_product p r d B s
  have hkl : k + l = j := gen_orders_add s
  have hk : k ≤ m := by omega
  have hl : l ≤ m := by omega
  have hterm_nonneg : 0 ≤ Cg0 * Nf2 ∧ 0 ≤ Cf0 * Ng2 ∧ 0 ≤ Nf4 * Ng4 :=
    ⟨mul_nonneg hCg0 hNf2, mul_nonneg hCf0 hNg2, mul_nonneg hNf4 hNg4⟩
  change ∃ v : Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ,
    (v : P → _) =ᵐ[μ] (fun q => M (f k q) (g l q)) ∧
    ‖v‖ ≤ ‖M‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4)
  have hMnn : 0 ≤ ‖M‖ := norm_nonneg M
  have hf0_at : ∀ k0, k0 = 0 → AEStronglyMeasurable (f k0) μ ∧ ∀ᵐ q ∂μ, ‖f k0 q‖ ≤ Cf0 :=
    fun _ h => h ▸ hf0
  have hg0_at : ∀ l0, l0 = 0 → AEStronglyMeasurable (g l0) μ ∧ ∀ᵐ q ∂μ, ‖g l0 q‖ ≤ Cg0 :=
    fun _ h => h ▸ hg0
  by_cases h0 : k = 0
  · obtain ⟨hf0m, hf0b⟩ := hf0_at k h0
    by_cases h1 : l = 0
    · obtain ⟨hg0m, hg0b⟩ := hg0_at l h1
      rcases hpr with hp | hr
      · obtain ⟨hg, hgb⟩ := hg2 l (Or.inr hp) hl
        let op := bounded_factor_l2 μ M (f k) hf0m Cf0 hCf0 hf0b
        refine ⟨op (hg.toLp (g l)), ?_, ?_⟩
        · filter_upwards [bounded_factor_read μ M (f k) hf0m Cf0 hCf0 hf0b (hg.toLp (g l)),
            hg.coeFn_toLp] with q hq hgq
          exact hq.trans (congrArg (M (f k q)) hgq)
        · calc
            ‖op (hg.toLp (g l))‖ ≤ ‖op‖ * ‖hg.toLp (g l)‖ := op.le_opNorm _
            _ ≤ (‖M‖ * Cf0) * Ng2 := mul_le_mul (bounded_factor_bound μ M _ _ _ _ _) hgb (norm_nonneg _) (mul_nonneg hMnn hCf0)
            _ = ‖M‖ * (Cf0 * Ng2) := by ring
            _ ≤ ‖M‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) :=
              mul_le_mul_of_nonneg_left (by linarith only [hterm_nonneg.1, hterm_nonneg.2.2]) hMnn
      · obtain ⟨hf, hfb⟩ := hf2 k (Or.inr hr) hk
        let op := bounded_factor_l2 μ M.flip (g l) hg0m Cg0 hCg0 hg0b
        refine ⟨op (hf.toLp (f k)), ?_, ?_⟩
        · filter_upwards [bounded_factor_read μ M.flip (g l) hg0m Cg0 hCg0 hg0b (hf.toLp (f k)),
            hf.coeFn_toLp] with q hq hfq
          simpa only [ContinuousLinearMap.flip_apply] using hq.trans (congrArg (M.flip (g l q)) hfq)
        · calc
            ‖op (hf.toLp (f k))‖ ≤ ‖op‖ * ‖hf.toLp (f k)‖ := op.le_opNorm _
            _ ≤ (‖M.flip‖ * Cg0) * Nf2 := mul_le_mul (bounded_factor_bound μ M.flip _ _ _ _ _) hfb (norm_nonneg _) (mul_nonneg (norm_nonneg M.flip) hCg0)
            _ = ‖M‖ * (Cg0 * Nf2) := by rw [ContinuousLinearMap.opNorm_flip]; ring
            _ ≤ ‖M‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) :=
              mul_le_mul_of_nonneg_left (by linarith only [hterm_nonneg.2.1, hterm_nonneg.2.2]) hMnn
    · obtain ⟨hg, hgb⟩ := hg2 l (Or.inl (by omega)) hl
      let op := bounded_factor_l2 μ M (f k) hf0m Cf0 hCf0 hf0b
      refine ⟨op (hg.toLp (g l)), ?_, ?_⟩
      · filter_upwards [bounded_factor_read μ M (f k) hf0m Cf0 hCf0 hf0b (hg.toLp (g l)),
          hg.coeFn_toLp] with q hq hgq
        exact hq.trans (congrArg (M (f k q)) hgq)
      · calc
          ‖op (hg.toLp (g l))‖ ≤ ‖op‖ * ‖hg.toLp (g l)‖ := op.le_opNorm _
          _ ≤ (‖M‖ * Cf0) * Ng2 := mul_le_mul (bounded_factor_bound μ M _ _ _ _ _) hgb (norm_nonneg _) (mul_nonneg hMnn hCf0)
          _ = ‖M‖ * (Cf0 * Ng2) := by ring
          _ ≤ ‖M‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) :=
            mul_le_mul_of_nonneg_left (by linarith only [hterm_nonneg.1, hterm_nonneg.2.2]) hMnn
  · by_cases h1 : l = 0
    · obtain ⟨hg0m, hg0b⟩ := hg0_at l h1
      obtain ⟨hf, hfb⟩ := hf2 k (Or.inl (by omega)) hk
      let op := bounded_factor_l2 μ M.flip (g l) hg0m Cg0 hCg0 hg0b
      refine ⟨op (hf.toLp (f k)), ?_, ?_⟩
      · filter_upwards [bounded_factor_read μ M.flip (g l) hg0m Cg0 hCg0 hg0b (hf.toLp (f k)),
          hf.coeFn_toLp] with q hq hfq
        simpa only [ContinuousLinearMap.flip_apply] using hq.trans (congrArg (M.flip (g l q)) hfq)
      · calc
          ‖op (hf.toLp (f k))‖ ≤ ‖op‖ * ‖hf.toLp (f k)‖ := op.le_opNorm _
          _ ≤ (‖M.flip‖ * Cg0) * Nf2 := mul_le_mul (bounded_factor_bound μ M.flip _ _ _ _ _) hfb (norm_nonneg _) (mul_nonneg (norm_nonneg M.flip) hCg0)
          _ = ‖M‖ * (Cg0 * Nf2) := by rw [ContinuousLinearMap.opNorm_flip]; ring
          _ ≤ ‖M‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) :=
            mul_le_mul_of_nonneg_left (by linarith only [hterm_nonneg.2.1, hterm_nonneg.2.2]) hMnn
    · obtain ⟨hf, hfb⟩ := hf4 k (by omega) (by omega)
      obtain ⟨hg, hgb⟩ := hg4 l (by omega) (by omega)
      letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
        change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ = ((2 : NNReal) : ℝ≥0∞)⁻¹
        rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
        norm_num⟩
      let v := M.holder 2 (hf.toLp (f k)) (hg.toLp (g l))
      refine ⟨v, ?_, ?_⟩
      · filter_upwards [M.coeFn_holder (r := 2) (hf.toLp (f k)) (hg.toLp (g l)),
          hf.coeFn_toLp, hg.coeFn_toLp] with q hq hfq hgq
        exact hq.trans (congrArg₂ (fun x y => M x y) hfq hgq)
      · calc
          ‖v‖ ≤ ‖M‖ * ‖hf.toLp (f k)‖ * ‖hg.toLp (g l)‖ :=
            M.norm_holder_apply_apply_le (r := 2) _ _
          _ ≤ ‖M‖ * Nf4 * Ng4 := by
            have h1' := mul_le_mul_of_nonneg_left hfb hMnn
            exact mul_le_mul h1' hgb (norm_nonneg _) (mul_nonneg hMnn hNf4)
          _ = ‖M‖ * (Nf4 * Ng4) := by ring
          _ ≤ ‖M‖ * (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) :=
            mul_le_mul_of_nonneg_left (by linarith only [hterm_nonneg.1, hterm_nonneg.2.1]) hMnn

private theorem gen_exact_order_product_l2_bound
    (p r m j : ℕ) (hpr : p = 0 ∨ r = 0) (hjm : j ≤ m)
    (B : CFCFiber d →L[ℝ] CFCFiber d →L[ℝ] CFCFiber d)
    (f : (k : ℕ) → P → CFCBlock d (CovariantSobolev.tensorRank p k))
    (g : (k : ℕ) → P → CFCBlock d (CovariantSobolev.tensorRank r k))
    (Cf0 Cg0 Nf2 Ng2 Nf4 Ng4 : ℝ)
    (hCf0 : 0 ≤ Cf0) (hCg0 : 0 ≤ Cg0) (hNf2 : 0 ≤ Nf2) (hNg2 : 0 ≤ Ng2)
    (hNf4 : 0 ≤ Nf4) (hNg4 : 0 ≤ Ng4)
    (hf0 : AEStronglyMeasurable (f 0) μ ∧ ∀ᵐ q ∂μ, ‖f 0 q‖ ≤ Cf0)
    (hg0 : AEStronglyMeasurable (g 0) μ ∧ ∀ᵐ q ∂μ, ‖g 0 q‖ ≤ Cg0)
    (hf2 : ∀ k, (0 < k ∨ r = 0) → k ≤ m → ∃ h : MemLp (f k) 2 μ, ‖h.toLp (f k)‖ ≤ Nf2)
    (hg2 : ∀ l, (0 < l ∨ p = 0) → l ≤ m → ∃ h : MemLp (g l) 2 μ, ‖h.toLp (g l)‖ ≤ Ng2)
    (hf4 : ∀ k, 0 < k → k < m → ∃ h : MemLp (f k) 4 μ, ‖h.toLp (f k)‖ ≤ Nf4)
    (hg4 : ∀ l, 0 < l → l < m → ∃ h : MemLp (g l) 4 μ, ‖h.toLp (g l)‖ ≤ Ng4) :
    let Sfun : P → CFCBlock d (CovariantSobolev.tensorRank (p + r) j) := fun q =>
      ((splits j).map fun s => end_tensor_read_product p r d B s
        (f (OrderedSplit.left s) q) (g (OrderedSplit.right s) q)).sum
    ∃ hS : MemLp Sfun 2 μ,
      ‖hS.toLp Sfun‖ ≤
        (((splits j).map fun s => ‖end_tensor_read_product p r d B s‖).sum) *
          (Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4) := by
  classical
  dsimp only
  let Sfun : P → CFCBlock d (CovariantSobolev.tensorRank (p + r) j) := fun q =>
    ((splits j).map fun s => end_tensor_read_product p r d B s
      (f (OrderedSplit.left s) q) (g (OrderedSplit.right s) q)).sum
  choose v hv_ae hv_bnd using fun s => gen_single_split_l2_bound μ d p r m j hpr hjm s B f g
    Cf0 Cg0 Nf2 Ng2 Nf4 Ng4 hCf0 hCg0 hNf2 hNg2 hNf4 hNg4 hf0 hg0 hf2 hg2 hf4 hg4
  let vSum : Lp (CFCBlock d (CovariantSobolev.tensorRank (p + r) j)) 2 μ :=
    ((splits j).map v).sum
  have hAe : (vSum : P → _) =ᵐ[μ] Sfun := by
    have hOn (l : List (OrderedSplit j)) : ∀ᵐ q ∂μ, ∀ s ∈ l, v s q =
        end_tensor_read_product p r d B s (f (OrderedSplit.left s) q) (g (OrderedSplit.right s) q) := by
      induction l with
      | nil => exact Eventually.of_forall (by simp)
      | cons s l ih =>
        filter_upwards [hv_ae s, ih] with q hq hAll x hx
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact hq
        · exact hAll x hxl
    filter_upwards [finite_list_lp_sum_ae μ (splits j) v, hOn (splits j)] with q hq hAll
    exact hq.trans (congrArg List.sum (List.map_congr_left hAll))
  have hS : MemLp Sfun 2 μ := (Lp.memLp vSum).ae_eq hAe
  have hEq : hS.toLp Sfun = vSum := Lp.ext (hS.coeFn_toLp.trans hAe.symm)
  refine ⟨hS, ?_⟩
  rw [hEq]
  let K := Cg0 * Nf2 + Cf0 * Ng2 + Nf4 * Ng4
  have hList (l : List (OrderedSplit j)) :
      ‖((l.map v).sum)‖ ≤ ((l.map fun s => ‖end_tensor_read_product p r d B s‖).sum) * K := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hv_bnd s) ih)
  exact hList (splits j)

end GenProductBoundsAndConvergence

private def coreInverse
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let H := S.endGeometry
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeEnd
    let μ := S.measure
    let m := S.order
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m →
      ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let μ := S.measure
  let m := S.order
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let C (j : Fin m) := end_star_slots r (endRank (j.val + 1)) b
  let T (u : ASDConfiguration.SmoothGauge E) :=
    ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  let R (u : ASDConfiguration.SmoothGauge E) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (T u) k
  intro u
  have hInverse : T (smooth_gauge_inverse E u.val) = fun q =>
      (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (T u.val q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
    change (u.val.map q).symm.toContinuousLinearMap = (u.val.map q).toContinuousLinearMap.adjoint
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro a c
    change inner ℂ ((u.val.map q).symm a) c = inner ℂ a (u.val.map q c)
    have h := u.val.hermitian q ((u.val.map q).symm a) c
    change inner ℂ ((u.val.map q) ((u.val.map q).symm a)) ((u.val.map q) c) =
      inner ℂ ((u.val.map q).symm a) c at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hStarPair := original_smooth_end_tensor_star S 0 (T u.val) u.property.2.1
  have hSmooth : CovariantSobolev.SmoothTensor F (T (smooth_gauge_inverse E u.val)) := by
    rw [hInverse]
    exact hStarPair.1
  have hRead (j : Fin m) : R (smooth_gauge_inverse E u.val) (j.val + 1) =
      C j ∘ R u.val (j.val + 1) := by
    funext q
    exact (congrArg (fun X => CovariantSobolev.weightedJet F g D.val b (fun _ => 1) X (j.val + 1) q)
      hInverse).trans (hStarPair.2 (j.val + 1) q)
  exact ⟨smooth_gauge_inverse E u.val,
    smooth_gauge_inverse_orbifold E S.atlas u.val u.property.1,
    hSmooth,
    fun j => by
      change MemLp (R (smooth_gauge_inverse E u.val) (j.val + 1)) 2 μ
      rw [hRead j]
      exact (C j).comp_memLp' (u.property.2.2 j)⟩

private theorem coreInverse_val
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (u : ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeEnd S.order) :
    (coreInverse S u).val = smooth_gauge_inverse S.bundle u.val := rfl

private theorem coreInverse_tendsto
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let H := S.endGeometry
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeEnd
    let μ := S.measure
    let m := S.order
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ A D m
    let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m
    let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m
    Function.Injective gm →
    ∀ (x xInv : S.Gauge),
      gm xInv = ASDWeightedGauge.ContinuousGauge.inverse E (gm x) →
      ∀ (u : ℕ → Core), Tendsto (iCore ∘ u) atTop (𝓝 x.val) →
      Tendsto (fun n => iCore (coreInverse S (u n))) atTop (𝓝 xInv.val) := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let μ := S.measure
  let m := S.order
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let C (j : Fin m) := end_star_slots r (endRank (j.val + 1)) b
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m
  let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m
  let T (u : ASDConfiguration.SmoothGauge E) :=
    ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  let R (u : ASDConfiguration.SmoothGauge E) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (T u) k
  intro hFaith x xInv hInv u hu
  have hJet (a : Core) (j : Fin m) : (σ (coreInverse S a)).ofLp j = (C j).compLp ((σ a).ofLp j) := by
    have hInverse : T (smooth_gauge_inverse E a.val) = fun q =>
        (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (T a.val q) := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro w
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      change (a.val.map q).symm.toContinuousLinearMap = (a.val.map q).toContinuousLinearMap.adjoint
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro v₁ v₂
      change inner ℂ ((a.val.map q).symm v₁) v₂ = inner ℂ v₁ (a.val.map q v₂)
      have h := a.val.hermitian q ((a.val.map q).symm v₁) v₂
      change inner ℂ ((a.val.map q) ((a.val.map q).symm v₁)) ((a.val.map q) v₂) =
        inner ℂ ((a.val.map q).symm v₁) v₂ at h
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.symm
    have hStarPair := original_smooth_end_tensor_star S 0 (T a.val) a.property.2.1
    have hRead : R (smooth_gauge_inverse E a.val) (j.val + 1) = C j ∘ R a.val (j.val + 1) := by
      funext q
      exact (congrArg (fun X => CovariantSobolev.weightedJet F g D.val b (fun _ => 1) X (j.val + 1) q)
        hInverse).trans (hStarPair.2 (j.val + 1) q)
    apply Lp.ext
    filter_upwards [((coreInverse S a).property.2.2 j).coeFn_toLp, (a.property.2.2 j).coeFn_toLp,
      (C j).coeFn_compLp ((σ a).ofLp j)] with q hW hU hC
    change ((σ (coreInverse S a)).ofLp j) q = R (smooth_gauge_inverse E a.val) (j.val + 1) q at hW
    change ((σ a).ofLp j) q = R a.val (j.val + 1) q at hU
    rw [hW, hC, hU, hRead]
    rfl
  let invPt := ASDWeightedGauge.ContinuousGauge.inverse E x.val.1
  let L := WithLp.toLp 2 (fun j => (C j).compLp (x.val.2.ofLp j))
  have hxPoint : Tendsto (fun n => (iCore (u n)).1) atTop (𝓝 x.val.1) :=
    (continuous_fst.tendsto x.val).comp hu
  have hxSlot : Tendsto (fun n => σ (u n)) atTop (𝓝 x.val.2) :=
    (continuous_snd.tendsto x.val).comp hu
  have hpoint : Tendsto (fun n => (iCore (coreInverse S (u n))).1) atTop (𝓝 invPt) :=
    ((gauge_point_inverse_continuous E).tendsto x.val.1).comp hxPoint
  have hpositive : Tendsto (fun n => σ (coreInverse S (u n))) atTop (𝓝 L) := by
    apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro j
    have hMap : Tendsto (fun n => (C j).compLp ((σ (u n)).ofLp j)) atTop
        (𝓝 ((C j).compLp (x.val.2.ofLp j))) :=
      (((C j).compLpL 2 μ).continuous.tendsto (x.val.2.ofLp j)).comp
        (((PiLp.continuous_apply 2 _ j).tendsto x.val.2).comp hxSlot)
    exact hMap.congr' (Eventually.of_forall fun n => (hJet (u n) j).symm)
  have hFull : Tendsto (fun n => iCore (coreInverse S (u n))) atTop (𝓝 (invPt, L)) :=
    hpoint.prodMk_nhds hpositive
  let y : S.Gauge := ⟨(invPt, L), isClosed_closure.mem_of_tendsto hFull
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (coreInverse S (u n))))⟩
  have hyEq : y = xInv := hFaith (hInv.symm)
  rw [← hyEq]
  exact hFull

end EndSobolevAndProducts

/-! ## Section 4B: Core conjugation norm bound, gauge limit on core, and linear equivalence on `Ah` -/

section GaugeConjugationOperator

private theorem piLp_two_norm_apply_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp 2 X) (i : ι) :
    ‖x.ofLp i‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i))

private theorem piLp_two_norm_le_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp 2 X) :
    ‖x‖ ≤ ∑ i : ι, ‖x.ofLp i‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hnon : 0 ≤ ∑ i : ι, ‖x.ofLp i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hnon, ?_⟩
  have hFin (s : Finset ι) : ∑ i ∈ s, ‖x.ofLp i‖ ^ 2 ≤ (∑ i ∈ s, ‖x.ofLp i‖) ^ 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : 0 ≤ ‖x.ofLp a‖ := norm_nonneg _
      have h2 : 0 ≤ ∑ i ∈ s, ‖x.ofLp i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      nlinarith
  exact hFin Finset.univ

private theorem gauge_zero_jet_norm_le_one
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (a : ASDWeightedGauge.ContinuousGauge S.bundle)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.endGeometry.fiberBundle
    letI := S.endGeometry.vectorBundle
    letI := S.endGeometry.smoothBundle
    ‖CovariantSobolev.weightedJet ASDWeightedGauge.EndModel S.metricData.metric S.nativeEnd.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
      (ASDWeightedGauge.gaugeTensor S.bundle a) 0 q‖ ≤ 1 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let CF := CFCMetricReadout.originalFiberIsometry F (V := W) q b
  let W0 (v : W q) : CFCBlock r (endRank 0) := WithLp.toLp 2 (fun l => CF v l.2)
  have hRead0 :
      CovariantSobolev.weightedJet F S.metricData.metric S.nativeEnd.val b (fun _ => 1)
        (ASDWeightedGauge.gaugeTensor E a) 0 q =
      W0 (show W q from (a.map q).toContinuousLinearMap) := by
    apply PiLp.ext
    intro l
    simp only [CovariantSobolev.weightedJet, one_mul]
    rfl
  have hNorm (v : W q) : ‖W0 v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show ‖v‖ = ‖CF v‖ by rw [CF.norm_map],
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [W0, Fintype.sum_prod_type, endRank, CovariantSobolev.tensorRank]
    rfl
  rw [hRead0, hNorm]
  exact (GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H a q).le

private theorem two_step_end_conj_eq
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (u : ASDConfiguration.SmoothGauge S.bundle)
    (a : ASDAdjoint.CovariantTensor S.bundle 1) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let V := ASDWeightedGauge.EndFiber E
    let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
    let v := smooth_gauge_inverse E u
    ∀ (b : Tensor (1 + 0)) (c : Tensor (0 + 1)),
      (∀ (q : P) (u1 : Fin 1 → TangentSpace (𝓡 4) q) (v0 : Fin 0 → TangentSpace (𝓡 4) q),
        b q (Fin.append u1 v0) = originalEndMultiplication (E.Fiber q)
          (adjointToEndTensor E a q u1)
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v) q v0)) →
      (∀ (q : P) (u0 : Fin 0 → TangentSpace (𝓡 4) q) (v1 : Fin 1 → TangentSpace (𝓡 4) q),
        c q (Fin.append u0 v1) = originalEndMultiplication (E.Fiber q)
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u) q u0)
          (b q v1)) →
      c = adjointToEndTensor E (conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u) a) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let v := smooth_gauge_inverse E u
  intro b c hb hc
  funext q
  apply ContinuousMultilinearMap.ext
  intro w
  have happL : Fin.append (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) q) w = w := by
    funext i
    have hi : i = Fin.natAdd 0 0 := Fin.ext (by omega)
    rw [hi, Fin.append_right]
    exact congrArg w (Fin.ext (by simp))
  have happR : Fin.append w (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) q) = w := by
    funext i
    have hi : i = Fin.castAdd 0 0 := Fin.ext (by omega)
    rw [hi, Fin.append_left]
    exact congrArg w (Fin.ext (by simp))
  have h1 := hc q Fin.elim0 w
  rw [happL] at h1
  have h2 := hb q w Fin.elim0
  rw [happR] at h2
  rw [h1, h2]
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  apply ContinuousLinearMap.ext
  intro t
  rfl

private theorem prod1_alg {M C a v : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    1 * a + M * a * v + 2 * C * a * (2 * C * v) ≤ (1 + M + 4 * C ^ 2) * (1 + v) * a := by
  have h1 : 0 ≤ (v + M + 4 * C ^ 2) * a := mul_nonneg (by nlinarith only [hM, hv, sq_nonneg C]) ha
  have hEq : (1 + M + 4 * C ^ 2) * (1 + v) * a - (1 * a + M * a * v + 2 * C * a * (2 * C * v)) =
      (v + M + 4 * C ^ 2) * a := by ring
  linarith only [h1, hEq]

private theorem prod2_alg {K0 K2 K4 C a u v : ℝ}
    (hK0 : 0 ≤ K0) (hK2 : 0 ≤ K2) (hK4 : 0 ≤ K4) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    K0 * a * u + 1 * (K2 * (1 + v) * a) + 2 * C * u * (K4 * (1 + v) * a) ≤
      (K0 + K2 + 2 * C * K4) * (1 + u) * (1 + v) * a := by
  have h1 : 0 ≤ K0 * (1 + v + u * v) * a :=
    mul_nonneg (mul_nonneg hK0 (by nlinarith only [hu, hv])) ha
  have h2 : 0 ≤ K2 * u * (1 + v) * a :=
    mul_nonneg (mul_nonneg (mul_nonneg hK2 hu) (by linarith only [hv])) ha
  have h3 : 0 ≤ 2 * C * K4 * (1 + v) * a :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hK4) (by linarith only [hv])) ha
  have hEq : (K0 + K2 + 2 * C * K4) * (1 + u) * (1 + v) * a -
      (K0 * a * u + 1 * (K2 * (1 + v) * a) + 2 * C * u * (K4 * (1 + v) * a)) =
      K0 * (1 + v + u * v) * a + K2 * u * (1 + v) * a + 2 * C * K4 * (1 + v) * a := by ring
  linarith only [h1, h2, h3, hEq]

private theorem core_conjugation_and_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let AdjMap := ad →L[ℝ] ad
    let EM := ASDWeightedGauge.EndModel
    let EF := ASDWeightedGauge.EndFiber E
    let s := S.order
    let CoreG := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref S.nativeEnd s
    let CoreA := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 s
    let Jt := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 s
    let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ Aref S.nativeEnd s
    S.GeometryConditions →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
    ∀ (q₀ : P),
      ∃ K : ℝ, 0 < K ∧
        ∀ (u : CoreG) (a : CoreA),
          ∃ w : CoreA,
            w.val.val = conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val) a.val.val ∧
            ‖Jt w‖ ≤ K * (1 + ‖σ u‖) * (1 + ‖σ (coreInverse S u)‖) * ‖Jt a‖ := by
  classical
  intro G P E J H g Aref Dref μ ad Tan TanMap AdjMap EM EF s CoreG CoreA Jt σ
    hGeom hTan hAdj hEnd q₀
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let D := S.nativeEnd
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let b := ASDWeightedGauge.endCoefficientBasis
  let d := ASDWeightedGauge.endCoefficientDimension
  let RA (T : ASDAdjoint.CovariantTensor E 1) (k : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T k
  let RE {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := V) p) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T k
  let B := endModelProduct d b
  have hs : 4 ≤ s := hGeom.order_admissible
  obtain ⟨M_H4_enn, hM_H4_ne, hH4⟩ :=
    same_original_raw_has_global_uniform_original_core_H4_bound S hGeom q₀ 1 s hs
  let M_H4 : ℝ := M_H4_enn.toReal
  have hM_H4 : 0 ≤ M_H4 := ENNReal.toReal_nonneg
  obtain ⟨C_sob, hC_sob, hSob⟩ := end_tensor_sobolev_L4 S hGeom
  let S1 (j : ℕ) : ℝ := ((splits j).map fun sp => ‖end_tensor_read_product 1 0 d B sp‖).sum
  let S2 (j : ℕ) : ℝ := ((splits j).map fun sp => ‖end_tensor_read_product 0 1 d B sp‖).sum
  have hS1_nn (j : ℕ) : 0 ≤ S1 j := by
    have hL (l : List (OrderedSplit j)) :
        0 ≤ (l.map fun sp => ‖end_tensor_read_product 1 0 d B sp‖).sum := by
      induction l with
      | nil => simp
      | cons sp l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (ContinuousLinearMap.opNorm_nonneg _) ih
    exact hL (splits j)
  have hS2_nn (j : ℕ) : 0 ≤ S2 j := by
    have hL (l : List (OrderedSplit j)) :
        0 ≤ (l.map fun sp => ‖end_tensor_read_product 0 1 d B sp‖).sum := by
      induction l with
      | nil => simp
      | cons sp l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (ContinuousLinearMap.opNorm_nonneg _) ih
    exact hL (splits j)
  let S1_max : ℝ := ∑ j : Fin (s + 1), S1 j.val
  let S2_sum : ℝ := ∑ j : Fin (s + 1), S2 j.val
  have hS1_max_nn : 0 ≤ S1_max := Finset.sum_nonneg (fun j _ => hS1_nn j.val)
  have hS2_sum_nn : 0 ≤ S2_sum := Finset.sum_nonneg (fun j _ => hS2_nn j.val)
  let K1_0 : ℝ := ‖end_tensor_read_product 1 0 d B splitNil‖ * M_H4
  let K1_2 : ℝ := S1_max * (1 + M_H4 + 4 * C_sob ^ 2)
  let K1_4 : ℝ := 2 * C_sob * K1_2
  let K_step : ℝ := K1_0 + K1_2 + 2 * C_sob * K1_4
  let K_tot : ℝ := 1 + S2_sum * K_step
  have hK1_0 : 0 ≤ K1_0 := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM_H4
  have hK1_2 : 0 ≤ K1_2 := mul_nonneg hS1_max_nn (by positivity)
  have hK1_4 : 0 ≤ K1_4 := mul_nonneg (by positivity) hK1_2
  have hK_step : 0 ≤ K_step := by dsimp [K_step]; positivity
  refine ⟨K_tot, by dsimp [K_tot]; positivity, ?_⟩
  intro u a
  let v : CoreG := coreInverse S u
  let aE := adjointToEndTensor E a.val.val
  have haE_sm : CovariantSobolev.SmoothTensor F aE :=
    (smoothTensor_adjoint_iff_end E J H a.val.val).mp a.val.property.1
  have haE_norm (k : ℕ) (q : P) : ‖RE aE k q‖ = ‖RA a.val.val k q‖ :=
    (adjoint_end_weightedJet_norm_eq E J H g Aref Dref D a.val.val a.val.property.1 k q).symm
  have ha0_eq (q : P) :
      RA a.val.val 0 q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (a.val.val q) := by
    apply PiLp.ext
    intro i
    simp only [RA, CovariantSobolev.weightedJet, CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet, one_mul,
      CFCMetricReadout.originalTensorReadout_full_value]
    congr 2
    funext l
    exact FiberBundle.extend_apply_self _ _
  have ha0_bnd (q : P) : ‖RE aE 0 q‖ ≤ M_H4 * ‖Jt a‖ := by
    rw [haE_norm 0 q, ha0_eq q]
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hM_H4_ne ENNReal.ofReal_ne_top) (hH4 a q)
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] using hh
  have haE_meas (k : ℕ) : AEStronglyMeasurable (RE aE k) μ :=
    (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd aE haE_sm k).aestronglyMeasurable
  have haE_2 (k : ℕ) (hk : k ≤ s) :
      ∃ h : MemLp (RE aE k) 2 μ, ‖h.toLp (RE aE k)‖ ≤ ‖Jt a‖ := by
    let j : Fin (s + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hj : MemLp (RA a.val.val k) 2 μ := a.val.property.2 j
    have hmem : MemLp (RE aE k) 2 μ :=
      hj.of_le (haE_meas k) (Eventually.of_forall fun q => (haE_norm k q).le)
    refine ⟨hmem, ?_⟩
    have heq : ‖hmem.toLp (RE aE k)‖ = ‖(Jt a).ofLp j‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      congr 1
      calc
        eLpNorm (RE aE k) 2 μ = eLpNorm (RA a.val.val k) 2 μ := by
          rw [← eLpNorm_norm (f := RE aE k), ← eLpNorm_norm (f := RA a.val.val k)]
          · exact eLpNorm_congr_ae (Eventually.of_forall fun q => haE_norm k q)
          · exact hj.aestronglyMeasurable
          · exact hmem.aestronglyMeasurable
        _ = eLpNorm ((Jt a).ofLp j) 2 μ :=
          (eLpNorm_congr_ae (a.val.property.2 j).coeFn_toLp).symm
    rw [heq]
    exact piLp_two_norm_apply_le (Jt a) j
  have haE_4 (k : ℕ) (_hk0 : 0 < k) (hks : k < s) :
      ∃ h : MemLp (RE aE k) 4 μ, ‖h.toLp (RE aE k)‖ ≤ 2 * C_sob * ‖Jt a‖ := by
    obtain ⟨h0, hb0⟩ := haE_2 k (by omega)
    obtain ⟨h1, hb1⟩ := haE_2 (k + 1) (by omega)
    obtain ⟨h4, hb4⟩ := hSob 1 k aE haE_sm h0 h1
    refine ⟨h4, hb4.trans ?_⟩
    nlinarith only [hC_sob, hb0, hb1]
  have hGaugeBounds (gC : CoreG) :
      let gT := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E gC.val)
      (AEStronglyMeasurable (RE gT 0) μ ∧ ∀ᵐ q ∂μ, ‖RE gT 0 q‖ ≤ 1) ∧
      (∀ k, 0 < k → k ≤ s → ∃ h : MemLp (RE gT k) 2 μ, ‖h.toLp (RE gT k)‖ ≤ ‖σ gC‖) ∧
      (∀ k, 0 < k → k < s → ∃ h : MemLp (RE gT k) 4 μ, ‖h.toLp (RE gT k)‖ ≤ 2 * C_sob * ‖σ gC‖) := by
    intro gT
    have hg0 : AEStronglyMeasurable (RE gT 0) μ ∧ ∀ᵐ q ∂μ, ‖RE gT 0 q‖ ≤ 1 :=
      ⟨(OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
          S hTan hEnd gT gC.property.2.1 0).aestronglyMeasurable,
        Eventually.of_forall fun q => gauge_zero_jet_norm_le_one S _ q⟩
    have hg2 : ∀ k, 0 < k → k ≤ s → ∃ h : MemLp (RE gT k) 2 μ, ‖h.toLp (RE gT k)‖ ≤ ‖σ gC‖ := by
      intro k hk0 hks
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      let j : Fin s := ⟨k', by omega⟩
      have hmem : MemLp (RE gT (k' + 1)) 2 μ := gC.property.2.2 j
      refine ⟨hmem, ?_⟩
      have heq : ‖hmem.toLp (RE gT (k' + 1))‖ = ‖(σ gC).ofLp j‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        congr 1
        exact (eLpNorm_congr_ae (gC.property.2.2 j).coeFn_toLp).symm
      rw [heq]
      exact piLp_two_norm_apply_le (σ gC) j
    have hg4 : ∀ k, 0 < k → k < s → ∃ h : MemLp (RE gT k) 4 μ, ‖h.toLp (RE gT k)‖ ≤ 2 * C_sob * ‖σ gC‖ := by
      intro k hk0 hks
      obtain ⟨h0, hb0⟩ := hg2 k hk0 (by omega)
      obtain ⟨h1, hb1⟩ := hg2 (k + 1) (by omega) (by omega)
      obtain ⟨h4, hb4⟩ := hSob 0 k gT gC.property.2.1 h0 h1
      refine ⟨h4, hb4.trans ?_⟩
      nlinarith only [hC_sob, hb0, hb1]
    exact ⟨hg0, hg2, hg4⟩
  obtain ⟨hv0, hv2, hv4⟩ := hGaugeBounds v
  obtain ⟨hu0, hu2, hu4⟩ := hGaugeBounds u
  let Tv := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val)
  let Tu := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val)
  obtain ⟨bT, hbT_sm, hbT_val, hbT_slots⟩ :=
    smooth_end_product_has_actual_ordered_slots S 1 0 aE Tv haE_sm v.property.2.1
  have hb0_meas : AEStronglyMeasurable (RE bT 0) μ :=
    (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd bT hbT_sm 0).aestronglyMeasurable
  have hb0_bnd (q : P) : ‖RE bT 0 q‖ ≤ K1_0 * ‖Jt a‖ := by
    have h0 : RE bT 0 q = end_tensor_read_product 1 0 d B splitNil (RE aE 0 q) (RE Tv 0 q) := by
      have h0' := hbT_slots 0 q
      change RE bT 0 q = end_tensor_read_product 1 0 d B splitNil (RE aE 0 q) (RE Tv 0 q) + 0 at h0'
      exact h0'.trans (add_zero _)
    rw [h0]
    calc
      ‖end_tensor_read_product 1 0 d B splitNil (RE aE 0 q) (RE Tv 0 q)‖
          ≤ ‖end_tensor_read_product 1 0 d B splitNil‖ * ‖RE aE 0 q‖ * ‖RE Tv 0 q‖ :=
        (end_tensor_read_product 1 0 d B splitNil).le_opNorm₂ _ _
      _ ≤ ‖end_tensor_read_product 1 0 d B splitNil‖ * (M_H4 * ‖Jt a‖) * 1 := by
        have h1 : ‖end_tensor_read_product 1 0 d B splitNil‖ * ‖RE aE 0 q‖ ≤
            ‖end_tensor_read_product 1 0 d B splitNil‖ * (M_H4 * ‖Jt a‖) :=
          mul_le_mul_of_nonneg_left (ha0_bnd q) (ContinuousLinearMap.opNorm_nonneg _)
        exact mul_le_mul h1 (gauge_zero_jet_norm_le_one S _ q) (norm_nonneg _)
          (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg hM_H4 (norm_nonneg _)))
      _ = K1_0 * ‖Jt a‖ := by dsimp [K1_0]; ring
  have hb2 (j : ℕ) (hj : j ≤ s) :
      ∃ h : MemLp (RE bT j) 2 μ, ‖h.toLp (RE bT j)‖ ≤ K1_2 * (1 + ‖σ v‖) * ‖Jt a‖ := by
    obtain ⟨hS, hSb⟩ := gen_exact_order_product_l2_bound μ d 1 0 s j (Or.inr rfl) hj B
      (RE aE) (RE Tv) (M_H4 * ‖Jt a‖) 1 ‖Jt a‖ ‖σ v‖ (2 * C_sob * ‖Jt a‖) (2 * C_sob * ‖σ v‖)
      (mul_nonneg hM_H4 (norm_nonneg _)) zero_le_one (norm_nonneg _) (norm_nonneg _)
      (by positivity) (by positivity)
      ⟨haE_meas 0, Eventually.of_forall ha0_bnd⟩ hv0
      (fun k _ hks => haE_2 k hks)
      (fun l hl hls => hv2 l (by omega) hls)
      haE_4 hv4
    have hfun : RE bT j = fun q => ((splits j).map fun sp =>
        end_tensor_read_product 1 0 d B sp (RE aE (OrderedSplit.left sp) q)
          (RE Tv (OrderedSplit.right sp) q)).sum := funext fun q => hbT_slots j q
    rw [hfun]
    refine ⟨hS, hSb.trans ?_⟩
    have hS1_le : S1 j ≤ S1_max :=
      Finset.single_le_sum (fun i _ => hS1_nn i.val) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (s + 1)))
    have hAlg : 1 * ‖Jt a‖ + M_H4 * ‖Jt a‖ * ‖σ v‖ + 2 * C_sob * ‖Jt a‖ * (2 * C_sob * ‖σ v‖) ≤
        (1 + M_H4 + 4 * C_sob ^ 2) * (1 + ‖σ v‖) * ‖Jt a‖ :=
      prod1_alg hM_H4 (norm_nonneg _) (norm_nonneg _)
    exact (mul_le_mul hS1_le hAlg (by positivity) hS1_max_nn).trans_eq (by dsimp [K1_2]; ring)
  have hb4 (k : ℕ) (_hk0 : 0 < k) (hks : k < s) :
      ∃ h : MemLp (RE bT k) 4 μ, ‖h.toLp (RE bT k)‖ ≤ K1_4 * (1 + ‖σ v‖) * ‖Jt a‖ := by
    obtain ⟨h0, hb0'⟩ := hb2 k (by omega)
    obtain ⟨h1, hb1'⟩ := hb2 (k + 1) (by omega)
    obtain ⟨h4, hb4'⟩ := hSob 1 k bT hbT_sm h0 h1
    refine ⟨h4, hb4'.trans ?_⟩
    dsimp [K1_4]
    nlinarith only [hC_sob, hb0', hb1']
  obtain ⟨cT, hcT_sm, hcT_val, hcT_slots⟩ :=
    smooth_end_product_has_actual_ordered_slots S 0 1 Tu bT u.property.2.1 hbT_sm
  have hcT_eq : cT = adjointToEndTensor E
      (conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val) a.val.val) :=
    two_step_end_conj_eq S u.val a.val.val bT cT hbT_val hcT_val
  have hc2 (j : Fin (s + 1)) :
      ∃ h : MemLp (RE cT j.val) 2 μ,
        ‖h.toLp (RE cT j.val)‖ ≤ S2 j.val * K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ := by
    have hj : j.val ≤ s := Nat.le_of_lt_succ j.isLt
    obtain ⟨hS, hSb⟩ := gen_exact_order_product_l2_bound μ d 0 1 s j.val (Or.inl rfl) hj B
      (RE Tu) (RE bT) 1 (K1_0 * ‖Jt a‖) ‖σ u‖ (K1_2 * (1 + ‖σ v‖) * ‖Jt a‖)
      (2 * C_sob * ‖σ u‖) (K1_4 * (1 + ‖σ v‖) * ‖Jt a‖)
      zero_le_one (mul_nonneg hK1_0 (norm_nonneg _)) (norm_nonneg _) (by positivity)
      (by positivity) (by positivity)
      hu0 ⟨hb0_meas, Eventually.of_forall hb0_bnd⟩
      (fun k hk hks => hu2 k (by omega) hks)
      (fun l _ hls => hb2 l hls)
      hu4 hb4
    have hfun : RE cT j.val = fun q => ((splits j.val).map fun sp =>
        end_tensor_read_product 0 1 d B sp (RE Tu (OrderedSplit.left sp) q)
          (RE bT (OrderedSplit.right sp) q)).sum := funext fun q => hcT_slots j.val q
    rw [hfun]
    refine ⟨hS, hSb.trans ?_⟩
    have hAlg : K1_0 * ‖Jt a‖ * ‖σ u‖ + 1 * (K1_2 * (1 + ‖σ v‖) * ‖Jt a‖) +
          2 * C_sob * ‖σ u‖ * (K1_4 * (1 + ‖σ v‖) * ‖Jt a‖) ≤
        K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ :=
      prod2_alg hK1_0 hK1_2 hK1_4 hC_sob.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hAlg (hS2_nn j.val)).trans_eq (by ring)
  let wT := conjAdjointTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val) a.val.val
  have hw_sm : CovariantSobolev.SmoothTensor ad wT :=
    (smoothTensor_adjoint_iff_end E J H wT).mpr (hcT_eq ▸ hcT_sm)
  have hw_orb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 wT :=
    conjAdjointTensor_orbifold E S.atlas u.val u.property.1 a.val.val a.property
  have hw_norm (j : Fin (s + 1)) (q : P) : ‖RA wT j.val q‖ = ‖RE cT j.val q‖ := by
    rw [hcT_eq]
    exact adjoint_end_weightedJet_norm_eq E J H g Aref Dref D wT hw_sm j.val q
  have hw_mem (j : Fin (s + 1)) :
      ∃ h : MemLp (RA wT j.val) 2 μ,
        ‖h.toLp (RA wT j.val)‖ ≤ S2 j.val * K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ := by
    obtain ⟨hcj, hcb⟩ := hc2 j
    let Zj := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
    letI : MeasurableSpace Zj := borel Zj
    letI : BorelSpace Zj := ⟨rfl⟩
    have hMeas : @Measurable P Zj (borel P) (borel Zj) (RA wT j.val) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 1 wT hw_sm (fun _ => 1) measurable_const j.val
    have hmem : MemLp (RA wT j.val) 2 μ :=
      hcj.of_le hMeas.aestronglyMeasurable (Eventually.of_forall fun q => (hw_norm j q).le)
    refine ⟨hmem, ?_⟩
    have heq : ‖hmem.toLp (RA wT j.val)‖ = ‖hcj.toLp (RE cT j.val)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      rw [← eLpNorm_norm (f := RA wT j.val), ← eLpNorm_norm (f := RE cT j.val)]
      · exact eLpNorm_congr_ae (Eventually.of_forall fun q => hw_norm j q)
      · exact hcj.aestronglyMeasurable
      · exact hmem.aestronglyMeasurable
    rw [heq]
    exact hcb
  let wCore : CoreA := ⟨⟨wT, hw_sm, fun j => (hw_mem j).choose⟩, hw_orb⟩
  refine ⟨wCore, rfl, ?_⟩
  have hEach (j : Fin (s + 1)) :
      ‖(Jt wCore).ofLp j‖ ≤ S2 j.val * K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ :=
    (hw_mem j).choose_spec
  calc
    ‖Jt wCore‖ ≤ ∑ j : Fin (s + 1), ‖(Jt wCore).ofLp j‖ := piLp_two_norm_le_sum (Jt wCore)
    _ ≤ ∑ j : Fin (s + 1), S2 j.val * (K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖) := by
      apply Finset.sum_le_sum
      intro j _
      exact (hEach j).trans_eq (by ring)
    _ = S2_sum * (K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖) := by rw [← Finset.sum_mul]
    _ ≤ K_tot * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ := by
      dsimp [K_tot]
      have hpos : 0 ≤ (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ := by positivity
      have hEq : (1 + S2_sum * K_step) * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ -
          S2_sum * (K_step * (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖) =
          (1 + ‖σ u‖) * (1 + ‖σ v‖) * ‖Jt a‖ := by ring
      linarith only [hpos, hEq]

private theorem clm_bilin_tendsto
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} {l : Filter ι}
    (B : X →L[ℝ] Y →L[ℝ] Z)
    {f : ι → X} {g : ι → Y} {x₀ : X} {y₀ : Y}
    (hf : Tendsto f l (𝓝 x₀)) (hg : Tendsto g l (𝓝 y₀)) :
    Tendsto (fun n => B (f n) (g n)) l (𝓝 (B x₀ y₀)) :=
  (B.continuous₂.tendsto (x₀, y₀)).comp (hf.prodMk_nhds hg)

private theorem clm_bilin_aestronglyMeasurable
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z)
    {f : P → X} {g : P → Y}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun q => B (f q) (g q)) μ :=
  B.continuous₂.comp_aestronglyMeasurable₂ hf hg

private theorem conj_core_pointwise_readout_tendsto
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (u v : S.Gauge)
    (hInv : ASDWeightedGauge.gaugeMap S.bundle S.endGeometry S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeEnd S.order v =
      ASDWeightedGauge.ContinuousGauge.inverse S.bundle
        (ASDWeightedGauge.gaugeMap S.bundle S.endGeometry S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeEnd S.order u))
    (uSeq vSeq : ℕ → ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order)
    (huSeq : Tendsto (fun n => ASDWeightedGauge.coreGraphMap S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order (uSeq n)) atTop (𝓝 u.val))
    (hvSeq : Tendsto (fun n => ASDWeightedGauge.coreGraphMap S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order (vSeq n)) atTop (𝓝 v.val))
    (hVeq : ∀ n, (vSeq n).val = smooth_gauge_inverse S.bundle (uSeq n).val)
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (wSeq : ℕ → ASDAdjoint.CovariantTensor S.bundle 1)
    (hw_val : ∀ n, wSeq n = conjAdjointTensor S.bundle
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (uSeq n).val) a)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    Tendsto (fun n => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (wSeq n q))
      atTop (𝓝 (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (conjAdjointTensor S.bundle
          (ASDWeightedGauge.gaugeMap S.bundle S.endGeometry S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeEnd S.order u) a q))) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeEnd
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let V := ASDWeightedGauge.EndFiber E
  let s := S.order
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref D s
  have hu_pt : Tendsto (fun n => (show V q from ((uSeq n).val.map q).toContinuousLinearMap))
      atTop (𝓝 (show V q from ((gm u).map q).toContinuousLinearMap)) :=
    GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ Aref D s u uSeq huSeq q
  have hv_pt : Tendsto (fun n => (show V q from ((vSeq n).val.map q).toContinuousLinearMap))
      atTop (𝓝 (show V q from ((gm v).map q).toContinuousLinearMap)) :=
    GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ Aref D s v vSeq hvSeq q
  have hv_lim_eq : (show V q from ((gm v).map q).toContinuousLinearMap) =
      (show V q from ((gm u).map q).symm.toContinuousLinearMap) := by
    dsimp only [gm]
    rw [hInv]
    rfl
  rw [hv_lim_eq] at hv_pt
  let CF := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q
    ASDDomains.coefficientBasis
  let F := ASDWeightedGauge.EndModel
  let b := ASDWeightedGauge.endCoefficientBasis
  let d := ASDWeightedGauge.endCoefficientDimension
  let CF_end := CFCMetricReadout.originalFiberIsometry F (V := V) q b
  let B := endModelProduct d b
  have hProd (x y : V q) : CF_end (originalEndMultiplication (E.Fiber q) x y) = B (CF_end x) (CF_end y) :=
    preferred_end_coefficient_product S q x y
  have hu_f : Tendsto (fun n => CF_end (show V q from ((uSeq n).val.map q).toContinuousLinearMap))
      atTop (𝓝 (CF_end (show V q from ((gm u).map q).toContinuousLinearMap))) :=
    (CF_end.continuous.tendsto _).comp hu_pt
  have hv_f : Tendsto (fun n => CF_end (show V q from ((vSeq n).val.map q).toContinuousLinearMap))
      atTop (𝓝 (CF_end (show V q from ((gm u).map q).symm.toContinuousLinearMap))) :=
    (CF_end.continuous.tendsto _).comp hv_pt
  have hDirNormSq (α : Fin 1 → Fin 4) :
      Tendsto (fun n => ‖wSeq n q (fun l => CovariantSobolev.metricFrame g q (α l)) -
          conjAdjointTensor E (gm u) a q (fun l => CovariantSobolev.metricFrame g q (α l))‖ ^ 2)
        atTop (𝓝 0) := by
    let Mq := originalEndMultiplication (E.Fiber q)
    let dir : Fin 1 → TangentSpace (𝓡 4) q := fun l => CovariantSobolev.metricFrame g q (α l)
    let Aq : V q := (a q dir).val
    have hMid_f : Tendsto (fun n => B (CF_end Aq) (CF_end (show V q from ((vSeq n).val.map q).toContinuousLinearMap)))
        atTop (𝓝 (B (CF_end Aq) (CF_end (show V q from ((gm u).map q).symm.toContinuousLinearMap)))) :=
      ((B (CF_end Aq)).continuous.tendsto _).comp hv_f
    have hProd_f : Tendsto (fun n => B (CF_end (show V q from ((uSeq n).val.map q).toContinuousLinearMap))
          (B (CF_end Aq) (CF_end (show V q from ((vSeq n).val.map q).toContinuousLinearMap))))
        atTop (𝓝 (B (CF_end (show V q from ((gm u).map q).toContinuousLinearMap))
          (B (CF_end Aq) (CF_end (show V q from ((gm u).map q).symm.toContinuousLinearMap))))) :=
      clm_bilin_tendsto B hu_f hMid_f
    have hValN (n : ℕ) : (wSeq n q dir).val =
        Mq (show V q from ((uSeq n).val.map q).toContinuousLinearMap)
          (Mq Aq (show V q from ((vSeq n).val.map q).toContinuousLinearMap)) := by
      rw [hw_val n, hVeq n]
      change (show E.Fiber q →L[ℂ] E.Fiber q from _) = (show E.Fiber q →L[ℂ] E.Fiber q from _)
      apply ContinuousLinearMap.ext; intro t; rfl
    have hValL : (conjAdjointTensor E (gm u) a q dir).val =
        Mq (show V q from ((gm u).map q).toContinuousLinearMap)
          (Mq Aq (show V q from ((gm u).map q).symm.toContinuousLinearMap)) := by
      change (show E.Fiber q →L[ℂ] E.Fiber q from _) = (show E.Fiber q →L[ℂ] E.Fiber q from _)
      apply ContinuousLinearMap.ext; intro t; rfl
    have hCFN (n : ℕ) : CF_end (wSeq n q dir).val =
        B (CF_end (show V q from ((uSeq n).val.map q).toContinuousLinearMap))
          (B (CF_end Aq) (CF_end (show V q from ((vSeq n).val.map q).toContinuousLinearMap))) := by
      rw [hValN n, hProd, hProd]
    have hCFL : CF_end (conjAdjointTensor E (gm u) a q dir).val =
        B (CF_end (show V q from ((gm u).map q).toContinuousLinearMap))
          (B (CF_end Aq) (CF_end (show V q from ((gm u).map q).symm.toContinuousLinearMap))) := by
      rw [hValL, hProd, hProd]
    have hSub : Tendsto (fun n => ‖CF_end (wSeq n q dir).val - CF_end (conjAdjointTensor E (gm u) a q dir).val‖)
        atTop (𝓝 0) := by
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hProd_f
      simpa only [← hCFN, ← hCFL] using h0
    have hSq : Tendsto (fun n => ‖CF_end (wSeq n q dir).val - CF_end (conjAdjointTensor E (gm u) a q dir).val‖ ^ 2)
        atTop (𝓝 (0 ^ 2)) := hSub.pow 2
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hSq
    refine hSq.congr fun n => ?_
    rw [← map_sub, CF_end.norm_map]
    rfl
  have hNormSqEq (n : ℕ) :
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
          ASDDomains.coefficientBasis (wSeq n q) -
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
          ASDDomains.coefficientBasis (conjAdjointTensor E (gm u) a q)‖ ^ 2 =
      ∑ α : Fin 1 → Fin 4, ‖wSeq n q (fun l => CovariantSobolev.metricFrame g q (α l)) -
          conjAdjointTensor E (gm u) a q (fun l => CovariantSobolev.metricFrame g q (α l))‖ ^ 2 := by
    rw [← map_sub, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro α _
    have hCF : ‖wSeq n q (fun l => CovariantSobolev.metricFrame g q (α l)) -
        conjAdjointTensor E (gm u) a q (fun l => CovariantSobolev.metricFrame g q (α l))‖ ^ 2 =
      ‖CF (wSeq n q (fun l => CovariantSobolev.metricFrame g q (α l)) -
        conjAdjointTensor E (gm u) a q (fun l => CovariantSobolev.metricFrame g q (α l)))‖ ^ 2 := by
      rw [CF.norm_map]
    rw [hCF, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    have hTR : (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q
        ASDDomains.coefficientBasis (wSeq n q - conjAdjointTensor E (gm u) a q)).ofLp (α, j) =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        ((wSeq n q - conjAdjointTensor E (gm u) a q) (fun l => CovariantSobolev.metricFrame g q (α l))) j :=
      congrFun (congrArg WithLp.ofLp (congrFun (CFCMetricReadout.originalTensorReadout_full_value
        (V := ASDAdjoint.Fiber E) (p := 1) ad g q ASDDomains.coefficientBasis) _)) (α, j)
    have hCFv : (CF (wSeq n q (fun l => CovariantSobolev.metricFrame g q (α l)) -
        conjAdjointTensor E (gm u) a q (fun l => CovariantSobolev.metricFrame g q (α l)))).ofLp j =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (wSeq n q (fun l => CovariantSobolev.metricFrame g q (α l)) -
          conjAdjointTensor E (gm u) a q (fun l => CovariantSobolev.metricFrame g q (α l))) j :=
      congrFun (congrArg WithLp.ofLp (congrFun (CFCMetricReadout.originalFiberIsometry_full_value
        (n := 4) (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis) _)) j
    rw [hTR, hCFv]
    rfl
  have hSumLim : Tendsto (fun n => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (wSeq n q) -
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (conjAdjointTensor E (gm u) a q)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum Finset.univ (fun α _ => hDirNormSq α)
    rw [Finset.sum_const_zero] at h0
    exact h0.congr fun n => (hNormSqEq n).symm
  have hNormLim : Tendsto (fun n => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (wSeq n q) -
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (conjAdjointTensor E (gm u) a q)‖) atTop (𝓝 0) := by
    have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hSumLim
    rw [Real.sqrt_zero] at hSqrt
    exact hSqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNormLim

private theorem gauge_conjugation_on_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let AdjMap := ad →L[ℝ] ad
    let EM := ASDWeightedGauge.EndModel
    let EF := ASDWeightedGauge.EndFiber E
    let s := S.order
    let CoreA := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 s
    let Jt := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 s
    let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd s
    S.GeometryConditions →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
    ∀ (q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s)
      (inv : S.Gauge → S.Gauge),
      (∀ u, gm (inv u) = ASDWeightedGauge.ContinuousGauge.inverse E (gm u)) →
      Function.Injective gm →
      let Slot := fun j : Fin s =>
        CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val + 1)
      let lowIdx (j : Fin (s - 1)) : Fin s := ⟨j.val, by have := j.isLt; omega⟩
      let nextIdx (j : Fin (s - 1)) : Fin s := ⟨j.val + 1, by have := j.isLt; omega⟩
      ∀ (lift4 : ∀ j : Fin (s - 1), S.Gauge → Lp (Slot (lowIdx j)) 4 μ),
        (∀ j : Fin (s - 1), ∃ C : ℝ, 0 < C ∧
          (∀ u : S.Gauge, (fun q : P => lift4 j u q) =ᵐ[μ] fun q : P => u.val.2.ofLp (lowIdx j) q) ∧
          (∀ u v : S.Gauge, ‖lift4 j u - lift4 j v‖ ≤ C *
            (‖u.val.2.ofLp (lowIdx j) - v.val.2.ofLp (lowIdx j)‖ +
              ‖u.val.2.ofLp (nextIdx j) - v.val.2.ofLp (nextIdx j)‖))) →
        ∃ K : ℝ, 0 < K ∧
          ∀ (u : S.Gauge) (a : CoreA),
            ∃ z : X,
              ‖z‖ ≤ K * (1 + ‖u.val.2‖) * (1 + ‖(inv u).val.2‖) * ‖Jt a‖ ∧
              (fun q => z.val.ofLp 0 q) =ᵐ[μ] fun q =>
                CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
                  ASDDomains.coefficientBasis (conjAdjointTensor E (gm u) a.val.val q) := by
  classical
  intro G P E J H g Aref Dref μ ad Tan TanMap AdjMap EM EF s CoreA Jt gm
    hGeom hTan hAdj hEnd q₀ X hX inv hInv hFaith Slot lowIdx nextIdx lift4 h4
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let D := S.nativeEnd
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let b := ASDWeightedGauge.endCoefficientBasis
  let d := ASDWeightedGauge.endCoefficientDimension
  let CoreG := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref D s
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ Aref D s
  let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ Aref D s
  let RA (T : ASDAdjoint.CovariantTensor E 1) (k : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T k
  let RE {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := V) p) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T k
  let B := endModelProduct d b
  have hs : 4 ≤ s := hGeom.order_admissible
  obtain ⟨K_tot, hK_tot, hCoreBound⟩ := core_conjugation_and_bound S hGeom hTan hAdj hEnd q₀
  obtain ⟨M_H4_enn, hM_H4_ne, hH4⟩ :=
    same_original_raw_has_global_uniform_original_core_H4_bound S hGeom q₀ 1 s hs
  let M_H4 : ℝ := M_H4_enn.toReal
  have hM_H4 : 0 ≤ M_H4 := ENNReal.toReal_nonneg
  obtain ⟨C_sob, hC_sob, hSob⟩ := end_tensor_sobolev_L4 S hGeom
  refine ⟨K_tot, hK_tot, ?_⟩
  intro u a
  obtain ⟨uSeq, huSeq⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ Aref D s u
  let vSeq (n : ℕ) : CoreG := coreInverse S (uSeq n)
  have hvSeq : Tendsto (fun n => iCore (vSeq n)) atTop (𝓝 (inv u).val) :=
    coreInverse_tendsto S hFaith u (inv u) (hInv u) uSeq huSeq
  obtain ⟨hu0, hu2, hu4⟩ := actual_same_core_has_native_slot_limits S hTan hEnd lift4 h4 u uSeq huSeq
  obtain ⟨hv0, hv2, hv4⟩ := actual_same_core_has_native_slot_limits S hTan hEnd lift4 h4 (inv u) vSeq hvSeq
  let aE := adjointToEndTensor E a.val.val
  have haE_sm : CovariantSobolev.SmoothTensor F aE :=
    (smoothTensor_adjoint_iff_end E J H a.val.val).mp a.val.property.1
  have haE_norm (k : ℕ) (q : P) : ‖RE aE k q‖ = ‖RA a.val.val k q‖ :=
    (adjoint_end_weightedJet_norm_eq E J H g Aref Dref D a.val.val a.val.property.1 k q).symm
  have haE_meas (k : ℕ) : AEStronglyMeasurable (RE aE k) μ :=
    (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd aE haE_sm k).aestronglyMeasurable
  have ha0_eq (q : P) :
      RA a.val.val 0 q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (a.val.val q) := by
    apply PiLp.ext; intro i
    simp only [RA, CovariantSobolev.weightedJet, CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet, one_mul,
      CFCMetricReadout.originalTensorReadout_full_value]
    congr 2; funext l; exact FiberBundle.extend_apply_self _ _
  have ha0_bnd (q : P) : ‖RE aE 0 q‖ ≤ M_H4 * ‖Jt a‖ := by
    rw [haE_norm 0 q, ha0_eq q]
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hM_H4_ne ENNReal.ofReal_ne_top) (hH4 a q)
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] using hh
  have haE_mem2 (k : ℕ) (hk : k ≤ s) : MemLp (RE aE k) 2 μ :=
    (a.val.property.2 ⟨k, Nat.lt_succ_of_le hk⟩).of_le (haE_meas k)
      (Eventually.of_forall fun q => (haE_norm k q).le)
  let fa : GenEndSeq d 1 P := fun _ k => RE aE k
  have hfa0 : GenZeroBoundConv μ d 1 fa :=
    ⟨M_H4 * ‖Jt a‖, RE aE 0, mul_nonneg hM_H4 (norm_nonneg _), haE_meas 0, fun _ => haE_meas 0,
      Eventually.of_forall ha0_bnd, fun _ => Eventually.of_forall ha0_bnd,
      Eventually.of_forall fun _ => tendsto_const_nhds⟩
  have hfa2 (k : ℕ) (_ : 0 < k) (hks : k ≤ s) : GenSlotConv μ d 1 2 fa k :=
    ⟨fun _ => (haE_mem2 k hks).toLp (RE aE k), (haE_mem2 k hks).toLp (RE aE k),
      tendsto_const_nhds, fun _ => (haE_mem2 k hks).coeFn_toLp⟩
  have hfa4 (k : ℕ) (_ : 0 < k) (hks : k < s) : GenSlotConv μ d 1 4 fa k := by
    obtain ⟨h4a, _⟩ := hSob 1 k aE haE_sm (haE_mem2 k (by omega)) (haE_mem2 (k + 1) (by omega))
    exact ⟨fun _ => h4a.toLp (RE aE k), h4a.toLp (RE aE k), tendsto_const_nhds, fun _ => h4a.coeFn_toLp⟩
  let Tv (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (vSeq n).val)
  let Tu (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (uSeq n).val)
  have hProd1 (n : ℕ) := smooth_end_product_has_actual_ordered_slots S 1 0 aE (Tv n) haE_sm (vSeq n).property.2.1
  let bSeq (n : ℕ) := (hProd1 n).choose
  have hb_sm (n : ℕ) : CovariantSobolev.SmoothTensor F (bSeq n) := (hProd1 n).choose_spec.1
  have hb_val (n : ℕ) := (hProd1 n).choose_spec.2.1
  have hb_slots (n : ℕ) := (hProd1 n).choose_spec.2.2
  let fb : GenEndSeq d 1 P := fun n k => RE (bSeq n) k
  let M10 := end_tensor_read_product 1 0 d B splitNil
  have hb0_eq (n : ℕ) (q : P) : fb n 0 q = M10 (RE aE 0 q) (RE (Tv n) 0 q) := by
    have h0 := hb_slots n 0 q
    change RE (bSeq n) 0 q = M10 (RE aE 0 q) (RE (Tv n) 0 q) + 0 at h0
    exact h0.trans (add_zero _)
  have hfb0 : GenZeroBoundConv μ d 1 fb := by
    obtain ⟨Cv, Uv, hCv, hUv_m, hfv_m, hUv_b, hfv_b, hfv_lim⟩ := hv0
    let Ub (q : P) := M10 (RE aE 0 q) (Uv q)
    refine ⟨‖M10‖ * (M_H4 * ‖Jt a‖) * Cv, Ub,
      mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg M10) (mul_nonneg hM_H4 (norm_nonneg _))) hCv,
      clm_bilin_aestronglyMeasurable M10 (haE_meas 0) hUv_m,
      fun n => (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
        S hTan hEnd (bSeq n) (hb_sm n) 0).aestronglyMeasurable,
      ?_, ?_, ?_⟩
    · filter_upwards [hUv_b] with q hq
      calc
        ‖Ub q‖ ≤ ‖M10‖ * ‖RE aE 0 q‖ * ‖Uv q‖ := M10.le_opNorm₂ _ _
        _ ≤ ‖M10‖ * (M_H4 * ‖Jt a‖) * Cv := by
          have h1 := mul_le_mul_of_nonneg_left (ha0_bnd q) (ContinuousLinearMap.opNorm_nonneg M10)
          exact mul_le_mul h1 hq (norm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg M10) (mul_nonneg hM_H4 (norm_nonneg _)))
    · intro n
      filter_upwards [hfv_b n] with q hq
      rw [hb0_eq n q]
      calc
        ‖M10 (RE aE 0 q) (RE (Tv n) 0 q)‖ ≤ ‖M10‖ * ‖RE aE 0 q‖ * ‖RE (Tv n) 0 q‖ := M10.le_opNorm₂ _ _
        _ ≤ ‖M10‖ * (M_H4 * ‖Jt a‖) * Cv := by
          have h1 := mul_le_mul_of_nonneg_left (ha0_bnd q) (ContinuousLinearMap.opNorm_nonneg M10)
          exact mul_le_mul h1 hq (norm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg M10) (mul_nonneg hM_H4 (norm_nonneg _)))
    · filter_upwards [hfv_lim] with q hq
      have ht := ((M10 (RE aE 0 q)).continuous.tendsto (Uv q)).comp hq
      exact ht.congr fun n => (hb0_eq n q).symm
  have hfb2_zero : GenSlotConv μ d 1 2 fb 0 := by
    obtain ⟨Cv, Uv, hCv, hUv_m, hfv_m, hUv_b, hfv_b, hfv_lim⟩ := hv0
    let A0 := (haE_mem2 0 (Nat.zero_le s)).toLp (RE aE 0)
    refine ⟨fun n => bounded_factor_l2 μ M10.flip (RE (Tv n) 0) (hfv_m n) Cv hCv (hfv_b n) A0,
      bounded_factor_l2 μ M10.flip Uv hUv_m Cv hCv hUv_b A0,
      bounded_factor_tendsto μ M10.flip (fun n => RE (Tv n) 0) Uv hfv_m hUv_m Cv hCv hfv_b hUv_b
        hfv_lim (fun _ => A0) A0 tendsto_const_nhds, ?_⟩
    intro n
    filter_upwards [bounded_factor_read μ M10.flip (RE (Tv n) 0) (hfv_m n) Cv hCv (hfv_b n) A0,
      (haE_mem2 0 (Nat.zero_le s)).coeFn_toLp] with q hq haq
    rw [hb0_eq n q]
    have hq' : (bounded_factor_l2 μ M10.flip (RE (Tv n) 0) (hfv_m n) Cv hCv (hfv_b n) A0) q =
        M10 (A0 q) (RE (Tv n) 0 q) := by
      simpa only [ContinuousLinearMap.flip_apply] using hq
    exact hq'.trans (congrArg (fun x => M10 x (RE (Tv n) 0 q)) haq)
  have hfb2_pos (k : ℕ) (hk0 : 0 < k) (hks : k ≤ s) : GenSlotConv μ d 1 2 fb k := by
    obtain ⟨vL, VL, hvL, hvL_ae⟩ := gen_exact_order_product_convergence μ d 1 0 s k hk0 hks B
      fa (fun n j => RE (Tv n) j) hfa0 hv0 hfa2 hv2 hfa4 hv4
    refine ⟨vL, VL, hvL, fun n => (hvL_ae n).trans (Eventually.of_forall fun q => (hb_slots n k q).symm)⟩
  have hfb4 (k : ℕ) (hk0 : 0 < k) (hks : k < s) : GenSlotConv μ d 1 4 fb k := by
    obtain ⟨v0, V0, hv0_lim, hv0_ae⟩ := hfb2_pos k hk0 (by omega)
    obtain ⟨v1, V1, hv1_lim, hv1_ae⟩ := hfb2_pos (k + 1) (by omega) (by omega)
    have h0m (n : ℕ) : MemLp (RE (bSeq n) k) 2 μ := (Lp.memLp (v0 n)).ae_eq (hv0_ae n)
    have h1m (n : ℕ) : MemLp (RE (bSeq n) (k + 1)) 2 μ := (Lp.memLp (v1 n)).ae_eq (hv1_ae n)
    have h0eq (n : ℕ) : (h0m n).toLp (RE (bSeq n) k) = v0 n :=
      Lp.ext ((h0m n).coeFn_toLp.trans (hv0_ae n).symm)
    have h1eq (n : ℕ) : (h1m n).toLp (RE (bSeq n) (k + 1)) = v1 n :=
      Lp.ext ((h1m n).coeFn_toLp.trans (hv1_ae n).symm)
    exact end_tensor_L4_tendsto_of_L2 S hGeom 1 k bSeq hb_sm h0m h1m V0 V1
      (hv0_lim.congr fun n => (h0eq n).symm) (hv1_lim.congr fun n => (h1eq n).symm)
  have hProd2 (n : ℕ) := smooth_end_product_has_actual_ordered_slots S 0 1 (Tu n) (bSeq n) (uSeq n).property.2.1 (hb_sm n)
  let cSeq (n : ℕ) := (hProd2 n).choose
  have hc_sm (n : ℕ) : CovariantSobolev.SmoothTensor F (cSeq n) := (hProd2 n).choose_spec.1
  have hc_val (n : ℕ) := (hProd2 n).choose_spec.2.1
  have hc_slots (n : ℕ) := (hProd2 n).choose_spec.2.2
  let fc : GenEndSeq d 1 P := fun n k => RE (cSeq n) k
  let M01 := end_tensor_read_product 0 1 d B splitNil
  have hc0_eq (n : ℕ) (q : P) : fc n 0 q = M01 (RE (Tu n) 0 q) (RE (bSeq n) 0 q) := by
    have h0 := hc_slots n 0 q
    change RE (cSeq n) 0 q = M01 (RE (Tu n) 0 q) (RE (bSeq n) 0 q) + 0 at h0
    exact h0.trans (add_zero _)
  have hfc2_zero : GenSlotConv μ d 1 2 fc 0 := by
    obtain ⟨Cu, Uu, hCu, hUu_m, hfu_m, hUu_b, hfu_b, hfu_lim⟩ := hu0
    obtain ⟨vb, Vb, hvb_lim, hvb_ae⟩ := hfb2_zero
    refine ⟨fun n => bounded_factor_l2 μ M01 (RE (Tu n) 0) (hfu_m n) Cu hCu (hfu_b n) (vb n),
      bounded_factor_l2 μ M01 Uu hUu_m Cu hCu hUu_b Vb,
      bounded_factor_tendsto μ M01 (fun n => RE (Tu n) 0) Uu hfu_m hUu_m Cu hCu hfu_b hUu_b
        hfu_lim vb Vb hvb_lim, ?_⟩
    intro n
    filter_upwards [bounded_factor_read μ M01 (RE (Tu n) 0) (hfu_m n) Cu hCu (hfu_b n) (vb n),
      hvb_ae n] with q hq hbq
    rw [hc0_eq n q]
    exact hq.trans (congrArg (M01 (RE (Tu n) 0 q)) hbq)
  have hfc2 (j : Fin (s + 1)) : GenSlotConv μ d 1 2 fc j.val := by
    by_cases hj0 : j.val = 0
    · rw [hj0]; exact hfc2_zero
    · obtain ⟨vL, VL, hvL, hvL_ae⟩ := gen_exact_order_product_convergence μ d 0 1 s j.val
        (by omega) (Nat.le_of_lt_succ j.isLt) B (fun n k => RE (Tu n) k) fb
        hu0 hfb0 hu2 hfb2_pos hu4 hfb4
      exact ⟨vL, VL, hvL, fun n => (hvL_ae n).trans (Eventually.of_forall fun q => (hc_slots n j.val q).symm)⟩
  choose wSeq hw_val hw_bnd using fun n => hCoreBound (uSeq n) a
  have hc_eq (n : ℕ) : cSeq n = adjointToEndTensor E (wSeq n).val.val := by
    rw [hw_val n]
    exact two_step_end_conj_eq S (uSeq n).val a.val.val (bSeq n) (cSeq n) (hb_val n) (hc_val n)
  have hSlotCauchy (j : Fin (s + 1)) : CauchySeq (fun n => (Jt (wSeq n)).ofLp j) := by
    obtain ⟨Vj, Lj, hVj, hVj_ae⟩ := hfc2 j
    have hDistEq (n m : ℕ) :
        ‖(Jt (wSeq n)).ofLp j - (Jt (wSeq m)).ofLp j‖ = ‖Vj n - Vj m‖ := by
      let wDiff : CoreA := core_add E J S.atlas g μ Aref Dref 1 s (wSeq n)
        (core_smul E J S.atlas g μ Aref Dref 1 s (-1) (wSeq m))
      have hJtDiff : Jt wDiff = Jt (wSeq n) - Jt (wSeq m) := by
        dsimp only [Jt, wDiff]
        rw [jetMap_add, jetMap_smul, neg_one_smul, ← sub_eq_add_neg]
      have hEndDiff : adjointToEndTensor E wDiff.val.val = cSeq n - cSeq m := by
        rw [hc_eq n, hc_eq m]
        funext q
        apply ContinuousMultilinearMap.ext
        intro w
        change ((wSeq n).val.val q w + (-1 : ℝ) • (wSeq m).val.val q w).val =
          ((wSeq n).val.val q w).val - ((wSeq m).val.val q w).val
        simp only [Submodule.coe_add, neg_one_smul, Submodule.coe_neg, sub_eq_add_neg]
      obtain ⟨hSub, hSubEq⟩ := smoothEndJetTensor_sub S 1 (cSeq n) (cSeq m) (hc_sm n) (hc_sm m)
      have hNormEq (q : P) :
          ‖RA wDiff.val.val j.val q‖ = ‖RE (cSeq n) j.val q - RE (cSeq m) j.val q‖ := by
        have h1 := adjoint_end_weightedJet_norm_eq E J H g Aref Dref D wDiff.val.val wDiff.val.property.1 j.val q
        have h2 : RE (adjointToEndTensor E wDiff.val.val) j.val q =
            RE (cSeq n) j.val q - RE (cSeq m) j.val q := by
          rw [hEndDiff]
          exact congrFun (hSubEq j.val).2 q
        rw [h1]
        change ‖RE (adjointToEndTensor E wDiff.val.val) j.val q‖ = _
        rw [h2]
      have hAeNorm : ∀ᵐ q ∂μ, ‖((Jt (wSeq n)).ofLp j - (Jt (wSeq m)).ofLp j) q‖ =
          ‖(Vj n - Vj m) q‖ := by
        have hDiffOfLp : (Jt (wSeq n)).ofLp j - (Jt (wSeq m)).ofLp j = (Jt wDiff).ofLp j := by
          rw [hJtDiff]; rfl
        rw [hDiffOfLp]
        filter_upwards [(wDiff.val.property.2 j).coeFn_toLp, Lp.coeFn_sub (Vj n) (Vj m),
          hVj_ae n, hVj_ae m] with q hq hsub hn hm
        change ‖((wDiff.val.property.2 j).toLp (RA wDiff.val.val j.val)) q‖ = ‖(Vj n - Vj m) q‖
        rw [hq, hsub, Pi.sub_apply, hn, hm, hNormEq q]
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      rw [← eLpNorm_norm (f := ⇑((Jt (wSeq n)).ofLp j - (Jt (wSeq m)).ofLp j)),
        ← eLpNorm_norm (f := ⇑(Vj n - Vj m))]
      · exact eLpNorm_congr_ae hAeNorm
      · exact Lp.aestronglyMeasurable (Vj n - Vj m)
      · exact Lp.aestronglyMeasurable ((Jt (wSeq n)).ofLp j - (Jt (wSeq m)).ofLp j)
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hVj.cauchySeq ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm, hDistEq n m, ← dist_eq_norm]
    exact hN n hn m hm
  have hCauchy : CauchySeq (fun n => Jt (wSeq n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hε' : 0 < ε / ((s : ℝ) + 1) := div_pos hε (by positivity)
    choose N hN using fun j : Fin (s + 1) => Metric.cauchySeq_iff.mp (hSlotCauchy j) (ε / ((s : ℝ) + 1)) hε'
    let Nmax : ℕ := Finset.univ.sup N
    refine ⟨Nmax, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    calc
      ‖Jt (wSeq n) - Jt (wSeq m)‖ ≤ ∑ j : Fin (s + 1), ‖(Jt (wSeq n) - Jt (wSeq m)).ofLp j‖ :=
        piLp_two_norm_le_sum _
      _ < ∑ _j : Fin (s + 1), (ε / ((s : ℝ) + 1)) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro j _
        have hnj : N j ≤ n := (Finset.le_sup (Finset.mem_univ j)).trans hn
        have hmj : N j ≤ m := (Finset.le_sup (Finset.mem_univ j)).trans hm
        change ‖(Jt (wSeq n)).ofLp j - (Jt (wSeq m)).ofLp j‖ < _
        simpa only [dist_eq_norm] using hN j n hnj m hmj
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
  obtain ⟨zRaw, hzRaw⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hzMem : zRaw ∈ (X : Set (ASDDomains.JetSpace μ 1 s)) := by
    rw [hX]
    exact isClosed_closure.mem_of_tendsto hzRaw
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (wSeq n)))
  let z : X := ⟨zRaw, hzMem⟩
  refine ⟨z, ?_, ?_⟩
  · have hPosU : Tendsto (fun n => σ (uSeq n)) atTop (𝓝 u.val.2) :=
      (continuous_snd.tendsto u.val).comp huSeq
    have hPosV : Tendsto (fun n => σ (vSeq n)) atTop (𝓝 (inv u).val.2) :=
      (continuous_snd.tendsto (inv u).val).comp hvSeq
    have hRhs : Tendsto (fun n => K_tot * (1 + ‖σ (uSeq n)‖) * (1 + ‖σ (vSeq n)‖) * ‖Jt a‖) atTop
        (𝓝 (K_tot * (1 + ‖u.val.2‖) * (1 + ‖(inv u).val.2‖) * ‖Jt a‖)) :=
      (((tendsto_const_nhds.mul (tendsto_const_nhds.add hPosU.norm)).mul
        (tendsto_const_nhds.add hPosV.norm)).mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hzRaw.norm hRhs (Eventually.of_forall hw_bnd)
  · have h0Lp : Tendsto (fun n => (Jt (wSeq n)).ofLp 0) atTop (𝓝 (z.val.ofLp 0)) :=
      ((PiLp.continuous_apply 2 _ (0 : Fin (s + 1))).tendsto zRaw).comp hzRaw
    obtain ⟨ns, hns, h0ae⟩ := (tendstoInMeasure_of_tendsto_Lp h0Lp).exists_seq_tendsto_ae
    have hRawW (n : ℕ) : ∀ᵐ q ∂μ, (Jt (wSeq n)).ofLp 0 q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
          ASDDomains.coefficientBasis ((wSeq n).val.val q) := by
      filter_upwards [((wSeq n).val.property.2 (0 : Fin (s + 1))).coeFn_toLp] with q hq
      change ((wSeq n).val.property.2 (0 : Fin (s + 1))).toLp _ q = _
      rw [hq]
      apply PiLp.ext; intro i
      let dirs (l : Fin 1) := CovariantSobolev.metricFrame g q (i.1 l)
      have hDir : (fun l => FiberBundle.extend (Model 4) (dirs l) q) = dirs :=
        funext fun l => FiberBundle.extend_apply_self _ _
      simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt, one_mul,
        CFCMetricReadout.originalTensorReadout_full_value]
      change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
          ((wSeq n).val.val q (fun l => FiberBundle.extend (Model 4) (dirs l) q)) i.2 =
        CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
          ((wSeq n).val.val q dirs) i.2
      rw [hDir]
    have hPtLim (q : P) :=
      conj_core_pointwise_readout_tendsto S u (inv u) (hInv u) uSeq vSeq huSeq hvSeq
        (fun n => coreInverse_val S (uSeq n)) a.val.val (fun n => (wSeq n).val.val) hw_val q
    filter_upwards [h0ae, ae_all_iff.mpr hRawW] with q hqLim hqRaw
    have h1 : Tendsto (fun n => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
          ASDDomains.coefficientBasis ((wSeq (ns n)).val.val q))
        atTop (𝓝 (z.val.ofLp 0 q)) :=
      hqLim.congr fun n => hqRaw (ns n)
    exact tendsto_nhds_unique (X := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1))
      h1 ((hPtLim q).comp hns.tendsto_atTop)

private theorem gauge_conjugation_equiv
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let AdjMap := ad →L[ℝ] ad
    let EM := ASDWeightedGauge.EndModel
    let EF := ASDWeightedGauge.EndFiber E
    let s := S.order
    let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd s
    S.GeometryConditions →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
    ∀ (q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s),
      ∃ tabAll : S.Gauge → (X ≃L[ℝ] X),
        ∀ (u : S.Gauge) (x : X),
          ∀ᵐ q ∂μ, (tabAll u x).val.ofLp 0 q =
            CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
              ASDDomains.coefficientBasis
              ((conjAdjointFiber E (gm u) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                (pointTensorOfReadout E J g q 1 (x.val.ofLp 0 q))) := by
  classical
  intro G P E J H g Aref Dref μ ad Tan TanMap AdjMap EM EF s gm
    hGeom hTan hAdj hEnd q₀ X hX
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let b_ad := ASDDomains.coefficientBasis
  let r_ad := ASDDomains.coefficientDimension
  let CoreA := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 s
  let Jt := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 s
  let C := AdjointCoreSubspace.coreJetSubmodule E J S.atlas g μ Aref Dref 1 s
  let Z_ad := EuclideanSpace ℝ (TensorHSReadout.Index 4 r_ad 1)
  let R_ad (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b_ad
  obtain ⟨lift4, _one, inv, _mul, h4, _hOne, hInv, _hMul, hFaith⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hGeom hTan hEnd
  obtain ⟨K_tot, hK_tot, hCoreLim⟩ :=
    gauge_conjugation_on_core S hGeom hTan hAdj hEnd q₀ X hX inv hInv hFaith lift4 h4
  choose Lcore hLcore_bnd hLcore_zero using hCoreLim
  have hC : (C : Set (ASDDomains.JetSpace μ 1 s)) = Set.range Jt :=
    AdjointCoreSubspace.coreJetSubmodule_carrier E J S.atlas g μ Aref Dref 1 s
  have hClosure : (X : Set (ASDDomains.JetSpace μ 1 s)) = closure (C : Set _) := by
    rw [hX, hC]; rfl
  have hClosedX : IsClosed (X : Set (ASDDomains.JetSpace μ 1 s)) := by
    rw [hClosure]; exact isClosed_closure
  letI : CompleteSpace X := hClosedX.completeSpace_coe
  have hsub : C ≤ X := fun a ha => by
    change a ∈ (X : Set _)
    rw [hClosure]
    exact subset_closure ha
  let inc : C →L[ℝ] X := (Submodule.inclusion hsub).mkContinuous 1
    (fun a => by change ‖a.val‖ ≤ 1 * ‖a.val‖; rw [one_mul])
  let enc (x : X) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s :=
    ⟨x.val, by rw [← hX]; exact x.property⟩
  have hZeroInj {x y : X} (h : x.val.ofLp 0 = y.val.ofLp 0) : x = y := by
    have he := AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 s hGeom.volume
    have h0 : ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 s (enc x) =
        ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 s (enc y) := h
    exact Subtype.ext (congrArg (fun a : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s => a.val) (he h0))
  let conjRead (g_cont : ASDWeightedGauge.ContinuousGauge E) (q : P) : Z_ad →L[ℝ] Z_ad :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z =>
          R_ad q ((conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (pointTensorOfReadout E J g q 1 z))
        map_add' := fun z₁ z₂ => by
          rw [map_add]
          have h : (conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (pointTensorOfReadout E J g q 1 z₁ + pointTensorOfReadout E J g q 1 z₂) =
            (conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (pointTensorOfReadout E J g q 1 z₁) +
            (conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (pointTensorOfReadout E J g q 1 z₂) := by
            apply ContinuousMultilinearMap.ext; intro v; exact map_add (conjAdjointFiber E g_cont q) _ _
          rw [h, map_add]
        map_smul' := fun c z => by
          rw [map_smul]
          have h : (conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (c • pointTensorOfReadout E J g q 1 z) =
            c • (conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (pointTensorOfReadout E J g q 1 z) := by
            apply ContinuousMultilinearMap.ext; intro v; exact map_smul (conjAdjointFiber E g_cont q) c _
          rw [h, map_smul]; rfl }
  have hConjReadTensor (g_cont : ASDWeightedGauge.ContinuousGauge E) (q : P)
      (T : ASDAdjoint.CovariantTensor E 1) :
      conjRead g_cont q (R_ad q (T q)) = R_ad q (conjAdjointTensor E g_cont T q) := by
    change R_ad q ((conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      (pointTensorOfReadout E J g q 1 (R_ad q (T q)))) = _
    rw [pointTensor_readout E J g q 1 (T q)]
    rfl
  have hConjReadInv (g_cont : ASDWeightedGauge.ContinuousGauge E) (q : P) (z : Z_ad) :
      conjRead (ASDWeightedGauge.ContinuousGauge.inverse E g_cont) q (conjRead g_cont q z) = z := by
    change R_ad q ((conjAdjointFiber E (ASDWeightedGauge.ContinuousGauge.inverse E g_cont) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      (pointTensorOfReadout E J g q 1 (R_ad q
        ((conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (pointTensorOfReadout E J g q 1 z))))) = z
    rw [pointTensor_readout E J g q 1]
    have hId : (conjAdjointFiber E (ASDWeightedGauge.ContinuousGauge.inverse E g_cont) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (pointTensorOfReadout E J g q 1 z)) = pointTensorOfReadout E J g q 1 z := by
      apply ContinuousMultilinearMap.ext; intro v
      apply Subtype.ext; apply ContinuousLinearMap.ext; intro t
      change ((g_cont.map q).symm ((g_cont.map q) (ASDAdjoint.AdjointFiber.toEnd _
        (pointTensorOfReadout E J g q 1 z v) ((g_cont.map q).symm ((g_cont.map q) t))))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [hId, readout_pointTensor E J g q 1 z]
  have hConjReadInv' (g_cont : ASDWeightedGauge.ContinuousGauge E) (q : P) (z : Z_ad) :
      conjRead g_cont q (conjRead (ASDWeightedGauge.ContinuousGauge.inverse E g_cont) q z) = z := by
    change R_ad q ((conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      (pointTensorOfReadout E J g q 1 (R_ad q
        ((conjAdjointFiber E (ASDWeightedGauge.ContinuousGauge.inverse E g_cont) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (pointTensorOfReadout E J g q 1 z))))) = z
    rw [pointTensor_readout E J g q 1]
    have hId : (conjAdjointFiber E g_cont q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((conjAdjointFiber E (ASDWeightedGauge.ContinuousGauge.inverse E g_cont) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (pointTensorOfReadout E J g q 1 z)) = pointTensorOfReadout E J g q 1 z := by
      apply ContinuousMultilinearMap.ext; intro v
      apply Subtype.ext; apply ContinuousLinearMap.ext; intro t
      change ((g_cont.map q) ((g_cont.map q).symm (ASDAdjoint.AdjointFiber.toEnd _
        (pointTensorOfReadout E J g q 1 z v) ((g_cont.map q) ((g_cont.map q).symm t))))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [hId, readout_pointTensor E J g q 1 z]
  have hCoreZeroEq (u : S.Gauge) (a : CoreA) :
      ∀ᵐ q ∂μ, (Lcore u a).val.ofLp 0 q = conjRead (gm u) q ((Jt a).ofLp 0 q) := by
    filter_upwards [hLcore_zero u a, (a.val.property.2 (0 : Fin (s + 1))).coeFn_toLp] with q hq haq
    have ha0 : (Jt a).ofLp 0 q = R_ad q (a.val.val q) := by
      change (a.val.property.2 (0 : Fin (s + 1))).toLp _ q = _
      rw [haq]
      apply PiLp.ext; intro i
      let dirs (l : Fin 1) := CovariantSobolev.metricFrame g q (i.1 l)
      have hDir : (fun l => FiberBundle.extend (Model 4) (dirs l) q) = dirs :=
        funext fun l => FiberBundle.extend_apply_self _ _
      simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt, one_mul, R_ad,
        CFCMetricReadout.originalTensorReadout_full_value]
      change CovariantSobolev.metricFiberCoefficient ad b_ad q
          (a.val.val q (fun l => FiberBundle.extend (Model 4) (dirs l) q)) i.2 =
        CovariantSobolev.metricFiberCoefficient ad b_ad q (a.val.val q dirs) i.2
      rw [hDir]
    rw [hq, ha0]
    exact (hConjReadTensor (gm u) q a.val.val).symm
  let cv (a : C) : CoreA := Classical.choose (show ∃ v : CoreA, Jt v = a.val by
    have ha : a.val ∈ (C : Set _) := a.property; rw [hC] at ha; exact ha)
  have hcv (a : C) : Jt (cv a) = a.val := Classical.choose_spec (show ∃ v : CoreA, Jt v = a.val by
    have ha : a.val ∈ (C : Set _) := a.property; rw [hC] at ha; exact ha)
  have hSameCore (u : S.Gauge) (a₁ a₂ : CoreA) (h : Jt a₁ = Jt a₂) : Lcore u a₁ = Lcore u a₂ := by
    apply hZeroInj
    apply Lp.ext
    filter_upwards [hCoreZeroEq u a₁, hCoreZeroEq u a₂] with q h1 h2
    rw [h1, h2, h]
  have hBuildOp (u : S.Gauge) :
      ∃ op : X →L[ℝ] X,
        (∀ a : CoreA, op ⟨Jt a, by change Jt a ∈ (X : Set _); rw [hClosure, hC]; exact subset_closure ⟨a, rfl⟩⟩ = Lcore u a) := by
    let Mu : ℝ := K_tot * (1 + ‖u.val.2‖) * (1 + ‖(inv u).val.2‖)
    have hMu : 0 ≤ Mu := by dsimp [Mu]; positivity
    let Lu : C →ₗ[ℝ] X :=
      { toFun := fun a => Lcore u (cv a)
        map_add' := fun a₁ a₂ => by
          apply hZeroInj
          apply Lp.ext
          filter_upwards [hCoreZeroEq u (cv (a₁ + a₂)), hCoreZeroEq u (cv a₁), hCoreZeroEq u (cv a₂),
            Lp.coeFn_add ((Lcore u (cv a₁)).val.ofLp 0) ((Lcore u (cv a₂)).val.ofLp 0),
            Lp.coeFn_add (a₁.val.ofLp 0) (a₂.val.ofLp 0)] with q h12 h1 h2 hLadd haadd
          rw [h12, hcv (a₁ + a₂)]
          change conjRead (gm u) q ((a₁.val.ofLp 0 + a₂.val.ofLp 0) q) =
            ((Lcore u (cv a₁)).val.ofLp 0 + (Lcore u (cv a₂)).val.ofLp 0) q
          rw [haadd, hLadd, Pi.add_apply, Pi.add_apply, map_add, h1, h2, hcv a₁, hcv a₂]
        map_smul' := fun c a => by
          apply hZeroInj
          apply Lp.ext
          filter_upwards [hCoreZeroEq u (cv (c • a)), hCoreZeroEq u (cv a),
            Lp.coeFn_smul c ((Lcore u (cv a)).val.ofLp 0),
            Lp.coeFn_smul c (a.val.ofLp 0)] with q hca ha hLsm hasm
          rw [hca, hcv (c • a)]
          change conjRead (gm u) q ((c • a.val.ofLp 0) q) = (c • (Lcore u (cv a)).val.ofLp 0) q
          rw [hasm, hLsm, Pi.smul_apply, Pi.smul_apply, map_smul]
          rw [hcv a] at ha
          exact congrArg (c • ·) ha.symm }
    obtain ⟨op, hop, _⟩ := extend_core_point_read C X hClosure inc (fun _ => rfl) Lu Mu hMu (fun a => by
      change ‖Lcore u (cv a)‖ ≤ Mu * ‖a.val‖
      rw [← hcv a]
      exact hLcore_bnd u (cv a))
    refine ⟨op, fun a => ?_⟩
    let aC : C := ⟨Jt a, by change Jt a ∈ (C : Set _); rw [hC]; exact ⟨a, rfl⟩⟩
    have hEq := hop aC
    exact hEq.trans (hSameCore u (cv aC) a (hcv aC))
  choose conjOp hConjOpCore using hBuildOp
  have hConjZero (u : S.Gauge) (x : X) :
      ∀ᵐ q ∂μ, (conjOp u x).val.ofLp 0 q = conjRead (gm u) q (x.val.ofLp 0 q) := by
    have hx : x.val ∈ closure (Set.range Jt) := by rw [← hC, ← hClosure]; exact x.property
    obtain ⟨v, hv⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha using hv.1
    let xn (n : ℕ) : X := ⟨v n, by
      change v n ∈ (X : Set _)
      rw [hClosure, hC]
      exact subset_closure (hv.1 n)⟩
    have hxn_eq (n : ℕ) : xn n = ⟨Jt (a n), by
        change Jt (a n) ∈ (X : Set _)
        rw [hClosure, hC]
        exact subset_closure ⟨a n, rfl⟩⟩ := Subtype.ext (ha n).symm
    have ht : Tendsto xn atTop (𝓝 x) :=
      Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr hv.2
    have htOp : Tendsto (fun n => conjOp u (xn n)) atTop (𝓝 (conjOp u x)) :=
      ((conjOp u).continuous.tendsto x).comp ht
    let proj : X →L[ℝ] Lp Z_ad 2 μ := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (s + 1))).comp X.subtypeL
    have hlp1 : Tendsto (fun n => proj (xn n)) atTop (𝓝 (proj x)) :=
      (proj.continuous.tendsto x).comp ht
    obtain ⟨ns₁, hns₁, hpt1⟩ := (tendstoInMeasure_of_tendsto_Lp hlp1).exists_seq_tendsto_ae
    have hlp2 : Tendsto (fun n => proj (conjOp u (xn (ns₁ n)))) atTop (𝓝 (proj (conjOp u x))) :=
      ((proj.continuous.tendsto (conjOp u x)).comp htOp).comp hns₁.tendsto_atTop
    obtain ⟨ns₂, hns₂, hpt2⟩ := (tendstoInMeasure_of_tendsto_Lp hlp2).exists_seq_tendsto_ae
    have hEach (n : ℕ) : ∀ᵐ q ∂μ, (conjOp u (xn n)).val.ofLp 0 q = conjRead (gm u) q ((xn n).val.ofLp 0 q) := by
      rw [hxn_eq n, hConjOpCore u (a n)]
      exact hCoreZeroEq u (a n)
    filter_upwards [hpt1, hpt2, ae_all_iff.mpr hEach] with q hq1 hq2 hqAll
    have hlim1 : Tendsto (fun n => conjRead (gm u) q ((xn (ns₁ (ns₂ n))).val.ofLp 0 q))
        atTop (𝓝 (conjRead (gm u) q (x.val.ofLp 0 q))) :=
      ((conjRead (gm u) q).continuous.tendsto _).comp (hq1.comp hns₂.tendsto_atTop)
    have hlim2 : Tendsto (fun n => conjRead (gm u) q ((xn (ns₁ (ns₂ n))).val.ofLp 0 q))
        atTop (𝓝 ((conjOp u x).val.ofLp 0 q)) :=
      hq2.congr fun n => hqAll (ns₁ (ns₂ n))
    exact tendsto_nhds_unique (X := Z_ad) hlim2 hlim1
  have hLeftInv (u : S.Gauge) (x : X) : conjOp (inv u) (conjOp u x) = x := by
    apply hZeroInj
    apply Lp.ext
    filter_upwards [hConjZero (inv u) (conjOp u x), hConjZero u x] with q h1 h2
    rw [h1, h2]
    dsimp only [gm]
    rw [hInv u, hConjReadInv]
  have hRightInv (u : S.Gauge) (x : X) : conjOp u (conjOp (inv u) x) = x := by
    apply hZeroInj
    apply Lp.ext
    filter_upwards [hConjZero u (conjOp (inv u) x), hConjZero (inv u) x] with q h1 h2
    rw [h1, h2]
    dsimp only [gm]
    rw [hInv u, hConjReadInv']
  let tabAll (u : S.Gauge) : X ≃L[ℝ] X :=
    { toLinearEquiv :=
        { toFun := conjOp u
          invFun := conjOp (inv u)
          left_inv := hLeftInv u
          right_inv := hRightInv u
          map_add' := map_add (conjOp u)
          map_smul' := map_smul (conjOp u) }
      continuous_toFun := (conjOp u).continuous
      continuous_invFun := (conjOp (inv u)).continuous }
  exact ⟨tabAll, hConjZero⟩

end GaugeConjugationOperator

/-! ## Section 5: Main public theorem matching the exact AGY86 contract -/

private theorem stabilizer_action_on_chart_intertwines
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let s := S.order
    let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd s
    let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ s J S.reference Dref S.nativeEnd (fun _ => 1)
    ∀ (Ah : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (A : S.Solution) (aRef : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s - 1) (fun _ => 1) A.val aRef →
      let Stab := {u : S.Gauge // inter u A.val A.val}
      ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
        (readAh : Ah → ASDAdjoint.CovariantTensor E 1)
        (incl : Ah → S.Configuration)
        (tabAll : S.Gauge → (Ah ≃L[ℝ] Ah)),
        (∀ x, (encAh x).val = x.val) →
        (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s S.weight (encAh x) (readAh x)) →
        (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s - 1) (fun _ => 1) (incl x) (aRef + readAh x)) →
        (∀ (u : S.Gauge) (x : Ah), ∀ᵐ q ∂μ, (tabAll u x).val.ofLp 0 q =
          CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
            ASDDomains.coefficientBasis
            ((conjAdjointFiber E (gm u) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (pointTensorOfReadout E J g q 1 (x.val.ofLp 0 q)))) →
        (∀ (h : Stab) (x : Ah), ∀ᵐ q ∂μ, ∀ (v : TangentSpace (𝓡 4) q) (t : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (readAh (tabAll h.val x) q ![v]) t =
            (gm h.val).map q
              (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((gm h.val).map q).symm t))) ∧
        (∀ (h : Stab) (x : Ah), inter h.val (incl x) (incl (tabAll h.val x))) := by
  classical
  intro G P E J H g Aref Dref μ ad s gm inter
    Ah A aRef hRef Stab encAh readAh incl tabAll hEncAhVal hRealAh hInclReal hTabZero
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let b_ad := ASDDomains.coefficientBasis
  have hRval (T : ASDAdjoint.CovariantTensor E 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) T q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b_ad (T q) := by
    apply PiLp.ext; intro i
    simp only [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value, one_mul]
  have hCond2 (h : {u : S.Gauge // inter u A.val A.val}) (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : TangentSpace (𝓡 4) q) (t : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (tabAll h.val x) q ![v]) t =
          (gm h.val).map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((gm h.val).map q).symm t)) := by
    filter_upwards [hRealAh x, hRealAh (tabAll h.val x), hTabZero h.val x] with q hRx hRtx hTz
    change CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) (readAh x) q =
      S.weight q • (encAh x).val.ofLp 0 q at hRx
    change CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) (readAh (tabAll h.val x)) q =
      S.weight q • (encAh (tabAll h.val x)).val.ofLp 0 q at hRtx
    rw [hEncAhVal, hRval] at hRx hRtx
    have hEqRead :
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b_ad
          (readAh (tabAll h.val x) q) =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b_ad
          (conjAdjointTensor E (gm h.val) (readAh x) q) := by
      rw [hRtx, hTz]
      let Lq := (conjAdjointFiber E (gm h.val) q).toContinuousLinearEquiv.toContinuousLinearMap
      have hsm : Lq.compContinuousMultilinearMap (pointTensorOfReadout E J g q 1 (S.weight q • x.val.ofLp 0 q)) =
          S.weight q • Lq.compContinuousMultilinearMap (pointTensorOfReadout E J g q 1 (x.val.ofLp 0 q)) := by
        rw [map_smul]
        apply ContinuousMultilinearMap.ext; intro v
        exact map_smul (conjAdjointFiber E (gm h.val) q) (S.weight q) _
      have hsmR :=
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b_ad).map_smul
          (S.weight q) (Lq.compContinuousMultilinearMap (pointTensorOfReadout E J g q 1 (x.val.ofLp 0 q)))
      rw [← hsmR, ← hsm, ← hRx, pointTensor_readout E J g q 1 (readAh x q)]
      rfl
    have hEqTensor : readAh (tabAll h.val x) q = conjAdjointTensor E (gm h.val) (readAh x) q :=
      (originalTensorReadout_bijective E J g q 1).1 hEqRead
    intro v t
    rw [hEqTensor]
    exact conjAdjointFiber_toEnd E (gm h.val) q (readAh x q ![v]) t
  refine ⟨hCond2, ?_⟩
  intro h x
  obtain ⟨a₁, a₂, T, h₁, h₂, hJet, hm, hEq⟩ := h.property
  have hSame (a' : ASDAdjoint.CovariantTensor E 1)
      (ha' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s - 1) (fun _ => 1) A.val a') :
      ∀ᵐ q ∂μ, a' q = aRef q := by
    filter_upwards [ha', hRef] with q hq1 hq2
    have hq : CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) a' q =
        CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) aRef q :=
      hq1.trans hq2.symm
    rw [hRval, hRval] at hq
    exact (originalTensorReadout_bijective E J g q 1).1 hq
  refine ⟨aRef + readAh x, aRef + readAh (tabAll h.val x), T, hInclReal x, hInclReal (tabAll h.val x), hJet, hm, ?_⟩
  intro hm'
  filter_upwards [hSame a₁ h₁, hSame a₂ h₂, hEq hm', hCond2 h x] with q hq1 hq2 hqE hqC
  intro v w
  have hqE' := hqE v w
  rw [hq1, hq2] at hqE'
  have hfv : (fun _ : Fin 1 => v) = ![v] := by
    funext i; fin_cases i; rfl
  have hqC' := hqC v (h.val.val.1.map q w)
  change ASDAdjoint.AdjointFiber.toEnd _ (readAh (tabAll h.val x) q ![v]) (h.val.val.1.map q w) =
    h.val.val.1.map q
      (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) ((h.val.val.1.map q).symm (h.val.val.1.map q w))) at hqC'
  rw [ContinuousLinearEquiv.symm_apply_apply, ← hfv] at hqC'
  have hAdd1 : ASDAdjoint.AdjointFiber.toEnd _ ((aRef + readAh (tabAll h.val x)) q (fun _ => v))
        (h.val.val.1.map q w) =
      ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => v)) (h.val.val.1.map q w) +
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (tabAll h.val x) q (fun _ => v)) (h.val.val.1.map q w) := rfl
  have hAdd2 : ASDAdjoint.AdjointFiber.toEnd _ ((aRef + readAh x) q (fun _ => v)) w =
      ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => v)) w +
        ASDAdjoint.AdjointFiber.toEnd _ (readAh x q (fun _ => v)) w := rfl
  have h1 := (congrArg (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) w + ·) hAdd1).trans
    (add_assoc _ _ _).symm
  have h2 := (congrArg (h.val.val.1.map q) hAdd2).trans ((h.val.val.1.map q).map_add _ _)
  exact h1.trans ((congrArg₂ (· + ·) hqE' hqC').trans h2.symm)

private theorem and19_append
    {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 Q : Prop}
    (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ P19)
    (hq : Q) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ P19 ∧ Q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hq⟩

set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 2000000
theorem the_original_weak_stabilizer_acts_on_the_same_weighted_high_chart :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  (let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    let EM := ASDWeightedGauge.EndModel;
    let EF := ASDWeightedGauge.EndFiber E;
    ∀ a : P,
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EF a).symmL ℝ q)) ∧
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EF a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EF q).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    ∀ ζ : Tensor 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : Tan q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ (region false) then Real.smoothTransition (readTime false q-2) else 0;
      let cR : Tensor 0 := fun q => χ q • ζ q;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
        (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
        let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
          ⟨x.val,by
            change x.val ∈ Native p k
            rw [← hX p k]
            exact x.property⟩;
        let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Sob := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
        let Ah := X 1 s;
        let Xh := WithLp 2 (X 0 (s+1) × ℝ);
        ∀ (q₀ : P) (A : S.Solution) (aRef : Tensor 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
            (fun _ => 1) A.val aRef →
          CovariantSobolev.SmoothTensor ad aRef →
          ∀ A_smooth : ASDConfiguration.SmoothSU2Connection E,
            A_smooth.val.val = ASDAdjoint.addToConnection E Aref aRef →
          let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g μ Aref S.nativeEnd s;
          let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ s
            J S.reference Dref S.nativeEnd (fun _ => 1);
          let Stab := {u : S.Gauge // inter u A.val A.val};
          ∃ (encAh : Ah ≃ₜ Sob 1 s) (encXh : Xh → Sob 0 (s+1))
            (readAh : Ah → Tensor 1) (readDh : Xh → Tensor 0)
            (cartan : Xh →L[ℝ] ℝ) (Wphi : Ah →L[ℝ] X 1 (s-1))
            (incl : Ah → S.Configuration),
            (∀ x, (encAh x).val = x.val) ∧
            Continuous encXh ∧ (∀ d, (encXh d).val = (WithLp.ofLp d).1.val) ∧
            (∀ d, cartan d = (WithLp.ofLp d).2) ∧
            CovariantSobolev.SmoothTensor ad cR ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR ∧
            (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s
              S.weight (encAh x) (readAh x)) ∧
            (∀ d, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (s+1)
              S.weight (encXh d) (readDh d - cartan d • cR)) ∧
            (∀ d : Xh, Continuous (fun q : P =>
              (⟨q,readDh d q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))) ∧
            (∀ x y : Ah, ∀ t : ℝ, readAh (x+t•y) = readAh x+t•readAh y) ∧
            (∀ d e : Xh, ∀ t : ℝ, readDh (d+t•e) = readDh d+t•readDh e) ∧
            (∀ (a : Core 1 s) (x : Ah), x.val = coreJet 1 s a →
              readAh x = (fun q : P => S.weight q • a.val.val q) ∧
              ∃ v : Core 1 (s-1), (Wphi x).val = coreJet 1 (s-1) v ∧
                v.val.val = readAh x) ∧
            (∀ (a : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) a →
              ∀ c : ℝ, readDh (WithLp.toLp 2 (x,c)) =
                (fun q : P => S.weight q • a.val.val q) + c • cR) ∧
            Continuous incl ∧ Function.Injective incl ∧ incl 0 = A.val ∧
            (∀ x, (incl x).val = A.val.val + (Wphi x).val) ∧
            (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
              (fun _ => 1) (incl x) (aRef+readAh x)) ∧
            (∀ (d : Xh) (xlo : X 0 2) (T : Tensor 0),
              xlo.val.ofLp 0 = (WithLp.ofLp d).1.val.ofLp 0 → Phys 0 2 xlo T →
              (∀ᵐ q ∂μ, (readDh d - cartan d • cR) q = T q) ∧
              (Continuous (fun q : P => (⟨q,T q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) →
                readDh d - cartan d • cR = T)) ∧
            ∃ tab : Stab → (Ah ≃L[ℝ] Ah),
              (∀ h : Stab, ∃ hS : ASDConfiguration.SmoothGauge E,
                ASDWeightedGauge.ContinuousGauge.ofSmooth E hS = gm h.val ∧
                ASDConfiguration.Intertwines E hS A_smooth A_smooth) ∧
              (∀ (h : Stab) (x : Ah), ∀ᵐ q ∂μ, ∀ (v : Tan q) (t : E.Fiber q),
                ASDAdjoint.AdjointFiber.toEnd _ (readAh (tab h x) q ![v]) t =
                  (gm h.val).map q
                    (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((gm h.val).map q).symm t))) ∧
              ∀ (h : Stab) (x : Ah), inter h.val (incl x) (incl (tab h x)) := by
  intro K disk ν omega S G P
    E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off
    hGeom hRegular hPos hTan hAdj hEnd region readTime hOpen hDis hRegion hTime Tensor ζ hζ hζPar χ cR
    Jet Native Core coreJet X hX enc Phys s Sob Ah Xh q₀ A aRef hRef hRefSmooth A_smooth hAsmooth gm inter Stab
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI : MeasurableSpace P := borel P
  have hEnd1 (a : P) := (hEnd a).1
  have hStabSmooth :=
    (OriginalASDWeakStabilizerRecoversItsSmoothParallelLine.the_original_weak_stabilizer_is_the_same_smooth_parallel_gauge_and_line
      S hGeom hTan hEnd1 A_smooth A.val aRef ⟨hRef, hRefSmooth⟩ hAsmooth).1
  obtain ⟨tabAll, hTabZero⟩ :=
    gauge_conjugation_equiv S hGeom hTan hAdj hEnd1 q₀ (X 1 s) (hX 1 s)
  have hB1580 :=
    OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration.the_actual_high_native_chart_recovers_the_same_physical_reads_and_original_configuration
      S hGeom hRegular hPos hTan hAdj region readTime hOpen hDis hRegion hTime
      ζ hζ hζPar X hX q₀ A aRef hRef
  refine Exists.imp (fun encAh hB1 => ?_) hB1580
  refine Exists.imp (fun encXh hB2 => ?_) hB1
  refine Exists.imp (fun readAh hB3 => ?_) hB2
  refine Exists.imp (fun readDh hB4 => ?_) hB3
  refine Exists.imp (fun cartan hB5 => ?_) hB4
  refine Exists.imp (fun Wphi hB6 => ?_) hB5
  refine Exists.imp (fun incl hChart => ?_) hB6
  have hAct :=
    stabilizer_action_on_chart_intertwines S (X 1 s) A aRef hRef encAh readAh incl tabAll
      hChart.1 hChart.2.2.2.2.2.2.1 hChart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTabZero
  refine and19_append hChart ?_
  exact ⟨fun h => tabAll h.val, fun h => hStabSmooth h.val h.property, hAct.1, hAct.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
