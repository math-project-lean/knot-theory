import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

universe u

section SmoothnessAndJetHelpers

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem exists_compact_plateau_in_open
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (Q U : Set P), IsCompact Q → IsOpen U → Q ⊆ U →
      ∃ (H : Set P) (χ : P → ℝ),
        IsCompact H ∧ H ⊆ U ∧ Q ⊆ interior H ∧
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ H ∧
        ∀ q ∈ Q, ∀ᶠ y in 𝓝 q, χ y = 1 := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  intro Q U hQ hU hQU
  have hLoc (q : P) (hq : q ∈ Q) : ∃ V : Set P, IsCompact V ∧ q ∈ interior V ∧ V ⊆ U :=
    exists_compact_subset hU (hQU hq)
  choose V hVcomp hVint hVsub using hLoc
  have hCov' : Q ⊆ ⋃ q : Q, interior (V q.val q.property) := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hVint q hq⟩
  obtain ⟨F, hQF⟩ := hQ.elim_finite_subcover (fun q : Q => interior (V q.val q.property))
    (fun _ => isOpen_interior) hCov'
  let H : Set P := ⋃ q ∈ F, V q.val q.property
  have hHcomp : IsCompact H := F.isCompact_biUnion (fun q _ => hVcomp q.val q.property)
  have hHsub : H ⊆ U := iUnion₂_subset (fun q _ => hVsub q.val q.property)
  have hQint : Q ⊆ interior H := by
    intro q hq
    obtain ⟨a, haF, hqa⟩ := mem_iUnion₂.mp (hQF hq)
    exact interior_mono (subset_biUnion_of_mem (u := fun b : Q => V b.val b.property) haF) hqa
  obtain ⟨χMap, hOne, hZero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 4) (n := (⊤ : ℕ∞)) hQ.isClosed hQint
  refine ⟨H, χMap, hHcomp, hHsub, hQint, χMap.contMDiff, ?_, ?_⟩
  · apply closure_minimal _ hHcomp.isClosed
    intro x hx
    by_contra hn
    exact hx (hZero x hn)
  · intro q hq
    exact hOne.filter_mono (nhds_le_nhdsSet hq)

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem smooth_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ c : ℝ, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (c • T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T hT c q index
  apply ((hT q index).const_smul c).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hz.2).2 _ _

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem smooth_scalar_smul_fun
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ →
      ∀ (T : ASDAdjoint.CovariantTensor E 0),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => φ q • T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT
  apply original_scalar_smooth_tensor_of_section E J (fun q => φ q • T q)
  have hSec := original_smooth_scalar_tensor_section E J T hT
  intro q
  exact (hφ q).smul_section (hSec q)

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem first_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ),
      (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val (c • T)
        (smooth_smul E J T hT c) q) =
      c • (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.smul_apply, smul_apply]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val (c • T)
      (smooth_smul E J T hT c) q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (c • T) 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val
      (c • T) (smooth_smul E J T hT c) q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val T hT q) v]
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY
  have hcov := D.val.isCovariantDerivativeOnUniv.smul_const c hTe
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep, Pi.smul_apply, smul_apply] at *
  change D.val (c • (fun x => T x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [smul_apply, Finset.smul_sum, smul_sub]
  rfl

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem jet_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (j : ℕ),
      AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • T)
        (smooth_smul E J T hT c) j =
      c • AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c j
  induction j with
  | zero =>
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero]
  | succ j ih =>
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ,
      AdjointHigherCovariantJets.smoothJetTensor_succ]
    have hSmoothJ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j
    have h1 := first_smul E J g A D
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j) hSmoothJ c
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    calc
      AdjointFirstCovariantTensor.firstTensor E J g D.val
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • T) (smooth_smul E J T hT c) j)
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D (c • T) (smooth_smul E J T hT c) j) q v
          = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val
              (AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • T) (smooth_smul E J T hT c) j) 1 q v :=
            congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val _ _ q) v
      _ = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val
              (c • AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j) 1 q v := by rw [ih]
      _ = AdjointFirstCovariantTensor.firstTensor E J g D.val
              (c • AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j)
              (smooth_smul E J _ hSmoothJ c) q v :=
            (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val _ _ q) v).symm
      _ = (c • fun x => AdjointFirstCovariantTensor.firstTensor E J g D.val
              (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j) hSmoothJ x) q v :=
            congrArg (fun M => M v) (congrFun h1 q)

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem delta_core_const_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (w : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel w →
      ∀ (c : ℝ) (q : ASDGeometry.Complement G),
      scalarNativeDeltaCore E J g A D (c • w) q 0 =
        c • scalarNativeDeltaCore E J g A D w q 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D w hw c q
  have hcw : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (c • w) :=
    smooth_smul E J w hw c
  have hL := congrArg (fun M => M 0) (congrFun (original_scalar_native_delta_core_eq_metric_trace E J g A D (c • w) hcw) q)
  have hR := congrArg (fun M => M 0) (congrFun (original_scalar_native_delta_core_eq_metric_trace E J g A D w hw) q)
  rw [hL, hR]
  change -(∑ i : Fin 4, AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • w) hcw 2 q
      ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q i]) =
    c • -(∑ i : Fin 4, AdjointHigherCovariantJets.smoothJetTensor E J g A D w hw 2 q
      ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q i])
  rw [jet_smul E J g A D w hw c 2]
  simp only [Pi.smul_apply, smul_apply, ← Finset.smul_sum, smul_neg]

end SmoothnessAndJetHelpers

section ReadoutAndMeasurabilityHelpers

private theorem measurable_indicator_of_isOpen_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} (hs : IsOpen s) {f : X → Y} [Zero Y] (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  apply measurable_of_isOpen
  intro B hB
  by_cases h0 : (0 : Y) ∈ B
  · have hEq : (s.indicator f) ⁻¹' B = (s ∩ f ⁻¹' B) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, h0]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet.union hs.measurableSet.compl
  · have hEq : (s.indicator f) ⁻¹' B = s ∩ f ⁻¹' B := by
      ext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, h0]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem exists_constant_val_model_vector
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (x : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0),
      ∃ t : ASDAdjoint.AdjointModel,
        let v : ASDAdjoint.CovariantTensor E 0 := fun q =>
          ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
            ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t);
        ∀ q : ASDGeometry.Complement G,
          CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
            ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (v q) = x := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g x
  let b := ASDDomains.coefficientBasis
  let M : Matrix (Fin ASDDomains.coefficientDimension) (Fin ASDDomains.coefficientDimension) ℝ :=
    CFC.sqrt (Matrix.gram ℝ b)
  have hG : (Matrix.gram ℝ b).PosDef := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hMunit : IsUnit M := (CFC.isUnit_sqrt_iff _ hG.posSemidef.nonneg).2 hG.isUnit
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hMunit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  let vec : Fin ASDDomains.coefficientDimension → ℝ := M⁻¹.mulVec (fun j => x.ofLp (0, j))
  let t : ASDAdjoint.AdjointModel := b.equivFun.symm vec
  refine ⟨t, ?_⟩
  intro _v q
  apply PiLp.ext
  intro idx
  rw [CFCMetricReadout.originalTensorReadout_full_value]
  change ∑ j, CFC.sqrt (CovariantSobolev.fiberGram ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) b q) idx.2 j *
    b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t)) j = x.ofLp idx
  rw [AdjointUnitaryFrame.fiberGram_eq_modelGram E J _ b q]
  have hCoord : CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) q
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t) = t := by
    have hq := mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
    let L := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ q hq
    have hsymm : (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t = L.symm t :=
      (congrFun ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symm_continuousLinearEquivAt_eq
        (R := ℝ) hq) t).symm
    change L ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t) = t
    rw [hsymm]
    exact L.apply_symm_apply t
  rw [hCoord]
  have hRepr (j : Fin ASDDomains.coefficientDimension) : b.repr t j = vec j := by
    simpa only [t, Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply vec) j
  simp_rw [hRepr]
  have hMul : (∑ j, M idx.2 j * vec j) = x.ofLp (0, idx.2) := by
    change (M.mulVec (M⁻¹.mulVec (fun j => x.ofLp (0, j)))) idx.2 = x.ofLp (0, idx.2)
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hIdx : (0, idx.2) = idx := Prod.ext (Subsingleton.elim _ _) rfl
  exact hMul.trans (congrArg (fun a => x.ofLp a) hIdx)

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem read_isometry_on_region
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    let P := ASDGeometry.Complement G;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let H := SU2HilbertTrace.HilbertSU2;
    let I := AdjointModelIdentification.modelIdentification.val;
    ∀ (g : ASDGeometry.Metric G) (e : Bool) (region : Set P),
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (Read : P → Z →L[ℝ] H),
        (∀ q ∈ region, ∀ v : ASDAdjoint.CovariantTensor E 0,
          Read q (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
            ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (v q)) =
          I (originalActualAdjointEndCoefficient E e q (v q 0))) →
      ∀ q ∈ region, Isometry (Read q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P Z H I g e region hRegion Read hRead q hq
  have hNorm (x : Z) : ‖Read q x‖ = ‖x‖ := by
    obtain ⟨t, ht⟩ := exists_constant_val_model_vector E J g x
    let v : ASDAdjoint.CovariantTensor E 0 := fun p =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) p).symmL ℝ p t)
    have hvq : CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (v q) = x := ht q
    obtain ⟨z, hz, _, hzq⟩ := (hRegion q).mp hq
    have hReadX : Read q x = I (originalActualAdjointEndCoefficient E e q (v q 0)) := by
      rw [← hvq]
      exact hRead q hq v
    have hCoefNorm : ‖originalActualAdjointEndCoefficient E e q (v q 0)‖ = ‖v q 0‖ := by
      subst q
      exact original_actual_adjoint_end_coefficient_norm E e z hz _
    have hValNorm : ‖x‖ = ‖v q 0‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← hvq, CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
        (CFCMetricReadout.originalMetricONB g q) (v q)]
      rw [Fintype.sum_unique]
      change ‖v q (fun j : Fin 0 =>
        (CFCMetricReadout.originalMetricONB g q ((default : Fin 0 → Fin 4) j)).val)‖ ^ 2 = ‖v q 0‖ ^ 2
      apply congrArg (fun u : Fin 0 → TangentSpace (𝓡 4) q => ‖v q u‖ ^ 2)
      exact Subsingleton.elim _ _
    rw [hReadX, I.norm_map, hCoefNorm, hValNorm]
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hNorm (x - y)

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
private theorem read_apply_const_measurable_indicator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    let P := ASDGeometry.Complement G;
    letI : MeasurableSpace P := borel P;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let H := SU2HilbertTrace.HilbertSU2;
    let I := AdjointModelIdentification.modelIdentification.val;
    let Adj := ASDAdjoint.AdjointModel;
    let AdjV := ASDAdjoint.Fiber E;
    let AdjMap := Adj →L[ℝ] Adj;
    let fixedAdj := fun a q : P =>
      ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Adj AdjV q).symmL ℝ q);
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a)) →
    ∀ (g : ASDGeometry.Metric G) (e : Bool) (region : Set P),
      IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (Read : P → Z →L[ℝ] H),
        (∀ q ∈ region, ∀ v : ASDAdjoint.CovariantTensor E 0,
          Read q (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
            Adj g q ASDDomains.coefficientBasis (v q)) =
          I (originalActualAdjointEndCoefficient E e q (v q 0))) →
      ∀ x : Z,
        @Measurable P H (borel P) (borel H) (region.indicator (fun q => Read q x)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace ASDAdjoint.AdjointModel := borel _
  letI : BorelSpace ASDAdjoint.AdjointModel := ⟨rfl⟩
  letI : MeasurableSpace (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) := borel _
  letI : BorelSpace (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) := ⟨rfl⟩
  letI : MeasurableSpace SU2HilbertTrace.HilbertSU2 := borel _
  letI : BorelSpace SU2HilbertTrace.HilbertSU2 := ⟨rfl⟩
  intro Z H I Adj AdjV AdjMap fixedAdj hFixedAdj g e region hRegOpen hRegion Read hRead x
  obtain ⟨t, ht⟩ := exists_constant_val_model_vector E J g x
  let v : ASDAdjoint.CovariantTensor E 0 := fun p =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
      ((trivializationAt Adj AdjV p).symmL ℝ p t)
  let U := CountableChartCover.patches (H := Model 4) (F := Adj) (V := AdjV)
  have hCover : ∀ q : P, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hUmeas : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  let f : P → H := region.indicator (fun q => Read q x)
  have hLocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) f := by
    change Measurable (fun q : U n => f q.val)
    cases hc : CountableChartCover.centers (H := Model 4) (F := Adj) (V := AdjV) n with
    | none =>
      intro B _
      have hEmpty : (fun q : U n => f q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U, CountableChartCover.patches, hc] at hq
      rw [hEmpty]
      exact MeasurableSet.empty
    | some a =>
      let ea := trivializationAt Adj AdjV a
      have hBase (q : U n) : q.val ∈ ea.baseSet := by
        have hq : q.val ∈ (chartAt (Model 4) a).source ∩ ea.baseSet := by
          simpa only [U, CountableChartCover.patches, hc, CountableChartCover.neighborhood] using q.property
        exact hq.2
      let O : Set (U n) := {q : U n | q.val ∈ region}
      have hO : IsOpen O := hRegOpen.preimage continuous_subtype_val
      have hTransCont : ContinuousOn
          (fun q : U n => originalActualAdjointEndTransition E J e a q.val) O := by
        intro q hq
        have hEndBase : q.val.val ∈ (if e then E.outer else E.inner).baseSet := by
          obtain ⟨z, hz, _, hzq⟩ := (hRegion q.val).mp hq
          rw [← hzq]
          let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
          cases e
          · exact E.inner_end ⟨ep, rfl⟩
          · exact E.outer_end ⟨ep, rfl⟩
        have hSmooth := original_actual_adjoint_end_transition_smooth E J e a q.val (hBase q) hEndBase
        exact (hSmooth.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
      have hLmeas : Measurable (O.indicator (fun q : U n =>
          originalActualAdjointEndTransition E J e a q.val)) :=
        measurable_indicator_of_isOpen_continuousOn hO hTransCont
      have hFmeas : Measurable (fun q : U n => fixedAdj a q.val t) :=
        ((ContinuousLinearMap.apply ℝ Adj t).continuous.measurable).comp
          ((hFixedAdj a).comp measurable_subtype_coe)
      have hAppMeas : Measurable (fun q : U n =>
          I ((O.indicator (fun r : U n =>
            originalActualAdjointEndTransition E J e a r.val) q) (fixedAdj a q.val t))) :=
        I.continuous.measurable.comp
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Adj) (F := Adj)).continuous.measurable.comp
            (hLmeas.prodMk hFmeas))
      have hEq : (fun q : U n => f q.val) = fun q : U n =>
          I ((O.indicator (fun r : U n =>
            originalActualAdjointEndTransition E J e a r.val) q) (fixedAdj a q.val t)) := by
        funext q
        by_cases hq : q.val ∈ region
        · have hqO : q ∈ O := hq
          simp only [f, Set.indicator_of_mem hq, Set.indicator_of_mem hqO]
          rw [← ht q.val, hRead q.val hq v, original_actual_adjoint_end_transition_full_value]
          apply congrArg I
          apply congrArg (originalActualAdjointEndCoefficient E e q.val)
          change (trivializationAt Adj AdjV q.val).symmL ℝ q.val t =
            ea.symmL ℝ q.val (ea.continuousLinearMapAt ℝ q.val
              ((trivializationAt Adj AdjV q.val).symmL ℝ q.val t))
          rw [ea.symmL_continuousLinearMapAt (hBase q)]
        · have hqO : q ∉ O := hq
          simp only [f, Set.indicator_of_notMem hq, Set.indicator_of_notMem hqO,
            zero_apply, map_zero]
      rw [hEq]
      exact hAppMeas
  exact CountableBorelPatch.patch_measurable U hCover hUmeas (fun _ => f) hLocal

end ReadoutAndMeasurabilityHelpers

section EndPushforwardAndDeltaTransport

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
private theorem cutoff_symm_pushforward_scalar_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    let P := ASDGeometry.Complement G;
    ∀ (e : Bool) (region tail : Set P), IsOpen region → tail ⊆ region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (f : OpenPartialHomeomorph P P),
        f.source = region → f.target = tail →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      ∀ (η : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ η → tsupport η ⊆ tail →
      ∀ (v : ASDAdjoint.CovariantTensor E 0),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
          (fun y => η y • originalActualAdjointTensorPullback E J e f.symm v y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P e region tail hRegOpen hTailSub hRegion f hSource hTarget hfi η hη hηSupp v hv
  apply original_scalar_smooth_tensor_of_section E J
    (fun y => η y • originalActualAdjointTensorPullback E J e f.symm v y)
  intro y
  by_cases hy : y ∈ tail
  · have hyT : y ∈ f.target := hTarget.symm ▸ hy
    have hfyReg : f.symm y ∈ region := hSource ▸ f.map_target hyT
    have hfSymmAt : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f.symm y :=
      (hfi y hyT).contMDiffAt (f.open_target.mem_nhds hyT)
    have hvSec := original_smooth_scalar_tensor_section E J v hv
    have hfyBase : (f.symm y).val ∈ (if e then E.outer else E.inner).baseSet := by
      obtain ⟨z, hz, _, hzq⟩ := (hRegion (f.symm y)).mp hfyReg
      rw [← hzq]
      let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
      cases e
      · exact E.inner_end ⟨ep, rfl⟩
      · exact E.outer_end ⟨ep, rfl⟩
    have hCoeffAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
        (fun x => originalActualAdjointEndCoefficient E e x (v x 0)) (f.symm y) :=
      original_actual_local_smooth_adjoint_end_coefficient E J e (fun x => v x 0)
        (f.symm y) hfyBase (hvSec (f.symm y))
    let F : P → ASDAdjoint.AdjointModel :=
      fun x => originalActualAdjointEndCoefficient E e (f.symm x) (v (f.symm x) 0)
    have hF : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞ F y :=
      hCoeffAt.comp y hfSymmAt
    have hyReg : y ∈ region := hTailSub hy
    have hNear : ∀ᶠ x in 𝓝 y, (originalActualAdjointEndCoefficientLinear E e x).IsInvertible := by
      filter_upwards [hRegOpen.mem_nhds hyReg] with x hx
      obtain ⟨z, hz, _, hzx⟩ := (hRegion x).mp hx
      rw [← hzx]
      exact original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    obtain ⟨z, hz, _, hzy⟩ := (hRegion y).mp hyReg
    have hInv := original_actual_inverse_end_coefficient_applied_local_smooth E J e z hz
      (by simpa only [hzy] using hNear) F (by simpa only [hzy] using hF)
    rw [hzy] at hInv
    have hPullAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, originalActualAdjointTensorPullback E J e f.symm v x 0⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) y := by
      apply hInv.congr_of_eventuallyEq
      filter_upwards with x
      apply congrArg (fun w : ASDAdjoint.Fiber E x =>
        (⟨x, w⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
      rw [original_actual_adjoint_tensor_pullback_full_value]
      apply congrArg (originalActualAdjointEndCoefficientLinear E e x).inverse
      apply congrArg (originalActualAdjointEndCoefficient E e (f.symm x))
      apply congrArg (v (f.symm x))
      exact Subsingleton.elim _ _
    exact (hη y).smul_section hPullAt
  · have hyNotSupp : y ∉ tsupport η := fun h => hy (hηSupp h)
    have hηZero : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNotSupp
    have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, (0 : ASDAdjoint.Fiber E x)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) y :=
      (contMDiff_zeroSection ℝ (ASDAdjoint.Fiber E)).contMDiffAt
    apply hz.congr_of_eventuallyEq
    filter_upwards [hηZero] with x hx
    change η x = (0 : ℝ) at hx
    simp only [smul_apply, hx, zero_smul]

end EndPushforwardAndDeltaTransport

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_same_original_reference_weak_pair_pulls_back_to_each_actual_end_chart :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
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
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
      ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a)
        (p0 : UnitS3 × Completion.PositiveTime)
        (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
      let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
      ∃ (f : OpenPartialHomeomorph P P) (Read : P → Z →L[ℝ] H),
        f.source = region e ∧ f.target = tail ∧
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G e z hz) =
            ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement G e z hz a ha)) ∧
        (∀ q ∈ region e, Isometry (Read q)) ∧
        (∀ q ∈ region e, ∀ v : Tensor,
          Read q (val v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) ∧
        ∀ (U : Set P), IsOpen U → U ⊆ region e →
          let V := {q : P | q ∈ tail ∧ f.symm q ∈ U};
          let push : P → P := by classical exact (region e).piecewise f id;
          let pull : P → P := by classical exact tail.piecewise f.symm id;
          MeasurePreserving push (μ.restrict U) (μ.restrict V) ∧
          MeasurePreserving pull (μ.restrict V) (μ.restrict U) ∧
          (∀ v : Tensor, Test U v → ∃ v₁ : Tensor, Test V v₁ ∧
            ∀ q ∈ U,
              I (originalActualAdjointEndCoefficient E e (f q) (v₁ (f q) 0)) = Read q (val v q) ∧
              I (originalActualAdjointEndCoefficient E e (f q) (T v₁ (f q) 0)) = Read q (val (T v) q)) ∧
          ∀ (u F : Lp Z 2 μ),
            (∀ v₁ : Tensor, Test V v₁ →
              (∫ q : P, inner ℝ (u q) (val (T v₁) q) ∂(μ.restrict V)) =
                ∫ q : P, inner ℝ (F q) (val v₁ q) ∂(μ.restrict V)) →
            ∃ (u₀ F₀ : Lp H 2 (μ.restrict U)),
              ((fun q : P => u₀ q) =ᵐ[μ.restrict U] fun q => Read (f q) (u (f q))) ∧
              ((fun q : P => F₀ q) =ᵐ[μ.restrict U] fun q => Read (f q) (F (f q))) ∧
              ‖u₀‖ ^ 2 = (∫ q in V, ‖u q‖ ^ 2 ∂μ) ∧
              ‖F₀‖ ^ 2 = (∫ q in V, ‖F q‖ ^ 2 ∂μ) ∧
              ∀ v : Tensor, Test U v →
                (∫ q : P, inner ℝ (u₀ q) (Read q (val (T v) q)) ∂(μ.restrict U)) =
                  ∫ q : P, inner ℝ (F₀ q) (Read q (val v q)) ∂(μ.restrict U) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : MeasurableSpace SU2HilbertTrace.HilbertSU2 := borel _
  letI : BorelSpace SU2HilbertTrace.HilbertSU2 := ⟨rfl⟩
  letI : MeasurableSpace (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0) := borel _
  letI : BorelSpace (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0) := ⟨rfl⟩
  intro E J g Dref μ ad endMap hGeom reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpen hRegion hTime Z H I Tensor val dref T Test e a ha p0 hp0 tail
  -- Step 1: Extract regular weight properties and B1464 shift / Read supply
  obtain ⟨hWeight, hWeightSmooth, hWeightPos, _⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  have hInvWeightSmooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun p : P => (S.weight p)⁻¹) := fun p =>
    ((contDiffAt_id (𝕜 := ℝ) (x := S.weight p)).inv (hWeightPos p).1.ne').contMDiffAt.comp p
      (hWeightSmooth p)
  obtain ⟨cyl, hPoint, _hCylTime, _hMeasure, hShiftSupply⟩ :=
    OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.the_same_actual_end_shift_preserves_all_completed_native_covariant_jet_norms
      S hGeom reducible hWeight region readTime hOpen hRegion hTime
  obtain ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, hPushReg, hPullReg, _hSlab,
      Read, _hinj, hRead, _hNormEq⟩ :=
    hShiftSupply e a ha p0 hp0
  change f.target = tail at hTarget
  -- Forward shift formula on actual endPoints
  let timeSet : Set ℝ := Set.Ioi 1
  let Time := ↥timeSet
  let EndBase := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)
  let CylE := EndBase × Time
  let native (z : CylE) : UnitS3 × Completion.PositiveTime :=
    (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
  let shiftCyl (z : CylE) : CylE :=
    (z.1, ⟨z.2.val + a, lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)
  have hEndInj : Function.Injective (endMap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hForward (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)) :
      f (ASDGeometry.endPoint G e z hz) =
        ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G e z hz a ha) := by
    have hq : ASDGeometry.endPoint G e z hz ∈ region e := (hRegion e _).mpr ⟨z, hz, ht, rfl⟩
    let cz := (cyl e).symm ⟨ASDGeometry.endPoint G e z hz, hq⟩
    have hc : (cyl e cz).val = ASDGeometry.endPoint G e z hz :=
      congrArg Subtype.val ((cyl e).apply_symm_apply ⟨_, hq⟩)
    have hn : native cz = z := hEndInj ((hPoint e cz).symm.trans (congrArg Subtype.val hc))
    calc
      f (ASDGeometry.endPoint G e z hz) = f (cyl e cz).val := congrArg (fun q => f q) hc.symm
      _ = (cyl e (shiftCyl cz)).val := hShift cz
      _ = _ := by
        apply Subtype.ext
        refine (hPoint e (shiftCyl cz)).trans ?_
        exact congrArg (fun w => endMap e (originalCylinderTimeShift a ha w)) hn
  have hTailSub : tail ⊆ region e := fun _ h => h.1
  have hMapReg : Set.MapsTo f (region e) (region e) := fun q hq =>
    hTailSub (hTarget ▸ f.map_source (hSource.symm ▸ hq))
  -- Step 2: Isometry and inner product preservation of Read on region e
  have hReadIso : ∀ q ∈ region e, Isometry (Read q) :=
    read_isometry_on_region E J g e (region e) (hRegion e) Read hRead
  have hReadNorm (q : P) (hq : q ∈ region e) (x : Z) : ‖Read q x‖ = ‖x‖ := by
    have h := (hReadIso q hq).dist_eq x 0
    simpa only [dist_zero_right, map_zero] using h
  have hReadInner (q : P) (hq : q ∈ region e) (x y : Z) :
      inner ℝ (Read q x) (Read q y) = inner ℝ x y :=
    ({ toLinearMap := (Read q).toLinearMap, norm_map' := hReadNorm q hq } : Z →ₗᵢ[ℝ] H).inner_map_map x y
  -- Measurability of Read · x on region e
  have hReadConstMeas (x : Z) :
      @Measurable P H (borel P) (borel H) ((region e).indicator (fun q => Read q x)) :=
    read_apply_const_measurable_indicator E J (fun b => (hFrames b).2.1)
      g e (region e) (hOpen e) (hRegion e) Read hRead x
  -- Present f and Read
  refine ⟨f, Read, hSource, hTarget, hForward, hReadIso, hRead, ?_⟩
  intro U hU hUreg V push pull
  -- Step 3: Openness of V and restricted MeasurePreserving for push and pull
  have hVeq : V = f.target ∩ f.symm ⁻¹' U := by
    ext q
    simp only [V, hTarget, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  have hVopen : IsOpen V := hVeq ▸ f.isOpen_inter_preimage_symm hU
  have hUmeas : MeasurableSet U := hU.measurableSet
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hVsubTail : V ⊆ tail := fun _ h => h.1
  have hPushUV : MeasurePreserving push (μ.restrict U) (μ.restrict V) := by
    refine ⟨hPushReg.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hPushReg.measurable hs,
      Measure.restrict_apply (hPushReg.measurable hs),
      Measure.restrict_apply hs]
    have hVs : MeasurableSet (s ∩ V) := hs.inter hVmeas
    have hEqTail : μ (s ∩ V) = (μ.restrict tail) (s ∩ V) := by
      rw [Measure.restrict_apply hVs, inter_assoc, inter_eq_left.mpr hVsubTail]
    rw [hEqTail, ← hPushReg.measure_preimage hVs.nullMeasurableSet,
      Measure.restrict_apply (hPushReg.measurable hVs)]
    congr 1
    ext q
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hqs, hqU⟩
      have hqReg : q ∈ region e := hUreg hqU
      have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ hqReg
      have hfqT : f q ∈ tail := hTarget ▸ f.map_source (hSource.symm ▸ hqReg)
      have hfqU : f.symm (f q) ∈ U := by rwa [f.left_inv (hSource.symm ▸ hqReg)]
      exact ⟨⟨hqs, hpw.symm ▸ ⟨hfqT, hfqU⟩⟩, hqReg⟩
    · rintro ⟨⟨hqs, hqV⟩, hqReg⟩
      have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ hqReg
      rw [hpw] at hqV
      have hqU : q ∈ U := by
        have h := hqV.2
        rwa [f.left_inv (hSource.symm ▸ hqReg)] at h
      exact ⟨hqs, hqU⟩
  have hPullVU : MeasurePreserving pull (μ.restrict V) (μ.restrict U) := by
    refine ⟨hPullReg.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hPullReg.measurable hs,
      Measure.restrict_apply (hPullReg.measurable hs),
      Measure.restrict_apply hs]
    have hUs : MeasurableSet (s ∩ U) := hs.inter hUmeas
    have hEqReg : μ (s ∩ U) = (μ.restrict (region e)) (s ∩ U) := by
      rw [Measure.restrict_apply hUs, inter_assoc, inter_eq_left.mpr hUreg]
    rw [hEqReg, ← hPullReg.measure_preimage hUs.nullMeasurableSet,
      Measure.restrict_apply (hPullReg.measurable hUs)]
    congr 1
    ext q
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hqs, hqV⟩
      have hqTail : q ∈ tail := hqV.1
      have hpw : tail.piecewise f.symm id q = f.symm q := Set.piecewise_eq_of_mem _ _ _ hqTail
      refine ⟨⟨hqs, ?_⟩, hqTail⟩
      change tail.piecewise f.symm id q ∈ U
      rw [hpw]
      exact hqV.2
    · rintro ⟨⟨hqs, hqU⟩, hqTail⟩
      change q ∈ tail at hqTail
      have hpw : tail.piecewise f.symm id q = f.symm q := Set.piecewise_eq_of_mem _ _ _ hqTail
      change tail.piecewise f.symm id q ∈ U at hqU
      rw [hpw] at hqU
      exact ⟨hqs, ⟨hqTail, hqU⟩⟩
  -- Step 4: Test pushforward v ↦ v₁ and exact transport of v and T v
  let κ : ℝ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0
  let cShift : ℝ := Real.exp (κ * a)
  have hTestTransport : ∀ v : Tensor, Test U v → ∃ v₁ : Tensor, Test V v₁ ∧
      ∀ q ∈ U,
        I (originalActualAdjointEndCoefficient E e (f q) (v₁ (f q) 0)) = Read q (val v q) ∧
        I (originalActualAdjointEndCoefficient E e (f q) (T v₁ (f q) 0)) = Read q (val (T v) q) := by
    intro v ⟨hvSmooth, Kc, hKcComp, hKcSub, hKcZero⟩
    let Kv : Set P := f '' Kc
    have hKvComp : IsCompact Kv :=
      hKcComp.image_of_continuousOn (f.continuousOn.mono (hSource.symm ▸ hKcSub.trans hUreg))
    have hKvSub : Kv ⊆ V := by
      rintro _ ⟨q, hqKc, rfl⟩
      have hqU : q ∈ U := hKcSub hqKc
      have hqReg : q ∈ region e := hUreg hqU
      refine ⟨hTarget ▸ f.map_source (hSource.symm ▸ hqReg), ?_⟩
      rwa [f.left_inv (hSource.symm ▸ hqReg)]
    obtain ⟨Hη, η, _hHηComp, hHηSub, _hKvInt, hηSmooth, hηSupp, hηOne⟩ :=
      exists_compact_plateau_in_open G Kv V hKvComp hVopen hKvSub
    let v₁ : Tensor := fun y => η y • originalActualAdjointTensorPullback E J e f.symm v y
    have hv₁Smooth : CovariantSobolev.SmoothTensor ad v₁ :=
      cutoff_symm_pushforward_scalar_smooth E J e (region e) tail (hOpen e) hTailSub (hRegion e)
        f hSource hTarget hfi η hηSmooth (hηSupp.trans (hHηSub.trans hVsubTail)) v hvSmooth
    have hv₁ZeroOut (y : P) (hy : y ∉ Kv) : v₁ y = 0 := by
      by_cases hyV : y ∈ V
      · have hfyNotKc : f.symm y ∉ Kc := fun h =>
          hy ⟨f.symm y, h, f.right_inv (hTarget.symm ▸ hyV.1)⟩
        have hvZero : v (f.symm y) = 0 := hKcZero (f.symm y) hfyNotKc
        apply ContinuousMultilinearMap.ext
        intro vec
        simp only [v₁, smul_apply, zero_apply]
        rw [original_actual_adjoint_tensor_pullback_full_value, hvZero,
          zero_apply, ← original_actual_adjoint_end_coefficient_linear_full_value,
          map_zero, map_zero, smul_zero]
      · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyV (hHηSub (hηSupp h)))
        simp only [v₁, hη0, zero_smul]
    -- Exact coefficient identity and pullback identity for v and v₁ on U
    have hCoefEq (q : P) (hqU : q ∈ U) :
        originalActualAdjointEndCoefficient E e (f q) (v₁ (f q) 0) =
          originalActualAdjointEndCoefficient E e q (v q 0) := by
      have hqReg : q ∈ region e := hUreg hqU
      have hfqReg : f q ∈ region e := hMapReg hqReg
      by_cases hqKc : q ∈ Kc
      · have hfqKv : f q ∈ Kv := ⟨q, hqKc, rfl⟩
        have hη1 : η (f q) = 1 := (hηOne (f q) hfqKv).self_of_nhds
        obtain ⟨z, hz, _, hzf⟩ := (hRegion e (f q)).mp hfqReg
        have hPull := original_actual_adjoint_tensor_pullback_end_coefficient E J e f.symm v z hz 0
        rw [hzf] at hPull
        have hVec0 : (fun i : Fin 0 => mfderiv (𝓡 4) (𝓡 4) f.symm (f q) ((0 : Fin 0 → _) i)) = 0 :=
          Subsingleton.elim _ _
        rw [hVec0, f.left_inv (hSource.symm ▸ hqReg)] at hPull
        simpa only [v₁, smul_apply, hη1, one_smul] using hPull
      · have hv0 : v q = 0 := hKcZero q hqKc
        have hfqNotKv : f q ∉ Kv := by
          rintro ⟨q', hq'Kc, hfeq⟩
          have hqq' : q' = q := f.injOn (hSource.symm ▸ hUreg (hKcSub hq'Kc))
            (hSource.symm ▸ hqReg) hfeq
          exact hqKc (hqq' ▸ hq'Kc)
        have hv₁0 : v₁ (f q) = 0 := hv₁ZeroOut (f q) hfqNotKv
        rw [hv0, hv₁0, zero_apply, zero_apply,
          ← original_actual_adjoint_end_coefficient_linear_full_value,
          ← original_actual_adjoint_end_coefficient_linear_full_value, map_zero, map_zero]
    have hPullV (q : P) (hqU : q ∈ U) :
        v q = originalActualAdjointTensorPullback E J e f v₁ q := by
      obtain ⟨z, hz, _, hzq⟩ := (hRegion e q).mp (hUreg hqU)
      have hInv := hzq ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
      apply ContinuousMultilinearMap.ext
      intro vec
      have hVec : vec = 0 := Subsingleton.elim _ _
      rw [hVec, original_actual_adjoint_tensor_pullback_full_value]
      have hVec' : (fun i : Fin 0 => mfderiv (𝓡 4) (𝓡 4) f q ((0 : Fin 0 → _) i)) = 0 :=
        Subsingleton.elim _ _
      rw [hVec', hCoefEq q hqU, ← original_actual_adjoint_end_coefficient_linear_full_value]
      exact (hInv.inverse_apply_self _).symm
    -- Weighted tensors w = weight⁻¹ • v and w₁ = weight⁻¹ • v₁, plus scaled w₁c = cShift • w₁
    let w : Tensor := fun p => (S.weight p)⁻¹ • v p
    let w₁ : Tensor := fun p => (S.weight p)⁻¹ • v₁ p
    let w₁c : Tensor := cShift • w₁
    have hwSmooth : CovariantSobolev.SmoothTensor ad w :=
      smooth_scalar_smul_fun E J (fun p => (S.weight p)⁻¹) hInvWeightSmooth v hvSmooth
    have hw₁Smooth : CovariantSobolev.SmoothTensor ad w₁ :=
      smooth_scalar_smul_fun E J (fun p => (S.weight p)⁻¹) hInvWeightSmooth v₁ hv₁Smooth
    have hw₁cSmooth : CovariantSobolev.SmoothTensor ad w₁c :=
      smooth_smul E J w₁ hw₁Smooth cShift
    have hPullW (y : P) (hyU : y ∈ U) :
        w y = originalActualAdjointTensorPullback E J e f w₁c y := by
      have hWeightInv : cShift * (S.weight (f y))⁻¹ = (S.weight y)⁻¹ := by
        have hws := (hWeightShift y (hUreg hyU)).2.2.2
        change Real.exp (κ * a) * (S.weight (f y))⁻¹ = (S.weight y)⁻¹
        rw [hws, ← mul_assoc, ← Real.exp_add]
        have hexp : κ * a + -κ * a = 0 := by ring
        rw [hexp, Real.exp_zero, one_mul]
      have hAtY : w₁c (f y) = (S.weight y)⁻¹ • v₁ (f y) := by
        change cShift • ((S.weight (f y))⁻¹ • v₁ (f y)) = (S.weight y)⁻¹ • v₁ (f y)
        rw [smul_smul, hWeightInv]
      apply ContinuousMultilinearMap.ext
      intro vec
      have hVec : vec = 0 := Subsingleton.elim _ _
      rw [hVec]
      have hPV := congrArg (fun M => M 0) (hPullV y hyU)
      change (S.weight y)⁻¹ • v y 0 = _
      rw [hPV, original_actual_adjoint_tensor_pullback_full_value,
        original_actual_adjoint_tensor_pullback_full_value, hAtY]
      simp only [smul_apply,
        ← original_actual_adjoint_end_coefficient_linear_full_value, map_smul]
    -- Transport of dref and T on U
    have hTCoefEq (q : P) (hqU : q ∈ U) :
        originalActualAdjointEndCoefficient E e (f q) (T v₁ (f q) 0) =
          originalActualAdjointEndCoefficient E e q (T v q 0) := by
      have hqReg : q ∈ region e := hUreg hqU
      have hMetric' : ∀ x ∈ f.source, ∀ u₁ u₂ : TangentSpace (𝓡 4) x,
          g.tensor x u₁ u₂ = g.tensor (f x) (mfderiv (𝓡 4) (𝓡 4) f x u₁) (mfderiv (𝓡 4) (𝓡 4) f x u₂) :=
        fun x hx => hMetric x (hSource ▸ hx)
      have hGerm2 := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
        E J S.boundary S.reference hGeom.ends Dref g e (region e) (hOpen e) (hRegion e)
        a ha f hSource hf hfi hMetric' hForward w w₁c hwSmooth hw₁cSmooth q hqReg
        (Filter.eventually_of_mem (hU.mem_nhds hqU) hPullW) 2
      have hiq : (originalActualAdjointEndCoefficientLinear E e q).IsInvertible := by
        obtain ⟨z, hz, _, rfl⟩ := (hRegion e q).mp hqReg
        exact original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
      have hJet2Eq (vec : Fin 2 → TangentSpace (𝓡 4) q) :
          originalActualAdjointEndCoefficient E e (f q)
            (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w₁c hw₁cSmooth 2 (f q)
              (fun i => mfderiv (𝓡 4) (𝓡 4) f q (vec i))) =
          originalActualAdjointEndCoefficient E e q
            (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w hwSmooth 2 q vec) :=
        original_actual_tensor_pullback_coefficient_at_vectors E J e f
          (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w hwSmooth 2)
          (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w₁c hw₁cSmooth 2)
          q hiq (Filter.Eventually.self_of_nhds (x := q) hGerm2) vec
          (fun i => mfderiv (𝓡 4) (𝓡 4) f q (vec i)) (fun _ => rfl)
      let Vframe : Fin 4 → TangentSpace (𝓡 4) (f q) :=
        fun i => mfderiv (𝓡 4) (𝓡 4) f q (CovariantSobolev.metricFrame g q i)
      have hVframeONB (i j : Fin 4) :
          g.tensor (f q) (Vframe i) (Vframe j) = if i = j then 1 else 0 := by
        rw [← hMetric q hqReg]
        have hon := orthonormal_iff_ite.mp (CFCMetricReadout.originalMetricONB g q).orthonormal i j
        have heV (l : Fin 4) :
            (CFCMetricReadout.originalMetricONB g q l).val = CovariantSobolev.metricFrame g q l := by
          rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) l]
          rfl
        change g.tensor q (CFCMetricReadout.originalMetricONB g q i).val
          (CFCMetricReadout.originalMetricONB g q j).val = _ at hon
        rwa [heV i, heV j] at hon
      have hDeltaW := congrArg (fun M => M 0) (congrFun (original_scalar_native_delta_core_eq_metric_trace E J g
        S.reference.val.val Dref w hwSmooth) q)
      have hDeltaW₁c := congrArg (fun M => M 0) (congrFun (original_scalar_native_delta_core_eq_metric_trace E J g
        S.reference.val.val Dref w₁c hw₁cSmooth) (f q))
      have hTraceChange := original_metric_trace_equals_actual_orthonormal_frame g (f q)
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w₁c hw₁cSmooth 2 (f q))
        Vframe hVframeONB
      have hDrefEq :
          originalActualAdjointEndCoefficient E e (f q) (dref w₁c (f q) 0) =
            originalActualAdjointEndCoefficient E e q (dref w q 0) := by
        change originalActualAdjointEndCoefficient E e (f q)
            (scalarNativeDeltaCore E J g S.reference.val.val Dref w₁c (f q) 0) =
          originalActualAdjointEndCoefficient E e q
            (scalarNativeDeltaCore E J g S.reference.val.val Dref w q 0)
        rw [hDeltaW, hDeltaW₁c,
          ← original_actual_adjoint_end_coefficient_linear_full_value,
          ← original_actual_adjoint_end_coefficient_linear_full_value]
        calc
          (originalActualAdjointEndCoefficientLinear E e (f q))
              (originalScalarMetricTrace E g
                (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w₁c hw₁cSmooth 2)
                (f q) 0)
              = (originalActualAdjointEndCoefficientLinear E e (f q))
                  (-(∑ i : Fin 4, AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref
                    w₁c hw₁cSmooth 2 (f q) ![Vframe i, Vframe i])) :=
                congrArg (fun x => originalActualAdjointEndCoefficientLinear E e (f q) (-x)) hTraceChange
          _ = -(∑ i : Fin 4, originalActualAdjointEndCoefficient E e (f q)
                (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref
                  w₁c hw₁cSmooth 2 (f q) ![Vframe i, Vframe i])) := by
                rw [map_neg, map_sum]
                simp only [original_actual_adjoint_end_coefficient_linear_full_value]
          _ = -(∑ i : Fin 4, originalActualAdjointEndCoefficient E e q
                (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref
                  w hwSmooth 2 q ![CovariantSobolev.metricFrame g q i,
                    CovariantSobolev.metricFrame g q i])) := by
                apply congrArg Neg.neg
                apply Finset.sum_congr rfl
                intro i _
                have hVecPair : ![Vframe i, Vframe i] =
                    fun l : Fin 2 => mfderiv (𝓡 4) (𝓡 4) f q (![CovariantSobolev.metricFrame g q i,
                      CovariantSobolev.metricFrame g q i] l) := by
                  funext l
                  fin_cases l <;> rfl
                rw [hVecPair]
                exact hJet2Eq ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q i]
          _ = (originalActualAdjointEndCoefficientLinear E e q)
                (originalScalarMetricTrace E g
                  (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref w hwSmooth 2)
                  q 0) := by
                change _ = (originalActualAdjointEndCoefficientLinear E e q)
                  (-(∑ i : Fin 4, AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref
                    w hwSmooth 2 q ![CovariantSobolev.metricFrame g q i,
                      CovariantSobolev.metricFrame g q i]))
                rw [map_neg, map_sum]
                simp only [original_actual_adjoint_end_coefficient_linear_full_value]
      have hScale : dref w₁c (f q) 0 = cShift • dref w₁ (f q) 0 :=
        delta_core_const_smul E J g S.reference.val.val Dref w₁ hw₁Smooth cShift (f q)
      have hWfq : S.weight (f q) = cShift * S.weight q := (hWeightShift q hqReg).2.2.1
      have hSmulCoef :
          originalActualAdjointEndCoefficient E e (f q) (cShift • dref w₁ (f q) 0) =
            cShift • originalActualAdjointEndCoefficient E e (f q) (dref w₁ (f q) 0) := by
        rw [← original_actual_adjoint_end_coefficient_linear_full_value, map_smul,
          original_actual_adjoint_end_coefficient_linear_full_value]
      rw [← original_actual_adjoint_end_coefficient_linear_full_value,
        ← original_actual_adjoint_end_coefficient_linear_full_value]
      change (originalActualAdjointEndCoefficientLinear E e (f q))
          (S.weight (f q) • dref w₁ (f q) 0) =
        (originalActualAdjointEndCoefficientLinear E e q)
          (S.weight q • dref w q 0)
      rw [map_smul, map_smul, original_actual_adjoint_end_coefficient_linear_full_value,
        original_actual_adjoint_end_coefficient_linear_full_value, ← hDrefEq, hScale,
        hSmulCoef, smul_smul, hWfq, mul_comm cShift (S.weight q)]
    refine ⟨v₁, ⟨hv₁Smooth, Kv, hKvComp, hKvSub, hv₁ZeroOut⟩, fun q hqU => ?_⟩
    exact ⟨(congrArg I (hCoefEq q hqU)).trans (hRead q (hUreg hqU) v).symm,
      (congrArg I (hTCoefEq q hqU)).trans (hRead q (hUreg hqU) (T v)).symm⟩
  -- Step 5: Pull back u and F from V to U, match norm squares and the weak equation
  refine ⟨hPushUV, hPullVU, hTestTransport, ?_⟩
  intro u F hWeakV
  -- Helper: pull any w : Lp Z 2 μ back to Lp H 2 (μ.restrict U)
  have hPullLp (w : Lp Z 2 μ) :
      ∃ w₀ : Lp H 2 (μ.restrict U),
        ((fun q : P => w₀ q) =ᵐ[μ.restrict U] fun q => Read (f q) (w (f q))) ∧
        ‖w₀‖ ^ 2 = (∫ q in V, ‖w q‖ ^ 2 ∂μ) := by
    let bZ := EuclideanSpace.basisFun
      ((Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension) ℝ
    have hReadW_V : AEStronglyMeasurable (fun p : P => Read p (w p)) (μ.restrict V) := by
      have hTerm (idx : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension) :
          AEStronglyMeasurable
            (fun p : P => inner ℝ (bZ idx) (w p) • (region e).indicator (fun r => Read r (bZ idx)) p)
            (μ.restrict V) := by
        have hCoord : AEStronglyMeasurable (fun p : P => inner ℝ (bZ idx) (w p)) (μ.restrict V) :=
          (aestronglyMeasurable_const (b := bZ idx)).inner
            ((Lp.aestronglyMeasurable w).mono_measure Measure.restrict_le_self)
        have hVec : AEStronglyMeasurable
            ((region e).indicator (fun r => Read r (bZ idx))) (μ.restrict V) :=
          (hReadConstMeas (bZ idx)).aestronglyMeasurable
        exact hCoord.smul hVec
      have hSum : AEStronglyMeasurable
          (fun p : P => ∑ idx, inner ℝ (bZ idx) (w p) •
            (region e).indicator (fun r => Read r (bZ idx)) p) (μ.restrict V) :=
        (Finset.aestronglyMeasurable_sum Finset.univ (fun idx _ => hTerm idx)).congr
          (Filter.Eventually.of_forall (fun p => Finset.sum_apply p Finset.univ _))
      refine hSum.congr ?_
      filter_upwards [ae_restrict_mem hVmeas] with p hpV
      have hpReg : p ∈ region e := hTailSub (hVsubTail hpV)
      calc
        ∑ idx, inner ℝ (bZ idx) (w p) • (region e).indicator (fun r => Read r (bZ idx)) p
            = ∑ idx, inner ℝ (bZ idx) (w p) • Read p (bZ idx) := by
                apply Finset.sum_congr rfl
                intro idx _
                rw [Set.indicator_of_mem hpReg]
        _ = Read p (∑ idx, inner ℝ (bZ idx) (w p) • bZ idx) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro idx _
              rw [map_smul]
        _ = Read p (w p) := congrArg (Read p) (bZ.sum_repr' (w p))
    have hCompMeas : AEStronglyMeasurable ((fun p : P => Read p (w p)) ∘ push) (μ.restrict U) :=
      (hPushUV.map_eq.symm ▸ hReadW_V).comp_aemeasurable hPushUV.measurable.aemeasurable
    have hPushAe : ((fun p : P => Read p (w p)) ∘ push) =ᵐ[μ.restrict U]
        fun q => Read (f q) (w (f q)) := by
      filter_upwards [ae_restrict_mem hUmeas] with q hqU
      change Read ((region e).piecewise f id q) (w ((region e).piecewise f id q)) = Read (f q) (w (f q))
      rw [Set.piecewise_eq_of_mem _ _ _ (hUreg hqU)]
    have hMeasPull : AEStronglyMeasurable (fun q : P => Read (f q) (w (f q))) (μ.restrict U) :=
      hCompMeas.congr hPushAe
    have hNormAe : ∀ᵐ q ∂μ.restrict U, ‖Read (f q) (w (f q))‖ = ‖(w ∘ push) q‖ := by
      filter_upwards [ae_restrict_mem hUmeas] with q hqU
      have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ (hUreg hqU)
      change ‖Read (f q) (w (f q))‖ = ‖w ((region e).piecewise f id q)‖
      rw [hReadNorm (f q) (hMapReg (hUreg hqU)), hpw]
    have hWpushMem : MemLp (w ∘ push) 2 (μ.restrict U) := by
      have hm : AEStronglyMeasurable w (Measure.map push (μ.restrict U)) :=
        hPushUV.map_eq.symm ▸ ((Lp.aestronglyMeasurable w).mono_measure Measure.restrict_le_self)
      exact (memLp_map_measure_iff hm hPushUV.measurable.aemeasurable).mp
        (hPushUV.map_eq.symm ▸ ((Lp.memLp w).mono_measure Measure.restrict_le_self))
    have hMemPull : MemLp (fun q : P => Read (f q) (w (f q))) 2 (μ.restrict U) :=
      hWpushMem.congr_norm hMeasPull (hNormAe.mono fun _ hq => hq.symm)
    let w₀ : Lp H 2 (μ.restrict U) := hMemPull.toLp (fun q => Read (f q) (w (f q)))
    have hw₀Ae : (fun q : P => w₀ q) =ᵐ[μ.restrict U] fun q => Read (f q) (w (f q)) :=
      hMemPull.coeFn_toLp
    have hNormSq : ‖w₀‖ ^ 2 = ∫ q in V, ‖w q‖ ^ 2 ∂μ := by
      have hSqMeas : AEStronglyMeasurable (fun p : P => ‖w p‖ ^ 2) (μ.restrict V) :=
        (((Lp.aestronglyMeasurable w).mono_measure Measure.restrict_le_self).norm).pow 2
      calc
        ‖w₀‖ ^ 2 = inner ℝ w₀ w₀ := (real_inner_self_eq_norm_sq w₀).symm
        _ = ∫ q, inner ℝ (w₀ q) (w₀ q) ∂(μ.restrict U) := MeasureTheory.L2.inner_def w₀ w₀
        _ = ∫ q, ‖w₀ q‖ ^ 2 ∂(μ.restrict U) := by simp_rw [real_inner_self_eq_norm_sq]
        _ = ∫ q, ‖w (push q)‖ ^ 2 ∂(μ.restrict U) := by
              apply integral_congr_ae
              filter_upwards [hw₀Ae, ae_restrict_mem hUmeas] with q hq hqU
              have hpw : push q = f q := Set.piecewise_eq_of_mem _ _ _ (hUreg hqU)
              rw [hq, hpw, hReadNorm (f q) (hMapReg (hUreg hqU))]
        _ = ∫ p, ‖w p‖ ^ 2 ∂(Measure.map push (μ.restrict U)) :=
              (integral_map hPushUV.measurable.aemeasurable (hPushUV.map_eq.symm ▸ hSqMeas)).symm
        _ = ∫ p in V, ‖w p‖ ^ 2 ∂μ := by rw [hPushUV.map_eq]
    exact ⟨w₀, hw₀Ae, hNormSq⟩
  obtain ⟨u₀, hu₀Ae, hu₀Norm⟩ := hPullLp u
  obtain ⟨F₀, hF₀Ae, hF₀Norm⟩ := hPullLp F
  refine ⟨u₀, F₀, hu₀Ae, hF₀Ae, hu₀Norm, hF₀Norm, ?_⟩
  intro v hvTest
  obtain ⟨v₁, hv₁Test, hv₁Eq⟩ := hTestTransport v hvTest
  have hv₁Smooth : CovariantSobolev.SmoothTensor ad v₁ := hv₁Test.1
  have hTv₁Smooth : CovariantSobolev.SmoothTensor ad (T v₁) := by
    have hw₁S : CovariantSobolev.SmoothTensor ad (fun p => (S.weight p)⁻¹ • v₁ p) :=
      smooth_scalar_smul_fun E J (fun p => (S.weight p)⁻¹) hInvWeightSmooth v₁ hv₁Smooth
    have hdS : CovariantSobolev.SmoothTensor ad (dref (fun p => (S.weight p)⁻¹ • v₁ p)) :=
      original_scalar_native_delta_core_smooth E J g S.reference.val.val Dref _ hw₁S
    exact smooth_scalar_smul_fun E J S.weight hWeightSmooth _ hdS
  have hValMeas (wT : Tensor) (hwT : CovariantSobolev.SmoothTensor ad wT) :
      AEStronglyMeasurable (val wT) (μ.restrict V) := by
    have hm := original_scalar_metric_readout_measurable E J (fun b => (hFrames b).1) g wT hwT
    have hEq : val wT = CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) wT := by
      funext q
      apply PiLp.ext
      intro idx
      simp only [val, CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, PiLp.toLp_apply, one_mul]
    rw [hEq]
    exact hm.aestronglyMeasurable
  have hInnerU : AEStronglyMeasurable (fun p : P => inner ℝ (u p) (val (T v₁) p)) (μ.restrict V) :=
    ((Lp.aestronglyMeasurable u).mono_measure Measure.restrict_le_self).inner
      (hValMeas (T v₁) hTv₁Smooth)
  have hInnerF : AEStronglyMeasurable (fun p : P => inner ℝ (F p) (val v₁ p)) (μ.restrict V) :=
    ((Lp.aestronglyMeasurable F).mono_measure Measure.restrict_le_self).inner
      (hValMeas v₁ hv₁Smooth)
  have hValPush (q : P) (hqU : q ∈ U) :
      Read (f q) (val v₁ (f q)) = Read q (val v q) :=
    (hRead (f q) (hMapReg (hUreg hqU)) v₁).trans (hv₁Eq q hqU).1
  have hTValPush (q : P) (hqU : q ∈ U) :
      Read (f q) (val (T v₁) (f q)) = Read q (val (T v) q) :=
    (hRead (f q) (hMapReg (hUreg hqU)) (T v₁)).trans (hv₁Eq q hqU).2
  calc
    (∫ q : P, inner ℝ (u₀ q) (Read q (val (T v) q)) ∂(μ.restrict U))
        = ∫ q : P, inner ℝ (u (push q)) (val (T v₁) (push q)) ∂(μ.restrict U) := by
            apply integral_congr_ae
            filter_upwards [hu₀Ae, ae_restrict_mem hUmeas] with q hq hqU
            have hpw : push q = f q := Set.piecewise_eq_of_mem _ _ _ (hUreg hqU)
            rw [hq, hpw, ← hTValPush q hqU, hReadInner (f q) (hMapReg (hUreg hqU))]
    _ = ∫ p : P, inner ℝ (u p) (val (T v₁) p) ∂(Measure.map push (μ.restrict U)) :=
          (integral_map hPushUV.measurable.aemeasurable (hPushUV.map_eq.symm ▸ hInnerU)).symm
    _ = ∫ p : P, inner ℝ (u p) (val (T v₁) p) ∂(μ.restrict V) := by rw [hPushUV.map_eq]
    _ = ∫ p : P, inner ℝ (F p) (val v₁ p) ∂(μ.restrict V) := hWeakV v₁ hv₁Test
    _ = ∫ p : P, inner ℝ (F p) (val v₁ p) ∂(Measure.map push (μ.restrict U)) := by rw [hPushUV.map_eq]
    _ = ∫ q : P, inner ℝ (F (push q)) (val v₁ (push q)) ∂(μ.restrict U) :=
          integral_map hPushUV.measurable.aemeasurable (hPushUV.map_eq.symm ▸ hInnerF)
    _ = ∫ q : P, inner ℝ (F₀ q) (Read q (val v q)) ∂(μ.restrict U) := by
          apply integral_congr_ae
          filter_upwards [hF₀Ae, ae_restrict_mem hUmeas] with q hq hqU
          have hpw : push q = f q := Set.piecewise_eq_of_mem _ _ _ (hUreg hqU)
          rw [hq, hpw, ← hValPush q hqU, hReadInner (f q) (hMapReg (hUreg hqU))]

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
