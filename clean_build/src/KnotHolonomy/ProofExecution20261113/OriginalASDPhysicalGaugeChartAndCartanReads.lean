import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module

open Filter Set MeasureTheory Manifold Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Nat Manifold MeasureTheory

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice

open private actualGaugeMap actualIntertwining actualPositiveJets actualWeakJets actualWeakJetRealization
  originalNativeEndCovariantDerivative_adjointValue originalCutoffCartan_has_compact_positiveJets
  originalPhysicalCompactCoreSequence originalOperatorExponential_conj
  originalComplexExponential_restrictScalars originalNativeHomExponential_smooth
  originalEnd_sectionSmooth_of_itsActualRealHom originalSmoothEnd_product
  originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

open private originalMetricVolume_hasFinitePositiveNeighborhoods originalNormalizedScalar_hasItsHigherProductReads from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalEndCauchy_transfersFromCommonFrame physicalProductExponent from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
open private originalPhiCartan_hasAllItsAllowedStrongSlots originalPhysicalCore_hasAllItsWeightReads originalContinuousZeroDiscrepancy_hasUniformLimit from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission




section ActualAdjointFrameLeibniz

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

private theorem adjoint_frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r)
      (x : ASDGeometry.Complement G),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet →
      CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x =
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).localFrame b l x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r q b l x hx
  simp only [CovariantWeakSobolev.frameSection,
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hx,
    Trivialization.basisAt, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]

private theorem adjoint_frameSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r q b l
  apply (((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).contMDiffOn_localFrame_baseSet ∞ b l)).congr
  intro x hx
  rw [adjoint_frameSection_eq_localFrame E J q b l x hx]

private theorem adjoint_nativeConnection_localFrame_formula :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      ∀ (σ : (x : ASDGeometry.Complement G) → ASDAdjoint.Fiber E x),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        (fun x => (⟨x, σ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x →
      ∀ (v : TangentSpace (𝓡 4) x) (i : Fin r),
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
          (𝓡 4) b i x (D.val σ x v) =
        mvfderiv (𝓡 4) (fun y => (trivializationAt ASDAdjoint.AdjointModel
          (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) b i y (σ y)) x v +
        ∑ j : Fin r,
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
            (𝓡 4) b i x (D.val ((trivializationAt ASDAdjoint.AdjointModel
              (ASDAdjoint.Fiber E) a).localFrame b j) x v) *
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
            (𝓡 4) b j x (σ x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A D r a x b hx σ hσ v i
  classical
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let f : Fin r → ASDGeometry.Complement G → ℝ := fun j y => e.localFrameCoeff (𝓡 4) b j y (σ y)
  let s : Fin r → (y : ASDGeometry.Complement G) → ASDAdjoint.Fiber E y := e.localFrame b
  have hf (j : Fin r) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f j) x :=
    mdifferentiableAt_localFrameCoeff b hx hσ j
  have hs (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, s j y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
    exact ((((e.contMDiffOn_localFrame_baseSet ∞ b j)).contMDiffAt (e.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  have hterm (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, (f j • s j) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    (hf j).smul_section (hs j)
  have hsum (t : Finset (Fin r)) :
      D.val (∑ j ∈ t, f j • s j) x = ∑ j ∈ t, D.val (f j • s j) x := by
    induction t using Finset.induction_on with
    | empty => simp [D.val.isCovariantDerivativeOnUniv.zero]
    | @insert j t hj ih =>
      have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, (∑ k ∈ t, f k • s k) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
        simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := t) (fun k hk => hterm k))
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        D.val.isCovariantDerivativeOnUniv.add (hterm j) ht, ih]
  have hsumdiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, (∑ j : Fin r, f j • s j) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j hj => hterm j))
  have heq : D.val σ x = D.val (∑ j : Fin r, f j • s j) x := by
    apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsumdiff Filter.univ_mem
    simpa [e, f, s] using (e.eventually_eq_localFrame_sum_coeff_smul (I := 𝓡 4) b (s := σ) hx)
  have hdelta (j : Fin r) : e.localFrameCoeff (𝓡 4) b i x (s j x) = if i = j then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hx (s j) i]
    simp [s, e, hx, Finsupp.single_apply, eq_comm]
  have hDsum := hsum Finset.univ
  have hleib (j : Fin r) := D.val.isCovariantDerivativeOnUniv.leibniz (hs j) (hf j)
  change e.localFrameCoeff (𝓡 4) b i x (D.val σ x v) =
    mvfderiv (𝓡 4) (f i) x v + ∑ j : Fin r,
      e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) * f j x
  calc
    _ = ∑ j : Fin r, (f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) := by
      rw [heq, hDsum]
      simp only [ContinuousLinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hleib j]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
      change f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * e.localFrameCoeff (𝓡 4) b i x (s j x) = _
      rw [hdelta j]
    _ = _ := by
      have hd : (∑ j : Fin r, mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) =
          mvfderiv (𝓡 4) (f i) x v := by
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, mul_one]
        · intro j hj hji
          simp only [Ne.symm hji, ite_false, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_add_distrib, hd, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _

private theorem adjoint_nativeConnection_frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (j : Fin r),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a j) x =
      D.val ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrame b j) x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A D r a x b j hx
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  have hs : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a j y⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    (((adjoint_frameSection_contMDiffOn E J a b j).contMDiffAt (t.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, t.localFrame b j y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    ((((t.contMDiffOn_localFrame_baseSet ∞ b j)).contMDiffAt (t.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht Filter.univ_mem
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  exact adjoint_frameSection_eq_localFrame E J a b j y hy


end ActualAdjointFrameLeibniz


run_cmd Lean.logInfo "B1527:BEGIN:ACTUAL_SMOOTH_ADJOINT_FIRST_WEAK:NOT_PASS"
section ActualSmoothAdjointWeakFirst

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Smooth approximants satisfy the exact original weak first equation
in the fixed adjoint basis and the same Lebesgue chart test convention. -/
private theorem originalAdjointSmoothFirst_hasItsLiteralWeakEquation :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let b := ASDDomains.coefficientBasis;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  ∀ (T : ASDAdjoint.CovariantTensor E 0) (hT : CovariantSobolev.SmoothTensor F T),
    CovariantWeakSobolev.WeakCovariantDerivative F g D.val b T
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  intro T hT
  let V := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1
  let σ : ASDAdjoint.Section E := fun q => T q 0
  have hσ : ASDAdjoint.SmoothSection E J σ := by
    have h := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT Set.univ isOpen_univ
      (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
    apply contMDiffOn_univ.mp
    apply h.congr
    intro q _
    exact congrArg (fun v => (⟨q,T q v⟩ : TotalSpace F W)) (Subsingleton.elim _ _)
  have hEvaluate (q : P) (v : TangentSpace (𝓡 4) q) : V q (fun _ => v) = D.val σ q v := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    let Y : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := P) := fun _ => X
    have hY (i : Fin 1) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) P)) q := (hX q).mdifferentiableAt (by simp)
    have h0 (Z : Fin 0 → CovariantSobolev.VectorField (n := 4) (M := P)) :
        (fun x => T x (fun j => Z j x)) = σ := by
      funext x
      exact congrArg (T x) (Subsingleton.elim _ _)
    have he := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT q Y hY
    have hv : (fun j => Y j q) = fun _ : Fin 1 => v := funext fun _ => hXq
    rw [hv] at he
    have hCoe : V q = AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q := by
      dsimp only [V]
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      rfl
    calc
      V q (fun _ => v) = AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q (fun _ => v) :=
        congrArg (fun L => L (fun _ => v)) hCoe
      _ = CovariantSobolev.covariantStep F g D.val 0
          (fun Z x => T x (fun j => Z j x)) Y q := he.symm
      _ = D.val σ q v := by
        simp only [CovariantSobolev.covariantStep,CovariantSobolev.tensorRank,h0,
          Finset.univ_eq_empty,Finset.sum_empty,sub_zero,Y,hXq]
  have hLocal {p : ℕ} (U : ASDAdjoint.CovariantTensor E p) (hU : CovariantSobolev.SmoothTensor F U)
      (a : P) (d : Fin p → Fin 4) (l : Fin r) :
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.tensorCoefficient F b U a d l)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a) :=
    (b.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn (hU a d)
  have hWeakL2 {p : ℕ} (U : ASDAdjoint.CovariantTensor E p) (hU : CovariantSobolev.SmoothTensor F U)
      (a : P) (d : Fin p → Fin 4) (l : Fin r) :
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a)
        (CovariantWeakSobolev.tensorCoefficient F b U a d l) := by
    intro C hC hSub
    exact PositiveWeakJetLimits.continuousOn_compact_memLp C hC _
      ((hLocal U hU a d l).continuousOn.mono hSub)
  have hV := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT 1
  refine ⟨hWeakL2 T hT,hWeakL2 V hV,?_⟩
  intro a i d l test ht hCompact hSub
  let e := extChartAt (𝓡 4) a
  let τ := trivializationAt F W a
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a
  have hO : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) τ.open_baseSet
  let f (j : Fin r) (x : P) := τ.localFrameCoeff (𝓡 4) b j x (σ x)
  let c (j : Fin r) := CovariantWeakSobolev.tensorCoefficient F b T a d j
  have hC (z : Model 4) (hz : z ∈ O) (j : Fin r) : f j (e.symm z) = c j z := by
    have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := σ) hz.2 (i := j)
    change f j (e.symm z) = _ at he
    refine he.trans ?_
    unfold c CovariantWeakSobolev.tensorCoefficient
    exact congrArg (fun v => (b.repr (τ (⟨e.symm z,T (e.symm z) v⟩ : TotalSpace F W)).2) j)
      (Subsingleton.elim _ _)
  have hPoint (z : Model 4) (hz : z ∈ O) :
      CovariantWeakSobolev.weakPartialCoefficient F g D.val b T V a i d l z =
      fderiv ℝ (c l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    let q := e.symm z
    let w := EuclideanSpace.basisFun (Fin 4) ℝ i
    let v := nativeChartCoordinateField (𝓡 4) a w q
    have hv : v = chartFrame a z i := by
      simpa only [v,w,q,e,chartFrame] using
        nativeChartCoordinateField_inverseChart (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i) hz.1
    have hD := adjoint_nativeConnection_localFrame_formula E J A D a q b hz.2 σ
      (hσ.mdifferentiableAt (by simp)) v l
    have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f l) q :=
      mdifferentiableAt_localFrameCoeff b hz.2 (hσ.mdifferentiableAt (by simp)) l
    have hCoordD := EndTensorChartWeakGreen.scalarCoordinate_chain (G := G) a (f l) z hz.1 hf w
    have hEv : (f l ∘ e.symm) =ᶠ[𝓝 z] c l := by
      filter_upwards [hO.mem_nhds hz] with z' hz'
      exact hC z' hz' l
    rw [hEv.fderiv_eq] at hCoordD
    have hSec (j : Fin r) : τ.localFrameCoeff (𝓡 4) b l q (D.val (τ.localFrame b j) q v) =
        CovariantWeakSobolev.connectionCoefficient F D.val b a i l j z := by
      rw [← adjoint_nativeConnection_frameSection_eq_localFrame E J A D a q b j hz.2]
      have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := fun y =>
        D.val (CovariantWeakSobolev.frameSection F b a j) y
          (nativeChartCoordinateField (𝓡 4) a w y)) hz.2 (i := l)
      simpa only [CovariantWeakSobolev.connectionCoefficient,q,e,τ,v,hv] using he
    have hVcoef : CovariantWeakSobolev.tensorCoefficient F b V a (Fin.cases i d) l z =
        τ.localFrameCoeff (𝓡 4) b l q (D.val σ q v) := by
      have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := fun y =>
        D.val σ y (nativeChartCoordinateField (𝓡 4) a w y)) hz.2 (i := l)
      rw [he]
      have hArg : (fun j : Fin 1 => chartFrame a z (Fin.cases i d j)) = fun _ => v := by
        funext j
        rw [Subsingleton.elim j 0]
        exact hv.symm
      change (b.repr (τ (⟨q,V q (fun j => chartFrame a z (Fin.cases i d j))⟩ : TotalSpace F W)).2) l =
        (b.repr (τ (⟨q,D.val σ q v⟩ : TotalSpace F W)).2) l
      exact congrArg (fun y : W q => (b.repr (τ (⟨q,y⟩ : TotalSpace F W)).2) l)
        ((congrArg (V q) hArg).trans (hEvaluate q v))
    have hP : CovariantWeakSobolev.weakPartialCoefficient F g D.val b T V a i d l z =
        CovariantWeakSobolev.tensorCoefficient F b V a (Fin.cases i d) l z -
          ∑ j : Fin r, CovariantWeakSobolev.connectionCoefficient F D.val b a i l j z * c j z := by
      simp only [CovariantWeakSobolev.weakPartialCoefficient,Finset.univ_eq_empty,Finset.sum_empty,add_zero,c]
      rfl
    let C (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F D.val b a i l j z
    have hDer : mvfderiv (𝓡 4) (f l) q v = fderiv ℝ (c l) z w := hCoordD
    have hSum : (∑ j : Fin r, τ.localFrameCoeff (𝓡 4) b l q (D.val (τ.localFrame b j) q v) * f j q) =
        ∑ j : Fin r, C j * c j z := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg₂ (· * ·) (hSec j) (hC z hz j)
    have hD' : τ.localFrameCoeff (𝓡 4) b l q (D.val σ q v) =
        fderiv ℝ (c l) z w + ∑ j : Fin r, C j * c j z :=
      hD.trans (congrArg₂ (· + ·) hDer hSum)
    calc
      _ = _ := hP
      _ = (fderiv ℝ (c l) z w + ∑ j : Fin r, C j * c j z) - ∑ j : Fin r, C j * c j z :=
        congrArg (fun y : ℝ => y - ∑ j : Fin r, C j * c j z) (hVcoef.trans hD')
      _ = fderiv ℝ (c l) z w := add_sub_cancel_right _ _
  have hI : (∫ z, CovariantWeakSobolev.weakPartialCoefficient F g D.val b T V a i d l z * test z) =
      ∫ z, fderiv ℝ (c l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) * test z := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport test
    · rw [hPoint z (hSub hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hI]
  exact EndTensorChartWeakGreen.scalar_local_compact_ibp O (c l) test
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hO (hLocal T hT a d l) ht hCompact hSub

end ActualSmoothAdjointWeakFirst

private def originalActualTangentChartBasis
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) := by
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hz).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ,mfderivWithin_univ] using hinv0
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toLinearEquiv
  have h : LinearIndependent ℝ (chartFrame a z) := by
    change LinearIndependent ℝ (fun i : Fin 4 =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    simpa [b,Module.Basis.coe_map,Function.comp_def] using b.linearIndependent.map'
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinv)
  exact basisOfLinearIndependentOfCardEqFinrank' (chartFrame a z) h (by
    change Fintype.card (Fin 4) = Module.finrank ℝ (Model 4)
    simpa [Model] using (@finrank_euclideanSpace_fin ℝ _ 4).symm)

private theorem originalActualTangentChartBasis_value
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (i : Fin 4) :
    originalActualTangentChartBasis a z hz i = chartFrame a z i := by
  unfold originalActualTangentChartBasis
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (chartFrame a z) _ _) i

section LiteralEndChartEvaluation

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Every actual tensor evaluation is a finite bounded linear functional of
its original coefficient array at the same extended-chart point. -/
private theorem originalEndChartArray_hasItsBoundedActualEvaluation :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let W := ASDWeightedGauge.EndFiber E;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let b := ASDWeightedGauge.endCoefficientBasis;
  ∀ (a : P) (z : Model 4) (p : ℕ),
    z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a →
    let q := (extChartAt (𝓡 4) a).symm z;
    ∀ v : Fin p → TangentSpace (𝓡 4) q,
      ∃ L : EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p) →L[ℝ] W q,
        ∀ T : CovariantSobolev.Tensor (n := 4) (V := W) p,
          L (EndTensorChartWeakGreen.tensorCoefficientArray E H b T a z) = T q v := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  intro a z p hz
  let q := (extChartAt (𝓡 4) a).symm z
  let V := TangentSpace (𝓡 4) q
  intro v
  let e := trivializationAt F W a
  have hq : q ∈ e.baseSet := hz.2
  let β := originalActualTangentChartBasis a z hz.1
  let normal (d : Fin p → Fin 4) : ℝ := ∏ j, β.repr (v j) (d j)
  let C := EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p)
  let L : C →L[ℝ] W q := ∑ d : Fin p → Fin 4, ∑ l : Fin r,
    normal d • ((EuclideanSpace.proj (𝕜 := ℝ) (d,l)).smulRight ((e.symmL ℝ q) (b l)))
  refine ⟨L,?_⟩
  intro T
  let ξ (d : Fin p → Fin 4) := T q (fun j => β (d j))
  have hRead (d : Fin p → Fin 4) (l : Fin r) :
      EndTensorChartWeakGreen.tensorCoefficientArray E H b T a z (d,l) =
        b.repr (e.continuousLinearMapAt ℝ q (ξ d)) l := by
    change b.repr (e ⟨q,T q (fun j => chartFrame a z (d j))⟩).2 l = _
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq]
    have he : (fun j => chartFrame a z (d j)) = fun j => β (d j) :=
      funext fun j => (originalActualTangentChartBasis_value a z hz.1 (d j)).symm
    rw [he]
  have hFiber (d : Fin p → Fin 4) :
      (∑ l : Fin r, (b.repr (e.continuousLinearMapAt ℝ q (ξ d)) l) • ((e.symmL ℝ q) (b l))) = ξ d := by
    let x := e.continuousLinearMapAt ℝ q (ξ d)
    change (∑ l : Fin r, b.repr x l • e.symmL ℝ q (b l)) = _
    simp_rw [← map_smul]
    rw [← map_sum,b.sum_repr]
    change e.symmL ℝ q (e.continuousLinearMapAt ℝ q (ξ d)) = ξ d
    exact e.symmL_continuousLinearMapAt hq _
  have hProj (X : C) (i : EndTensorChartWeakGreen.CoefficientIndex r p) :
      EuclideanSpace.proj (𝕜 := ℝ) i X = X i := rfl
  calc
    _ = ∑ d, normal d • (∑ l : Fin r, b.repr (e.continuousLinearMapAt ℝ q (ξ d)) l •
        ((e.symmL ℝ q) (b l))) := by
      simp only [L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro l hl
      change normal d • (((EuclideanSpace.proj (𝕜 := ℝ) (d,l))
        (EndTensorChartWeakGreen.tensorCoefficientArray E H b T a z)) • (e.symmL ℝ q) (b l)) = _
      rw [hProj,hRead]
    _ = ∑ d, normal d • ξ d := by simp only [hFiber]
    _ = T q v := by
      symm
      have he : v = fun j => ∑ i, β.repr (v j) i • β i := funext fun j => (β.sum_repr (v j)).symm
      conv_lhs => rw [he]
      change (T q).toMultilinearMap (fun j => ∑ i, β.repr (v j) i • β i) = _
      rw [MultilinearMap.map_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact (T q).toMultilinearMap.map_smul_univ (fun j => β.repr (v j) (d j)) (fun j => β (d j))

end LiteralEndChartEvaluation



section OriginalChartMeasureTransport

/-- Every actual physical null set remains null after passage to the
Lebesgue measure of a fixed original compact chart. -/
private theorem originalCompactChart_aeFromMetricVolume
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ (extChartAt (𝓡 4) a).target →
      ∀ h : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂μ, h q) →
        ∀ᵐ z ∂(volume.restrict C), h ((extChartAt (𝓡 4) a).symm z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ a C hC hCt h hh
  classical
  let e := extChartAt (𝓡 4) a
  let N := toMeasurable μ {q | ¬h q}
  have hN : μ N = 0 := (measure_toMeasurable _).trans (MeasureTheory.ae_iff.mp hh)
  let f : Model 4 → ASDGeometry.Complement G := C.piecewise e.symm (fun _ => a)
  have hf : Measurable f := (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hCt
    |>.measurable_piecewise continuousOn_const hC.measurableSet
  let P : Model 4 → Prop := fun z => f z ∉ N
  have hP : MeasurableSet {z | P z} := hf ((measurableSet_toMeasurable _ _).compl)
  have hs : ∀ᵐ q ∂PhysicalChartL2Comparison.chartPhysical μ a C, P (e q) := by
    have hbad : ∀ᵐ q ∂μ, q ∉ N := MeasureTheory.compl_mem_ae_iff.mpr hN
    change ∀ᵐ q ∂ μ.restrict _, P (e q)
    filter_upwards [ae_restrict_of_ae hbad,
      PositiveWeakJetLimits.chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hq hqc
    change f (e q) ∉ N
    have heq : f (e q) = q := by
      change C.piecewise e.symm (fun _ => a) (e q) = q
      rw [Set.piecewise_eq_of_mem C _ _ hqc.2]
      exact e.left_inv hqc.1
    rw [heq]
    exact hq
  have hAE := PositiveWeakJetLimits.chartLebesgue_ae_of_physical g μ hμ a C hC hCt P hP hs
  filter_upwards [hAE,ae_restrict_mem hC.measurableSet] with z H hz
  by_contra hz'
  apply H
  rw [show f z = e.symm z from Set.piecewise_eq_of_mem C _ _ hz]
  exact subset_toMeasurable μ _ hz'

/-- The local L² norm of a literal chart coefficient is controlled by the
bound on the same physical compact restriction, with a finite density factor. -/
private theorem originalCompactChart_coefficientL2Bound
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ (extChartAt (𝓡 4) a).target →
      ∃ k : ENNReal, k ≠ ⊤ ∧
        ∀ {X : Type*} [NormedAddCommGroup X] (F : ASDGeometry.Complement G → X)
          (f : Model 4 → ℝ) (B : ℝ),
          AEStronglyMeasurable f (volume.restrict C) →
          (∀ᵐ q ∂PhysicalChartL2Comparison.chartPhysical μ a C,
            ‖f (extChartAt (𝓡 4) a q)‖ ≤ B * ‖F q‖) →
          eLpNorm f 2 (volume.restrict C) ≤ (k * ENNReal.ofReal B) * eLpNorm F 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ a C hC hCt
  obtain ⟨lo,_,hlo,_,_,hl,_⟩ := PhysicalChartL2Comparison.compact_measure_bounds g a C hC hCt
  let w := PhysicalChartL2Comparison.chartWeighted G g a C
  let volC : Measure (Model 4) := volume.restrict C
  let e := extChartAt (𝓡 4) a
  let physC := PhysicalChartL2Comparison.chartPhysical μ a C
  have hl0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hVolC : volC ≤ (ENNReal.ofReal lo)⁻¹ • w := by
    calc
      _ = (ENNReal.ofReal lo)⁻¹ • ((ENNReal.ofReal lo) • volC) := by
        rw [smul_smul,ENNReal.inv_mul_cancel hl0 ENNReal.ofReal_ne_top,one_smul]
      _ ≤ _ := smul_le_smul_left _ hl
  have hAc : w ≪ volC := MeasureTheory.withDensity_absolutelyContinuous _ _
  have hPhysC : physC ≤ μ := Measure.restrict_le_self
  have hE : AEMeasurable e physC :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hMap : Measure.map e physC = w := PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hμ C hC hCt
  let k : ENNReal := (ENNReal.ofReal lo)⁻¹ ^ (1 / (2 : ENNReal)).toReal
  refine ⟨k,ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hl0),?_⟩
  intro X _ F f B hf hbound
  have hf' : AEStronglyMeasurable f (Measure.map e physC) := by
    rw [hMap]
    exact hf.mono_ac hAc
  have hf'' := hf'.comp_aemeasurable hE
  calc
    _ ≤ k * eLpNorm f 2 w := by
      simpa only [k,volC,smul_eq_mul] using (eLpNorm_le_of_measure_le_smul (f := f) (p := (2 : ENNReal)) hVolC)
    _ = k * eLpNorm (f ∘ e) 2 physC := by rw [← hMap,eLpNorm_map_measure hf' hE]
    _ ≤ k * (ENNReal.ofReal B * eLpNorm F 2 physC) := by
      exact mul_le_mul' le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf'' hbound 2)
    _ ≤ (k * ENNReal.ofReal B) * eLpNorm F 2 μ := by
      rw [← mul_assoc]
      exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ hPhysC)

end OriginalChartMeasureTransport

section ActualAdjointWeakChartBound

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private chartOverlap metricTransitionEntry metricTransitionEntry_eq_metric
  metricTransitionEntry_bound nativeFrame_metric_expansion from
    KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse

/-- On each compact part of the original chart, the literal adjoint weak
coefficient is bounded by the prescribed native CFC array of the same tensor. -/
private theorem originalAdjointWeakCoefficient_boundedByItsCFC :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let b := ASDDomains.coefficientBasis;
  ∀ {p : ℕ} (a : P) (β : Fin p → Fin 4) (l : Fin ASDDomains.coefficientDimension)
    (C : Set (Model 4)), IsCompact C →
    C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a →
    ∃ M ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E p) (z : Model 4), z ∈ C →
      let q := (extChartAt (𝓡 4) a).symm z;
      |CovariantWeakSobolev.tensorCoefficient F b T a β l z| ≤
        M * ‖CFCMetricReadout.originalTensorReadout (V := W) F g q b (T q)‖ := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let b := ASDDomains.coefficientBasis
  intro p a β l C hC hSub
  classical
  let Q := (b.coord l).toContinuousLinearMap
  let c : ℝ := Fintype.card (Fin p → Fin 4)
  let B (z : Model 4) := ∏ i : Fin p, (1 + CovariantSobolev.chartMetric g a z (β i) (β i))
  have hB : ContinuousOn (fun z => ‖Q‖ * c * B z) C := by
    apply continuousOn_const.mul
    apply continuousOn_finsetProd
    intro i hi
    exact continuousOn_const.add <|
      (ChartMetricCoefficients.chartMetric_smooth g a (β i) (β i)).continuousOn.mono
        (fun z hz => (hSub hz).1)
  obtain ⟨M,hM⟩ := hC.bddAbove_image hB
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro T z hz
  let q := (extChartAt (𝓡 4) a).symm z
  have hz' := hSub hz
  have hov : z ∈ chartOverlap a a := ⟨hz'.1, (extChartAt (𝓡 4) a).map_target hz'.1⟩
  let t : Fin p → TangentSpace (𝓡 4) q := fun i => chartFrame a z (β i)
  let f : Fin 4 → TangentSpace (𝓡 4) q := ChartSmoothMetricFrame.nativeFrame g a z
  let h (i : Fin p) (k : Fin 4) := metricTransitionEntry g a a z (β i) k
  have hFrame (i : Fin p) : t i = ∑ k : Fin 4, h i k • f k := by
    have h0 := nativeFrame_metric_expansion g a z hz'.1 (t i)
    have he (k : Fin 4) : h i k = g.tensor q (t i) (f k) := by
      have he := metricTransitionEntry_eq_metric g a a z hov (β i) k
      have hI : (extChartAt (𝓡 4) a) q = z := (extChartAt (𝓡 4) a).right_inv hz'.1
      change h i k = g.tensor q (t i) (ChartSmoothMetricFrame.nativeFrame g a
        ((extChartAt (𝓡 4) a) q) k) at he
      rw [hI] at he
      exact he
    simpa only [he] using h0
  let CFC := CFCMetricReadout.originalTensorReadout (V := W) F g q b (T q)
  let block (j : Fin p → Fin 4) := T q (fun i => f (j i))
  have hNormSq : ‖CFC‖ ^ 2 = ∑ j : Fin p → Fin 4, ‖block j‖ ^ 2 := by
    let std := stdOrthonormalBasis ℝ F
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a std b T z hz'
    change ‖AdjointTensorChartReadout.localReadout E J g a std T z‖ = ‖CFC‖ at hNorm
    rw [← hNorm]
    exact AdjointTensorChartReadout.localReadout_norm_sq E J g a std T z hz'
  have hBlock (j : Fin p → Fin 4) : ‖block j‖ ≤ ‖CFC‖ := by
    have hS : ‖block j‖ ^ 2 ≤ ∑ k : Fin p → Fin 4, ‖block k‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖block i‖) (Finset.mem_univ j)
    rw [← hNormSq] at hS
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hS
  have hOp (j : Fin p → Fin 4) : |∏ i, h i (j i)| ≤ B z := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
      metricTransitionEntry_bound g a a z hov (β i) (j i))
  have hBNonneg : 0 ≤ B z := (abs_nonneg _).trans (hOp (fun _ => 0))
  have hSum : T q t = ∑ j : Fin p → Fin 4, (∏ i, h i (j i)) • block j := by
    have hE : t = fun i => ∑ k : Fin 4, h i k • f k := funext hFrame
    rw [hE]
    change (T q).toMultilinearMap (fun i => ∑ k : Fin 4, h i k • f k) = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun j _ => (T q).toMultilinearMap.map_smul_univ
      (fun i => h i (j i)) (fun i => f (j i))
  have hTotal : ‖T q t‖ ≤ c * (B z * ‖CFC‖) := by
    rw [hSum]
    calc
      _ ≤ ∑ j : Fin p → Fin 4, ‖(∏ i, h i (j i)) • block j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin p → Fin 4, B z * ‖CFC‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hOp j) (hBlock j) (norm_nonneg _) hBNonneg
      _ = _ := by simp [c]
  let e := trivializationAt F W a
  let v := e.continuousLinearMapAt ℝ q (T q t)
  have hCoord : CovariantWeakSobolev.tensorCoefficient F b T a β l z = Q v := by
    rw [show v = (e ⟨q,T q t⟩).2 from e.continuousLinearMapAt_apply_of_mem ℝ hz'.2 _]
    rfl
  have hNorm : ‖v‖ = ‖T q t‖ := by
    change ‖e.continuousLinearMapAt ℝ q (T q t)‖ = ‖T q t‖
    rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hz'.2]
    exact AdjointUnitaryFrame.trivialization_norm E J a q hz'.2 _
  calc
    _ = ‖Q v‖ := by rw [hCoord,Real.norm_eq_abs]
    _ ≤ ‖Q‖ * ‖v‖ := Q.le_opNorm v
    _ ≤ ‖Q‖ * c * B z * ‖CFC‖ := by
      rw [hNorm]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTotal (norm_nonneg Q)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hM ⟨z,hz,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)

end ActualAdjointWeakChartBound

section ActualPhiCartanCFCSlot

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private jetAt_add jetAt_smul smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- Add the actual R Cartan cutoff to the physical weight of the same core.
Each measured coefficient remains the same CFC array in the original measured
adjoint frame, with its prescribed mixed exponent and a strong limit. -/
private theorem originalPhiCartan_sameCFCSlotIsStrong :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let W := ASDAdjoint.Fiber E;
  let F := ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let R := SU2Model →L[ℂ] SU2Model;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let T := ASDAdjoint.CovariantTensor E 0;
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := W) F q b;
  ∀ (k j : ℕ) (d : Fin j → Fin 4) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 k;
    let Source := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 k;
    ∀ (v : ℕ → Core) (x : ℕ → Source) (x0 : Source) (cR : T) (c : ℝ),
      Tendsto x atTop (𝓝 x0) →
      let phys (n : ℕ) : T := fun q => S.weight q • (v n).val.val q;
      let u := fun n : ℕ => phys n + c • cR;
      (∀ n, CovariantSobolev.SmoothTensor F (phys n)) → CovariantSobolev.SmoothTensor F cR →
      let args := fun q : P => directionMap (CovariantSobolev.metricFrame g q) (scalarWord d);
      ∀ L : Source →L[ℝ] Lp (EuclideanSpace ℝ (Fin r)) p μ,
        (∀ n, (fun q => L (x n) q) =ᵐ[μ] fun q => CF q
          (CovariantSobolev.jetAt F g D.val (phys n) j q (args q))) →
        MemLp (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) cR j) p μ →
        ∃ f : ℕ → Lp (EuclideanSpace ℝ (Fin r)) p μ, CauchySeq f ∧
          ∀ n, (fun q => f n q) =ᵐ[μ] fun q =>
            CF q (CovariantSobolev.jetAt F g D.val (u n) j q (args q)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let W := ASDAdjoint.Fiber E
  let F := ASDAdjoint.AdjointModel
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let R := SU2Model →L[ℂ] SU2Model
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let Z := EuclideanSpace ℝ (Fin r)
  let T := ASDAdjoint.CovariantTensor E 0
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := W) F q b
  intro k j d p _ v x x0 cR c hx hs hR L hL hCartan
  let args (q : P) := directionMap (CovariantSobolev.metricFrame g q) (scalarWord d)
  let phys (n : ℕ) : T := fun q => S.weight q • (v n).val.val q
  let actual (n : ℕ) := phys n + c • cR
  let cJ := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) cR j
  let slot := originalCFCCoefficientSlot r (CovariantSobolev.tensorRank 0 j) (scalarWord d)
  let partR := (slot.compLpL p μ) (hCartan.toLp cJ)
  have hpart : (fun q => partR q) =ᵐ[μ] fun q => CF q (CovariantSobolev.jetAt F g D.val cR j q (args q)) := by
    have he (q : P) : slot (cJ q) = CF q (CovariantSobolev.jetAt F g D.val cR j q (args q)) := by
      apply PiLp.ext
      intro i
      simp only [slot,originalCFCCoefficientSlot,cJ,CovariantSobolev.weightedJet,one_mul]
      rfl
    refine (slot.coeFn_compLpL (hCartan.toLp cJ)).trans ?_
    filter_upwards [hCartan.coeFn_toLp] with q hq
    rw [hq,he]
  let Zs (z : _) := L z + c • partR
  let f (n : ℕ) := Zs (x n)
  have hf : Tendsto f atTop (𝓝 (Zs x0)) := ((L.continuous.tendsto x0).comp hx).add tendsto_const_nhds
  refine ⟨f,hf.cauchySeq,?_⟩
  intro n
  have hsum (q : P) : CovariantSobolev.jetAt F g D.val (actual n) j q (args q) =
      CovariantSobolev.jetAt F g D.val (phys n) j q (args q) +
        c • CovariantSobolev.jetAt F g D.val cR j q (args q) := by
    rw [jetAt_add E J g A D (phys n) (c • cR) (hs n) (smooth_smul E J cR hR c),
      jetAt_smul E J g A D cR hR c]
  have hslot : (fun q => Zs (x n) q) =ᵐ[μ] fun q => CF q (CovariantSobolev.jetAt F g D.val (actual n) j q (args q)) := by
    filter_upwards [Lp.coeFn_add (L (x n)) (c • partR),Lp.coeFn_smul c partR,hL n,hpart] with q hA hS hLq hRq
    change (L (x n) + c • partR) q = _
    rw [hA,Pi.add_apply,hS,Pi.smul_apply,hLq,hRq,hsum,map_add,map_smul]
  exact hslot

end ActualPhiCartanCFCSlot

section NativeFiniteCFCArrays

variable {I B : Type*} [Fintype I] [Fintype B]

/-- The native finite array and its exact fibre blocks carry the same square
sum. This estimate also controls the difference between two arrays. -/
private theorem originalCFCArray_norm_le_sumOfBlocks (a : EuclideanSpace ℝ (I × B)) :
    ‖a‖ ≤ ∑ i : I, ‖WithLp.toLp 2 (fun b : B => a (i,b))‖ := by
  classical
  let α (i : I) := ‖WithLp.toLp 2 (fun b : B => a (i,b))‖
  have hSq : ‖a‖ ^ 2 = ∑ i : I, (α i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    symm
    exact EuclideanSpace.real_norm_sq_eq _ 
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
    (hSq.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)))

end NativeFiniteCFCArrays

section ActualAdjointFirstArrayAssembly

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Assemble the original individual physical first CFC directions into
the same actual strong L² first tensor array. -/
private theorem originalActualAdjointFirstSlots_assemblePhysicalLp :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let V := ASDAdjoint.CovariantTensor E 0;
  let AdjMap := F →L[ℝ] F;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F W a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ (X : ℕ → V) (hSmooth : ∀ n, CovariantSobolev.SmoothTensor F (X n)),
    let TX (n : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g A D (X n) (hSmooth n) 1;
    let read (n : ℕ) (q : P) := CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b (TX n q);
    (∀ d : Fin 1 → Fin 4, ∃ x : ℕ → Lp (EuclideanSpace ℝ (Fin r)) 2 μ, CauchySeq x ∧
      ∀ n, (fun q => x n q) =ᵐ[μ] fun q => CFCMetricReadout.originalFiberIsometry (V := W) F q b
        (TX n q (fun i => CovariantSobolev.metricFrame g q (d i)))) →
    ∃ (f : ℕ → Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ) (f0 : Lp _ 2 μ),
      Tendsto f atTop (𝓝 f0) ∧ ∀ n, (fun q => f n q) =ᵐ[μ] read n := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  intro hAdj hTan X hSmooth hSlots
  choose x hx hLiteral using hSlots
  let TX (n : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g A D (X n) (hSmooth n) 1
  let read (n : ℕ) (q : P) := CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b (TX n q)
  have hBlock (n : ℕ) (q : P) (d : Fin 1 → Fin 4) :
      WithLp.toLp 2 (fun l : Fin r => read n q (d,l)) =
      CFCMetricReadout.originalFiberIsometry (V := W) F q b
        (TX n q (fun i => CovariantSobolev.metricFrame g q (d i))) := by
    apply PiLp.ext
    intro i
    simp only [read,CFCMetricReadout.originalTensorReadout_full_value,CFCMetricReadout.originalFiberIsometry_full_value]
    rfl
  have hMeas (n : ℕ) : AEStronglyMeasurable (read n) μ := by
    have hRaw : AEMeasurable (fun q => (read n q).ofLp) μ := by
      apply AEMeasurable.of_eval
      rintro ⟨d,l⟩
      let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) l
      apply (L.comp_memLp (x d n)).aemeasurable.congr
      filter_upwards [hLiteral d n] with q hq
      exact congrArg (fun v : EuclideanSpace ℝ (Fin r) => v l) (hq.trans (hBlock n q d).symm)
    exact ((WithLp.measurable_toLp 2 _).comp_aemeasurable hRaw).aestronglyMeasurable
  have hB (n : ℕ) : ∀ᵐ q ∂μ, ‖read n q‖ ≤ (1 : ℝ) * ∑ d, ‖x d n q‖ := by
    filter_upwards [ae_all_iff.mpr fun d => hLiteral d n] with q hq
    rw [one_mul]
    apply (originalCFCArray_norm_le_sumOfBlocks (read n q)).trans_eq
    apply Finset.sum_congr rfl
    intro d _
    exact congrArg norm ((hBlock n q d).trans (hq d).symm)
  have hD (n m : ℕ) : ∀ᵐ q ∂μ,
      ‖read n q - read m q‖ ≤ (1 : ℝ) * ∑ d, ‖x d n q - x d m q‖ := by
    filter_upwards [ae_all_iff.mpr fun d => hLiteral d n,ae_all_iff.mpr fun d => hLiteral d m] with q hn hm
    rw [one_mul]
    apply (originalCFCArray_norm_le_sumOfBlocks (read n q-read m q)).trans_eq
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg norm
    change originalCFCCoefficientSlot r 1 d (read n q-read m q) = _
    rw [map_sub]
    exact congrArg₂ Sub.sub ((hBlock n q d).trans (hn d).symm) ((hBlock m q d).trans (hm d).symm)
  obtain ⟨f,hf,hCauchy⟩ := originalEndCauchy_transfersFromCommonFrame read x 1 (by norm_num)
    hMeas hB hD hx
  obtain ⟨f0,hf0⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨f,f0,hf0,hf⟩

end ActualAdjointFirstArrayAssembly

section CompactUniformWeakScalarLimit

/-- The ordinary uniform convergence of the actual zero coefficient implies
its local strong L² convergence on each original compact test domain. -/
private theorem originalCompactUniformScalar_givesItsStrongL2
    (C : Set (Model 4)) (hC : IsCompact C) (f : ℕ → Model 4 → ℝ) (g : Model 4 → ℝ)
    (hf : ∀ n, ContinuousOn (f n) C) (hg : ContinuousOn g C)
    (hDiff : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ C, ‖f n z-g z‖ < ε) :
    MemLp g 2 (volume.restrict C) ∧
      Tendsto (fun n => eLpNorm (fun z => f n z-g z) 2 (volume.restrict C)) atTop (𝓝 0) := by
  refine ⟨PositiveWeakJetLimits.continuousOn_compact_memLp C hC g hg,?_⟩
  let ν := (volume : Measure (Model 4)).restrict C
  let K : ENNReal := ν Set.univ ^ ((2 : ENNReal).toReal)⁻¹
  have hν : ν Set.univ ≠ ⊤ := by
    simpa only [ν,Measure.restrict_apply_univ] using hC.measure_lt_top.ne
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hν
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,?_⟩
  intro a ha
  have hOpen : IsOpen {ε : ℝ | K * ENNReal.ofReal ε < a} :=
    isOpen_lt ((ENNReal.continuous_const_mul hK).comp ENNReal.continuous_ofReal) continuous_const
  have hZero : (0 : ℝ) ∈ {ε : ℝ | K * ENNReal.ofReal ε < a} := by simpa using ha
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : K * ENNReal.ofReal δ < a := by
    apply hs
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hδ.le]
    dsimp [δ]
    linarith
  filter_upwards [hDiff δ hδ] with n hn
  have hBound : ∀ᵐ z ∂ν, ‖f n z-g z‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact (hn z hz).le
  have hN := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
    (((hf n).sub hg).aestronglyMeasurable hC.measurableSet) hBound
  exact hN.trans_lt hδa

end CompactUniformWeakScalarLimit

section ActualAdjointFirstCoefficientInverse

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- At the same physical point the original degree-one CFC array determines
the actual multilinear tensor, using its prescribed directions and frame. -/
private theorem originalAdjointFirstCFC_hasContinuousLiteralInverse :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  ∀ q : P,
    let R := CovariantSobolev.JetValue (n := 4) (r := r) 0 1;
    let T := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (W q);
    let read := CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b;
    ∃ I : R →L[ℝ] T, (∀ t, I (read t) = t) ∧ ∀ a, read (I a) = a := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  intro q
  classical
  let R := CovariantSobolev.JetValue (n := 4) (r := r) 0 1
  let T := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (W q)
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let β := (CFCMetricReadout.originalMetricONB g q).toBasis.map e
  have hβ (i : Fin 4) : β i = CovariantSobolev.metricFrame g q i := by
    change e ((CFCMetricReadout.originalMetricONB g q) i) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i,e.apply_symm_apply]
  let C := CFCMetricReadout.originalFiberIsometry (V := W) F q b
  let Cef := (CovariantSobolev.fiberCoordinates F (V := W) q).trans (originalModelCFCCoefficientEquiv r b)
  have hC (v : W q) : C v = Cef v :=
    original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q v
  let slice (i : Fin 4) := originalCFCCoefficientSlot r 1 (fun _ => i)
  let recover (i : Fin 4) := Cef.symm.toContinuousLinearMap.comp (slice i)
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := β.finiteDimensional_of_finite
  let coord (i : Fin 4) : TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (β.coord i)
  let L (a : R) : T := ∑ i : Fin 4,
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 1) (recover i a)).compContinuousLinearMap (fun _ => coord i)
  let Lin : R →ₗ[ℝ] T := {
    toFun := L
    map_add' := by
      intro a a'
      ext d
      simp [L,map_add,Finset.sum_add_distrib,smul_add]
    map_smul' := by
      intro c a
      ext d
      simp [L,map_smul,Finset.smul_sum,smul_smul,mul_comm] }
  let I : R →L[ℝ] T := Lin.toContinuousLinearMap
  have hApply (a : R) (i : Fin 4) :
      I a (fun _ => β i) = Cef.symm (slice i a) := by
    have hD (j : Fin 4) : coord j (β i) = if j = i then 1 else 0 := by
      change (β.coord j) (β i) = _
      simp only [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,eq_comm]
    change L a (fun _ => β i) = _
    simp only [L,ContinuousMultilinearMap.sum_apply]
    calc
      _ = ∑ j : Fin 4, (if j = i then (1 : ℝ) else 0) • recover j a := by
        apply Finset.sum_congr rfl
        intro j _
        change (∏ _ : Fin 1, coord j (β i)) • recover j a = _
        rw [Fin.prod_univ_one,hD]
      _ = (if i = i then (1 : ℝ) else 0) • recover i a := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          rw [if_neg hj,zero_smul]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      _ = Cef.symm (slice i a) := by
        rw [if_pos rfl,one_smul]
        rfl
  let read := CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b
  have hSlot (i : Fin 4) (t : T) : slice i (read t) = Cef (t (fun _ => β i)) := by
    rw [← hC]
    apply PiLp.ext
    intro l
    simp only [slice,read,originalCFCCoefficientSlot,CFCMetricReadout.originalTensorReadout_full_value,
      C,CFCMetricReadout.originalFiberIsometry_full_value,hβ]
    rfl
  refine ⟨I,?_,?_⟩
  · intro t
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 1 => β)
    intro d
    have hd : (fun i => β (d i)) = (fun _ : Fin 1 => β (d 0)) := by
      funext i
      rw [Subsingleton.elim i 0]
    change I (read t) (fun i => β (d i)) = t (fun i => β (d i))
    rw [hd,hApply,hSlot,Cef.symm_apply_apply]
  · intro a
    change read (I a) = a
    apply PiLp.ext
    rintro ⟨d,l⟩
    have hd : d = fun _ => d 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hd]
    have hs := hSlot (d 0) (I a)
    rw [hApply,Cef.apply_symm_apply] at hs
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin r) => v l) hs
    exact he

end ActualAdjointFirstCoefficientInverse

section ActualAdjointPhysicalFirstLimit

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Recover the same literal first covariant tensor from its strong physical
CFC array. Its chart coefficients converge in the very Lebesgue L² norms of
the original weak equation. -/
theorem originalStrongFirstCFC_recoversActualChartLimits :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let μ := S.measure;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let R := CovariantSobolev.JetValue (n := 4) (r := r) 0 1;
  let T := ASDAdjoint.CovariantTensor E 1;
  let read := fun q : P => CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b;
  ASDGeometry.MetricVolumeCondition G g μ →
  ∀ (V : ℕ → T) (f : ℕ → Lp R 2 μ) (f0 : Lp R 2 μ),
    Tendsto f atTop (𝓝 f0) →
    (∀ n, ∀ᵐ q ∂μ, f n q = read q (V n q)) →
    (∀ n a d l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a)
      (CovariantWeakSobolev.tensorCoefficient F b (V n) a d l)) →
    ∃ V0 : T, (∀ q, read q (V0 q) = f0 q) ∧
      ∀ a d l C, IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a →
        let h := CovariantWeakSobolev.tensorCoefficient F b V0 a d l;
        MemLp h 2 (volume.restrict C) ∧
        Tendsto (fun n =>
          eLpNorm (fun z => CovariantWeakSobolev.tensorCoefficient F b (V n) a d l z - h z)
            2 (volume.restrict C)) atTop (𝓝 0) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let R := CovariantSobolev.JetValue (n := 4) (r := r) 0 1
  let T := ASDAdjoint.CovariantTensor E 1
  let read := fun q : P => CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b
  intro hμ V f f0 hF hCore hSmooth
  choose I hLeft hRight using originalAdjointFirstCFC_hasContinuousLiteralInverse S
  let V0 : T := fun q => I q (f0 q)
  refine ⟨V0,fun q => hRight q (f0 q),?_⟩
  obtain ⟨s,hs,hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hQc : ∀ᵐ q ∂μ, (∀ n, f n q = read q (V n q)) ∧
      Tendsto (fun n => f (s n) q) atTop (𝓝 (f0 q)) := by
    filter_upwards [ae_all_iff.mpr hCore,hsae] with q h1 h2
    exact ⟨h1,h2⟩
  intro a d l C hC hSub
  let e := extChartAt (𝓡 4) a
  let c := trivializationAt F W a
  let volC : Measure (Model 4) := volume.restrict C
  let h (V : T) := CovariantWeakSobolev.tensorCoefficient F b V a d l
  obtain ⟨M,hM,hB⟩ := originalAdjointWeakCoefficient_boundedByItsCFC S a d l C hC hSub
  have hCt : C ⊆ e.target := fun z hz => (hSub hz).1
  obtain ⟨k,hk,hL2⟩ := originalCompactChart_coefficientL2Bound G g μ hμ a C hC hCt
  have hQcChart := originalCompactChart_aeFromMetricVolume G g μ hμ a C hC hCt _ hQc
  have hMeas (n : ℕ) : MemLp (h (V n)) 2 volC := hSmooth n a d l C hC hSub
  have hAElim : ∀ᵐ z ∂volC, Tendsto (fun n => h (V (s n)) z) atTop (𝓝 (h V0 z)) := by
    filter_upwards [hQcChart,ae_restrict_mem hC.measurableSet] with z hz hzc
    let q := e.symm z
    let args := fun i : Fin 1 => chartFrame a z (d i)
    let Q := (b.coord l).toContinuousLinearMap
    let val : R → ℝ := fun v => Q (c.continuousLinearMapAt ℝ q (I q v args))
    have hVal : Continuous val := by
      have hI : Continuous (fun v : R => I q v args) :=
        continuous_eval_const args |>.comp (I q).continuous
      exact Q.continuous.comp ((c.continuousLinearMapAt ℝ q).continuous.comp hI)
    have hEq (t : T) : h t z = Q (c.continuousLinearMapAt ℝ q (t q args)) := by
      rw [c.continuousLinearMapAt_apply_of_mem ℝ (hSub hzc).2]
      rfl
    have hv0 : h V0 z = val (f0 q) := hEq V0
    have hvn (n : ℕ) : h (V (s n)) z = val (f (s n) q) := by
      rw [hEq]
      change _ = Q (c.continuousLinearMapAt ℝ q (I q (f (s n) q) args))
      rw [hz.1 (s n),hLeft]
    rw [hv0]
    have hvlim : Tendsto (fun n => f (s n) q) atTop (𝓝 (f0 q)) := hz.2
    have H := ((hVal.tendsto (f0 q)).comp hvlim)
    change Tendsto (fun n => val (f (s n) q)) atTop (𝓝 (val (f0 q))) at H
    simpa only [hvn] using H
  have hVMeas : AEStronglyMeasurable (h V0) volC :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMeas (s n)).aestronglyMeasurable) hAElim
  have h0Bound : eLpNorm (h V0) 2 volC ≤ (k * ENNReal.ofReal M) * eLpNorm (f0 : P → R) 2 μ := by
    apply hL2 _ _ _ hVMeas
    filter_upwards [PositiveWeakJetLimits.chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hq
    have hp := hB V0 (e q) hq.2
    change |h V0 (e q)| ≤ M * ‖read (e.symm (e q)) (V0 (e.symm (e q)))‖ at hp
    rw [e.left_inv hq.1] at hp
    have hI : read q (V0 q) = f0 q := hRight q (f0 q)
    rw [hI] at hp
    change ‖h V0 (e q)‖ ≤ _
    rwa [Real.norm_eq_abs]
  have hK : k * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top
  constructor
  · exact h0Bound.trans_lt (ENNReal.mul_lt_top hK.lt_top (Lp.memLp f0).eLpNorm_lt_top)
  · have hDiff (n : ℕ) : eLpNorm (fun z => h (V n) z-h V0 z) 2 volC ≤
        (k * ENNReal.ofReal M) * edist (f n) f0 := by
      rw [Lp.edist_def]
      apply hL2 _ _ _ ((hMeas n).aestronglyMeasurable.sub hVMeas)
      have hFn : ∀ᵐ q ∂PhysicalChartL2Comparison.chartPhysical μ a C, f n q = read q (V n q) :=
        ae_restrict_of_ae (hCore n)
      filter_upwards [hFn,PositiveWeakJetLimits.chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hFq hq
      have hv := hB (V n-V0) (e q) hq.2
      rw [e.left_inv hq.1] at hv
      have hSub' : h (V n-V0) (e q) = h (V n) (e q) - h V0 (e q) := by
        let z := e q
        let v := e.symm z
        let args := fun i : Fin 1 => chartFrame a z (d i)
        have he (t : T) : h t z = b.coord l (c.continuousLinearMapAt ℝ v (t v args)) := by
          rw [c.continuousLinearMapAt_apply_of_mem ℝ (hSub hq.2).2]
          rfl
        rw [he,he,he]
        change b.coord l (c.continuousLinearMapAt ℝ v (V n v args - V0 v args)) = _
        rw [map_sub,map_sub]
      change |h (V n-V0) (e q)| ≤ M * ‖read q ((V n-V0) q)‖ at hv
      have hI : read q (V0 q) = f0 q := hRight q (f0 q)
      have hF' : read q (V n q) = f n q := Eq.symm hFq
      rw [hSub',Pi.sub_apply,map_sub,hI,hF'] at hv
      change ‖h (V n) (e q)-h V0 (e q)‖ ≤ M * ‖f n q-f0 q‖
      rwa [Real.norm_eq_abs]
    have hDist := hF.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => f0) atTop (𝓝 f0))
    have hMul : Tendsto (fun n => (k * ENNReal.ofReal M) * edist (f n) f0) atTop (𝓝 0) := by
      simpa only [edist_self,mul_zero,Function.comp_def] using
        ((ENNReal.continuous_const_mul hK).tendsto (edist f0 f0)).comp hDist
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul (fun _ => bot_le) hDiff

end ActualAdjointPhysicalFirstLimit


section ActualAdjointUniformPhysicalLimit
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Strong zero L∞ convergence in the fixed normalized Sobolev component
gives uniform convergence of the actual continuous physical adjoint values.
The same Cartan correction is added to both sections. -/
private theorem originalNormalizedCore_tendsUniformlyToPhysicalValue :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDAdjoint.AdjointModel;
  let V := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let T := ASDAdjoint.CovariantTensor E 0;
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (q₀ : P) (k : ℕ), 4 ≤ k →
    let C := ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 k;
    let Vn := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 k;
    let W := ASDDomains.Sobolev E J S.atlas g μ A D 0 k;
    ∀ (v : ℕ → C) (x : ℕ → Vn) (x0 : Vn) (w : W) (X cR : T) (c : ℝ),
      (∀ n, (x n).val = ASDDomains.jetMap E J S.atlas g μ A D 0 k (v n)) →
      x0.val = w.val → Tendsto x atTop (𝓝 x0) →
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 0 k S.weight w (X-c • cR) →
      let Y (n : ℕ) (q : P) : V q := S.weight q • (v n).val.val q 0 + c • cR q 0;
      (∀ n, Continuous (fun q : P => (⟨q,Y n q⟩ : TotalSpace F V))) →
      Continuous (fun q : P => (⟨q,X q 0⟩ : TotalSpace F V)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : P, ‖Y n q-X q 0‖ < ε := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let T := ASDAdjoint.CovariantTensor E 0
  intro hGeom hWeight q0 k hk v x x0 w X cR c hx h0 hLim hReal hY hX
  let Y (n : ℕ) (q : P) : V q := S.weight q • (v n).val.val q 0 + c • cR q 0
  letI : Measure.IsOpenPosMeasure μ := (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  obtain ⟨L,hL⟩ := (originalNormalizedScalar_hasItsHigherProductReads S hGeom q0 k 0 (by omega)).2
    (by omega)
  let C := originalCFCCoefficientSlot r 0 (0 : Fin 0 → Fin 4)
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry (V := V) F q b
  let vBound (a : _) := (C.compLpL ∞ μ) (L a)
  have ht : Tendsto (fun n => vBound (x n)) atTop (𝓝 (vBound x0)) :=
    (((C.compLpL ∞ μ).continuous.comp L.continuous).tendsto x0).comp hLim
  have h0Array (q : P) (U : T) : C (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) U q) =
      CF q (U q 0) := by
    apply PiLp.ext
    intro i
    simp only [C,CF,originalCFCCoefficientSlot,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalFiberIsometry_full_value,one_mul]
    refine congrArg (fun a => CovariantSobolev.metricFiberCoefficient F b q (U q a) i) ?_
    exact Subsingleton.elim _ _
  have hJet0 (q : P) (U : T) : CovariantSobolev.weightedJet F g D.val b (fun _ => 1) U 0 q =
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) U q := by
    apply PiLp.ext
    intro i
    simp only [CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet,one_mul]
    exact congrArg (fun a => CovariantSobolev.metricFiberCoefficient F b q (U q a) i.2)
      (Subsingleton.elim _ _)
  have hCore (n : ℕ) : ∀ᵐ q ∂μ, vBound (x n) q = CF q ((v n).val.val q 0) := by
    let idx : Fin (k+1) := 0
    have hRaw : (fun q => ((x n).val.ofLp idx) q) =ᵐ[μ]
        CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (v n).val.val 0 :=
      by rw [hx n]; exact ((v n).val.property.2 idx).coeFn_toLp
    filter_upwards [C.coeFn_compLpL (L (x n)),hL (x n),hRaw] with q he hq hv
    have hq' : L (x n) q = ((x n).val.ofLp idx) q := hq
    have hRead := hq'.trans (hv.trans (hJet0 q (v n).val.val))
    exact he.trans ((congrArg C hRead).trans (h0Array q (v n).val.val))
  have hActual : ∀ᵐ q ∂μ, CF q (X q 0 - c • cR q 0) = S.weight q • vBound x0 q := by
    filter_upwards [C.coeFn_compLpL (L x0),hL x0,hReal] with q he hq hr
    change CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (X-c • cR) q =
      S.weight q • (ASDDomains.zeroJet E J S.atlas g μ A D 0 k w) q at hr
    have hr' := congrArg C hr
    rw [h0Array,map_smul] at hr'
    change CF q (X q 0 - c • cR q 0) = _ at hr'
    rw [show vBound x0 q = C (L x0 q) from he,hq]
    rw [h0]
    exact hr'
  have hGap (n : ℕ) : Continuous (fun q => ‖Y n q-X q 0‖) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    let e := trivializationAt F V a
    have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt F V a
    have h₁ : ContinuousAt (fun q => (e (⟨q,Y n q⟩ : TotalSpace F V)).2) a :=
      ((e.continuousAt (e.mem_source.mpr ha)).snd).comp (hY n).continuousAt
    have h₂ : ContinuousAt (fun q => (e (⟨q,X q 0⟩ : TotalSpace F V)).2) a :=
      ((e.continuousAt (e.mem_source.mpr ha)).snd).comp hX.continuousAt
    apply (h₁.sub h₂).norm.congr
    filter_upwards [e.open_baseSet.mem_nhds ha] with q hq
    change ‖(e (⟨q,Y n q⟩ : TotalSpace F V)).2 - (e (⟨q,X q 0⟩ : TotalSpace F V)).2‖ =
      ‖Y n q - X q 0‖
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq,← e.continuousLinearMapAt_apply_of_mem ℝ hq,← map_sub,
      ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hq]
    exact AdjointUnitaryFrame.trivialization_norm E J a q hq _
  apply originalContinuousZeroDiscrepancy_hasUniformLimit (fun n => vBound (x n)) (vBound x0) ht
    (fun n q => ‖Y n q-X q 0‖) hGap
  intro n
  filter_upwards [hCore n,hActual] with q hn hq
  have hE : CF q (Y n q-X q 0) = S.weight q • (vBound (x n) q - vBound x0 q) := by
    change CF q (S.weight q • (v n).val.val q 0 + c • cR q 0-X q 0) = _
    rw [show S.weight q • (v n).val.val q 0 + c • cR q 0-X q 0 =
      S.weight q • (v n).val.val q 0 - (X q 0-c • cR q 0) by abel]
    rw [map_sub,map_smul,← hn,hq,smul_sub]
  rw [← (CF q).norm_map (Y n q-X q 0),hE,norm_smul,Real.norm_of_nonneg (hWeight.1.2.1 q).1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (hWeight.1.2.1 q).2

end ActualAdjointUniformPhysicalLimit


section OriginalSamePhysicalCartanCoreWitness
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private smooth_add smooth_smul orbifold_add orbifold_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- One original B1503 core sequence, read in its original closed Sobolev
subspace, gives the same smooth physical and Cartan-corrected approximants. -/
theorem originalPhysicalCartan_hasItsActualNormalizedCoreWitness :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ s : Completion.Surface disk, ∃ w : Model 4 → ℝ,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    ContDiffOn ℝ ∞ w U ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
      w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z)) ∧
    (∀ (j : ℤ) (z : Model 4), z ∈ U → w (ASDAdjoint.deckCoordinates ν j z) = w z) ∧
    (∀ z ∈ U, 0 < w z)) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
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
    (∀ e, ∃ z : cyl, off e z) →
    (∀ (e : Bool) (m : ℕ),
      let Am := em e '' {z : cyl | z.2.val ∈ Icc ((3 / 2 : ℝ)+m) (3+m)};
      let Bm := em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ)+m) (13/4+m)};
      IsCompact Am ∧ IsOpen Bm ∧ Am ⊆ Bm) →

  let F := ASDAdjoint.AdjointModel;
  let T := ASDAdjoint.CovariantTensor E 0;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g S.measure Aref Dref 0 (S.order+1);
  let U := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g S.measure Aref Dref 0 (S.order+1);
  let W := ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref 0 (S.order+1);
  ∀ cR : T, CovariantSobolev.SmoothTensor F cR →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
    ∀ (w : W) (X : T) (c : ℝ),
      ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref 0 (S.order+1)
        S.weight w (X - c • cR) →
      Continuous (fun q : P => (⟨q,X q 0⟩ : TotalSpace F (ASDAdjoint.Fiber E))) →
      ∃ (v : ℕ → Core) (x : ℕ → U) (x0 : U),
        let physical (n : ℕ) : T := fun q => S.weight q • (v n).val.val q;
        let Xn (n : ℕ) : T := physical n + c • cR;
        (∀ n, (x n).val = ASDDomains.jetMap E J S.atlas g S.measure Aref Dref 0 (S.order+1) (v n)) ∧
        x0.val = w.val ∧ Tendsto x atTop (𝓝 x0) ∧
        (∀ n, CovariantSobolev.SmoothTensor F (physical n)) ∧
        (∀ n, CovariantSobolev.SmoothTensor F (Xn n)) ∧
        (∀ n, ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Xn n)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, ‖Xn n q 0-X q 0‖ < ε := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let F := ASDAdjoint.AdjointModel
  let T := ASDAdjoint.CovariantTensor E 0
  let μ := S.measure
  intro hGeom hFlat hWeight hLift hRegular hAdj hTan region readTime
    hOpen hDisjoint hRegion hRead hHeight hReadCont hNonempty hShells cR hcR hoR w X c hw hX
  let U := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 (S.order+1)
  let embed := ASDDomains.jetMap E J S.atlas g μ A D 0 (S.order+1)
  obtain ⟨v,_,hv,hcores⟩ := originalPhysicalCompactCoreSequence S hGeom hFlat hWeight hLift
    hRegular hAdj hTan region readTime hOpen hDisjoint hRegion hRead hHeight hReadCont hNonempty
    hShells (S.order+1) w
  have hU := AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ A D 0 (S.order+1)
  let x (n : ℕ) : U := ⟨embed (v n),by
    change embed (v n) ∈ (U : Set _)
    rw [hU]
    exact subset_closure (Set.mem_range_self _)⟩
  let x0 : U := ⟨w.val,by
    change w.val ∈ (U : Set _)
    rw [hU]
    exact w.property⟩
  have hx : Tendsto x atTop (𝓝 x0) := tendsto_subtype_rng.mpr hv
  obtain ⟨z,hz⟩ := hNonempty false
  let q0 : P := ASDGeometry.endPoint G false z hz
  let physical (n : ℕ) : T := fun q => S.weight q • (v n).val.val q
  let Xn (n : ℕ) : T := physical n + c • cR
  have hPhysical (n : ℕ) : CovariantSobolev.SmoothTensor F (physical n) := (hcores n).2.1
  have hOphysical (n : ℕ) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (physical n) := (hcores n).2.2.1
  have hSX (n : ℕ) : CovariantSobolev.SmoothTensor F (Xn n) :=
    smooth_add E J (physical n) (c • cR) (hPhysical n) (smooth_smul E J cR hcR c)
  have hOX (n : ℕ) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Xn n) :=
    orbifold_add E S.atlas 0 (physical n) (c • cR) (hOphysical n) (orbifold_smul E S.atlas 0 cR hoR c)
  have hCont (n : ℕ) : Continuous (fun q : P => (⟨q,Xn n q 0⟩ : TotalSpace F (ASDAdjoint.Fiber E))) :=
    (OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E J (Xn n) (hSX n)).continuous
  have hUniform := originalNormalizedCore_tendsUniformlyToPhysicalValue S hGeom hWeight q0
    (S.order+1) (by have hm := hGeom.order_admissible; omega) v x x0 w X cR c
    (fun _ => rfl) rfl hx hw hCont hX
  exact ⟨v,x,x0,fun _ => rfl,rfl,hx,hPhysical,hSX,hOX,hUniform⟩

end OriginalSamePhysicalCartanCoreWitness


section ActualOriginalPhysicalNormalizedCartanSlots
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)
open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- The original normalized core sequence and original Cartan coefficient
give strong reads of each allowed physical ordered jet. -/
private theorem originalPhysicalNormalizedAndCartan_giveTheirSamePositiveReads :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let W := ASDAdjoint.Fiber E;
  let F := ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let R := SU2Model →L[ℂ] SU2Model;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := W) F q b;
  let T := ASDAdjoint.CovariantTensor E 0;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →

  ∀ (q₀ : P),
  ∀ (m : ℕ) (v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 (m+1))
    (x : ℕ → AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 (m+1))
    (x0 : AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 (m+1))
    (cR : T) (c : ℝ),
    let phys (n : ℕ) : T := fun q => S.weight q • (v n).val.val q;
    let actual (n : ℕ) : T := phys n + c • cR;
    let weightRead (s : List (Fin 4)) (n : ℕ) (q : P) : R :=
      ASDAdjoint.conjugateInFrame E q
        (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q))
        (CovariantSobolev.jetAt F g D.val (actual n) s.length q
          (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)));
    let cartan j := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) cR j;
    Tendsto x atTop (𝓝 x0) →
    (∀ n, CovariantSobolev.SmoothTensor F (phys n)) →
    CovariantSobolev.SmoothTensor F cR →
    ((∀ j, MemLp (cartan j) ∞ μ) ∧ ∀ j, MemLp (cartan (j+1)) 2 μ ∧ MemLp (cartan (j+1)) 4 μ) →
    (∀ n, (x n).val = ASDDomains.jetMap E J S.atlas g μ A D 0 (m+1) (v n)) →
    ∃ M ≥ (0 : ℝ), ∀ (s : List (Fin 4)) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ m+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
      ∃ f : ℕ → Lp R (physicalProductExponent e) μ, CauchySeq f ∧ (∀ n, ‖f n‖ ≤ M) ∧
        ∀ n, (fun q => f n q) =ᵐ[μ] weightRead s n := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hGeom hWeight hTan red hRegular region hOpen hEnd q0 m v x x0 cR c
    hx hPhysical hcR hCartan hEmbed
  apply originalPhiCartan_hasAllItsAllowedStrongSlots S m v x x0 cR c hx hPhysical hcR hCartan
  exact originalPhysicalCore_hasAllItsWeightReads S hGeom hWeight hTan red hRegular
    region hOpen hEnd q0 m v x hEmbed

end ActualOriginalPhysicalNormalizedCartanSlots


section ActualCutoffCartanNativeMixedReads
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The literal R-end cutoff of the same parallel Cartan section has every
positive physical read in the fixed mixed exponents. -/
private theorem originalCutoffCartan_hasItsActualNativeMixedReads :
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
  let ad := ASDAdjoint.AdjointModel;

  let T := ASDAdjoint.CovariantTensor E 0;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Continuous (readTime e)) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q =>
        (@ite ℝ (q ∈ region false) (Classical.propDecidable _)
          (Real.smoothTransition (readTime false q - 2)) 0) • ζ q;
      CovariantSobolev.SmoothTensor ad cR →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
    let coeff := fun j => CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) cR j;
    (∀ j, MemLp (coeff j) ∞ S.measure) ∧
    ∀ j, MemLp (coeff (j+1)) 2 S.measure ∧ MemLp (coeff (j+1)) 4 S.measure := by
  classical
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  letI : BorelSpace P := ⟨rfl⟩
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Adj := ASDAdjoint.Fiber E
  let μ : Measure P := S.measure
  let b := ASDDomains.coefficientBasis
  let T := ASDAdjoint.CovariantTensor E 0
  intro hGeom hAdj hTan region readTime hOpen hDisjoint hRegion hRead hCont ζ hζ hcR hOrb
  let cR : T := fun q =>
    (@ite ℝ (q ∈ region false) (Classical.propDecidable _)
      (Real.smoothTransition (readTime false q - 2)) 0) • ζ q
  obtain ⟨hZero,hTail⟩ := originalCutoffCartan_has_compact_positiveJets S
    region readTime hOpen hDisjoint hRegion hRead hCont ζ hζ hcR
  exact originalCartan_supportedPositiveSlots_haveOriginalLp S hGeom hAdj hTan cR hcR hOrb hZero hTail

end ActualCutoffCartanNativeMixedReads

run_cmd Lean.logInfo "B1527:STRICT_SPLIT_7971_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
