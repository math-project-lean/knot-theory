import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductHasItsActualContinuousSignedTangentSections
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyVanishingSelfDualCurvatureOnItsActualCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction
noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationLiftConvergesInItsActualGlobalL2
universe u


set_option linter.unusedVariables false in
def ExpectedWholeB2769 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let TForm := ASDClosedGraph.TwoForm E
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ad) 2 0
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap)
  let density := fun F q => ‖read F q‖ ^ 2 / (2 : ℝ)
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
  let normalConvention : Prop :=
    let D := S.metricData;
    letI := G.surfaceCharts;
    letI := G.surfaceManifold;
    let chartNormalFrame := fun (C : ASDGeometry.AdaptedNormalChart G)
        (p : Completion.Surface disk) (i : Fin 2) =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap disk p))
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩);
    let axisCoordinates := fun x : Model 2 =>
      x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1;
    let quarterTurn := fun v : Model 2 =>
      -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    let normalTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.normalProjection.comp
        ((fderiv ℝ (fun z => C'.chart.symm (C.chart z)) (axisCoordinates x)).comp
          ASDGeometry.normalInclusion);
    let baseTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.baseCoordinates (C'.chart.symm (C.chart (axisCoordinates x)));
    let positiveOrthogonal := fun A : Model 2 →L[ℝ] Model 2 =>
      (∀ v w, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      let e := EuclideanSpace.basisFun (Fin 2) ℝ;
      (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 = 1;
    (∀ s : Completion.Surface disk,
      let C := D.normalCharts s;
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ C.chart.target →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
        0 < G.surfaceOrientation.topForm p v →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap disk p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 1),
            chartNormalFrame C p 0, chartNormalFrame C p 1]) ∧
    (∀ s t : Completion.Surface disk, ∀ x : Model 2,
      axisCoordinates x ∈ (D.normalCharts s).chart.source →
      (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
      let A := normalTransition (D.normalCharts s) (D.normalCharts t);
      let b := baseTransition (D.normalCharts s) (D.normalCharts t);
      positiveOrthogonal (A x) ∧ ∀ v w : Model 2,
        (fderiv ℝ A x v) w +
          (D.normalConnections t (b x) (fderiv ℝ b x v)) • quarterTurn (A x w) =
        (D.normalConnections s x v) • A x (quarterTurn w));
  0 < ν → S.GeometryConditions → normalConvention →
  S.BoundaryIsFlat → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (Pert : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (Pert.family side)),
    ∀ a : CobordismPerturbations.Solution S Pert V,
      let C := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeCore G
      let Approx := fun (y : CobordismPerturbations.EquationSpace S)
        (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
        (ac : ℕ → CobordismPerturbations.ConnectionCore S)
        (bc : ℕ → CobordismPerturbations.EquationCore S)
        (U Z : ℕ → TForm)
        (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S (ac n))) =>
        Tendsto pseq atTop (𝓝 (a.val,y)) ∧
        (∀ n, pseq n ∈ CobordismPerturbations.CoreGraph S Pert V) ∧
        ∀ n,
          (pseq n).1.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (S.order-1) (ac n) ∧
          (pseq n).2.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (S.order-2) (bc n) ∧
          ASDClosedGraph.CurvatureRepresents E (CobordismPerturbations.coreConnection S (ac n)) (U n) ∧
          CobordismPerturbations.LiftRepresents S Pert V
            (CobordismPerturbations.coreConnection S (ac n)) (R n) (Z n) ∧
          ∀ q, (bc n).val.val q = (plus (U n + Z n) q).toContinuousMultilinearMap
      let Limit := fun (F W : TForm) (U Z : ℕ → TForm) =>
        (∀ n, MemLp (read (U n)) 2 μ ∧ MemLp (read (Z n)) 2 μ ∧ MemLp (read (plus (Z n))) 2 μ) ∧
        Tendsto (fun n => eLpNorm (fun q => read (U n) q - read F q) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun q => read (plus (Z n)) q - read (plus W) q) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun q => read (Z n) q - read W q) 2 μ) atTop (𝓝 0)
      ∃ (F W : TForm),
        ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order a.val F ∧
        MemLp (read F) 2 μ ∧ MemLp (read (plus F)) 2 μ ∧
        MemLp (read W) 2 μ ∧ MemLp (read (plus W)) 2 μ ∧
        (∀ q ∈ C, W q = 0) ∧
        (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
          let q := ASDGeometry.endPoint G side p hp
          let T := ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)
          ∀ (v w : TangentSpace (𝓡 4) q),
            W q ![v,w] = (-(2 : ℝ)) •
              (g.tensor q T v • plus F q ![T,w] - g.tensor q T w • plus F q ![T,v])) ∧
        (∀ᵐ q ∂μ, plus W q = -(plus F q)) ∧
        (∀ (y : CobordismPerturbations.EquationSpace S), y.val = 0 →
          ∀ (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
            (ac : ℕ → CobordismPerturbations.ConnectionCore S)
            (bc : ℕ → CobordismPerturbations.EquationCore S)
            (U Z : ℕ → TForm)
            (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
              (CobordismPerturbations.coreConnection S (ac n))),
            Approx y pseq ac bc U Z R → Limit F W U Z) ∧
        ∃ (y : CobordismPerturbations.EquationSpace S)
          (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
          (ac : ℕ → CobordismPerturbations.ConnectionCore S)
          (bc : ℕ → CobordismPerturbations.EquationCore S)
          (U Z : ℕ → TForm)
          (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
            (CobordismPerturbations.coreConnection S (ac n))),
          y.val = 0 ∧ (a.val,y) ∈ CobordismPerturbations.NonlinearGraph S Pert V ∧
          Approx y pseq ac bc U Z R ∧ Limit F W U Z


set_option maxHeartbeats 3000000 in
private abbrev LiftIndex (r : ℕ) := (Fin 2 → Fin 4) × Fin r

private abbrev LiftValue (r : ℕ) := EuclideanSpace ℝ (LiftIndex r)

/-- A single ordered entry of the native two-form readout, placed in the original output slot. -/
private def liftEntry {r : ℕ} (p : LiftIndex r) (k : Fin 4) (j : Fin 2) :
    LiftValue r →L[ℝ] LiftValue r :=
  (PiLp.proj 2 (fun _ : LiftIndex r => ℝ) (![k,p.1 j],p.2)).smulRight
    (PiLp.single 2 p (1 : ℝ))

private theorem liftEntry_norm {r : ℕ} (p : LiftIndex r) (k : Fin 4) (j : Fin 2) :
    ‖liftEntry p k j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖z (![k,p.1 j],p.2) • (PiLp.single 2 p (1 : ℝ) : LiftValue r)‖ ≤ 1 * ‖z‖
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, one_mul]
  exact PiLp.norm_apply_le z (![k,p.1 j],p.2)

/-- The uniformly bounded measured coefficient of twice time-wedge following time-contraction.
Only the physical frame survives in the later application, not a free lift. -/
private theorem measuredTemporalRecovery {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (r : ℕ) (c : M → Fin 4 → ℝ)
    (hc : ∀ i, Measurable (fun q => c q i)) (hb : ∀ q i, |c q i| ≤ 1) :
    ∃ recover : Lp (LiftValue r) 2 μ →L[ℝ] Lp (LiftValue r) 2 μ,
      ∀ v, ∀ᵐ q ∂μ, ∀ a : LiftIndex r, recover v q a =
        (2 : ℝ) * (∑ k : Fin 4, (
          c q (a.1 0) * c q k * v q (![k,a.1 1],a.2) -
          c q (a.1 1) * c q k * v q (![k,a.1 0],a.2))) := by
  classical
  let Z := LiftValue r
  let field (q : M) : Z →L[ℝ] Z :=
    ∑ p : LiftIndex r, ∑ k : Fin 4,
      (2 : ℝ) • ((c q (p.1 0) * c q k) • liftEntry p k 1 -
        (c q (p.1 1) * c q k) • liftEntry p k 0)
  have hm : AEStronglyMeasurable field μ := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro p _
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact ((((hc (p.1 0)).mul (hc k)).aestronglyMeasurable.smul aestronglyMeasurable_const).sub
      (((hc (p.1 1)).mul (hc k)).aestronglyMeasurable.smul aestronglyMeasurable_const)).const_smul (2 : ℝ)
  have hTerm (q : M) (p : LiftIndex r) (k : Fin 4) (i j : Fin 2) :
      ‖(c q (p.1 i) * c q k) • liftEntry p k j‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hWeight : |c q (p.1 i)| * |c q k| ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (hb q (p.1 i)) (hb q k) (abs_nonneg _) zero_le_one
    simpa only [one_mul] using
      mul_le_mul hWeight (liftEntry_norm p k j) (norm_nonneg _) zero_le_one
  let b : ℝ := (Fintype.card (LiftIndex r) : ℝ) * 16
  have hFieldBound (q : M) : ‖field q‖ ≤ b := calc
    ‖field q‖ ≤ ∑ _p : LiftIndex r, ∑ _k : Fin 4, (4 : ℝ) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith [norm_sub_le ((c q (p.1 0) * c q k) • liftEntry p k 1)
        ((c q (p.1 1) * c q k) • liftEntry p k 0), hTerm q p k 0 1, hTerm q p k 1 0]
    _ = b := by norm_num [b, Finset.sum_const]
  have hFieldRead (q : M) (v : Z) (a : LiftIndex r) :
      field q v a = (2 : ℝ) * (∑ k : Fin 4, (
        c q (a.1 0) * c q k * v (![k,a.1 1],a.2) -
        c q (a.1 1) * c q k * v (![k,a.1 0],a.2))) := by
    let read : Z →L[ℝ] ℝ := PiLp.proj 2 (fun _ : LiftIndex r => ℝ) a
    have hEntry (p : LiftIndex r) (k : Fin 4) (j : Fin 2) :
        read (liftEntry p k j v) = if p = a then v (![k,p.1 j],p.2) else 0 := by
      rw [liftEntry, ContinuousLinearMap.smulRight_apply, map_smul]
      change (v (![k,p.1 j],p.2)) • ((PiLp.single 2 p (1 : ℝ) : Z) a) = _
      by_cases hp : p = a
      · subst p
        simp
      · simp [hp, Ne.symm hp]
    let term (p : LiftIndex r) (k : Fin 4) : Z :=
      (2 : ℝ) • ((c q (p.1 0) * c q k) • liftEntry p k 1 v -
        (c q (p.1 1) * c q k) • liftEntry p k 0 v)
    have hEval (p : LiftIndex r) (k : Fin 4) :
        read (term p k) = (2 : ℝ) *
          (c q (p.1 0) * c q k * (if p = a then v (![k,p.1 1],p.2) else 0) -
           c q (p.1 1) * c q k * (if p = a then v (![k,p.1 0],p.2) else 0)) := by
      change read ((2 : ℝ) • ((c q (p.1 0) * c q k) • liftEntry p k 1 v -
        (c q (p.1 1) * c q k) • liftEntry p k 0 v)) = _
      rw [map_smul,map_sub,map_smul,map_smul,hEntry,hEntry]; rfl
    have hsum : read (field q v) = ∑ p : LiftIndex r, ∑ k : Fin 4, read (term p k) := by
      have he : field q v = ∑ p : LiftIndex r, ∑ k : Fin 4, term p k := by
        rw [show field q = ∑ p : LiftIndex r, ∑ k : Fin 4,
          (2 : ℝ) • ((c q (p.1 0) * c q k) • liftEntry p k 1 -
            (c q (p.1 1) * c q k) • liftEntry p k 0) from rfl, sum_apply]
        apply Finset.sum_congr rfl
        intro p _
        rw [sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        change _ = (2 : ℝ) • ((c q (p.1 0) * c q k) • liftEntry p k 1 v -
          (c q (p.1 1) * c q k) • liftEntry p k 0 v)
        rfl
      rw [he,map_sum]
      exact Finset.sum_congr rfl (fun p _ => map_sum read _ _)
    change read (field q v) = _
    calc
      _ = ∑ p : LiftIndex r, ∑ k : Fin 4, read (term p k) := hsum
      _ = ∑ k : Fin 4, read (term a k) := by
        apply Finset.sum_eq_single a
        · intro p _ hp
          exact Finset.sum_eq_zero (fun k _ => by simpa [hp] using hEval p k)
        · intro ha
          exact (ha (Finset.mem_univ a)).elim
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by simpa using hEval a k)
  let hbLp : MemLp field ∞ μ := memLp_top_of_bound hm b (ae_of_all _ hFieldBound)
  let eval : (Z →L[ℝ] Z) →L[ℝ] Z →L[ℝ] Z := ContinuousLinearMap.id ℝ (Z →L[ℝ] Z)
  let recover : Lp Z 2 μ →L[ℝ] Lp Z 2 μ := (eval.holderL μ ∞ 2 2) (hbLp.toLp field)
  refine ⟨recover, ?_⟩
  intro v
  filter_upwards [eval.coeFn_holder (r := 2) (hbLp.toLp field) v, hbLp.coeFn_toLp]
    with q hv hq
  have he : recover v q = field q (v q) :=
    hv.trans (congrArg (fun T : Z →L[ℝ] Z => T (v q)) hq)
  intro a
  rw [he, hFieldRead]

open private wedgeWithScalar wedgeWithScalar_apply endCoefficient_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift
open private contraction_two_slots from
  KnotHolonomy.ProofExecution20261113.OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction

private def twiceOriginalTemporalInsert {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (τ : X →L[ℝ] ℝ) (t : X) (A : X [⋀^Fin 2]→L[ℝ] Y) : X [⋀^Fin 2]→L[ℝ] Y :=
  (2 : ℝ) • wedgeWithScalar τ (continuousMultilinearCurryFin1 ℝ X Y (A.toContinuousMultilinearMap.curryLeft t))

private theorem twiceOriginalTemporalInsert_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (τ : X →L[ℝ] ℝ) (t : X) (A : X [⋀^Fin 2]→L[ℝ] Y) (v w : X) :
    twiceOriginalTemporalInsert τ t A ![v,w] =
      (2 : ℝ) • (τ v • A ![t,w] - τ w • A ![t,v]) := by
  have h (z : X) : continuousMultilinearCurryFin1 ℝ X Y
      (A.toContinuousMultilinearMap.curryLeft t) z = A ![t,z] := by
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    change A (Fin.cons t (Fin.snoc 0 z)) = A ![t,z]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [twiceOriginalTemporalInsert, ContinuousAlternatingMap.smul_apply, wedgeWithScalar_apply, h, h]

private theorem pairEtaB2769 {X : Type*} (x : Fin 2 → X) : ![x 0,x 1] = x := by
  funext i
  fin_cases i <;> rfl

private theorem pairSwapB2769 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X [⋀^Fin 2]→L[ℝ] Y) (v w : X) : A ![w,v] = -A ![v,w] := by
  have h := A.toAlternatingMap.map_swap ![v,w] (show (0 : Fin 2) ≠ (1 : Fin 2) by decide)
  have heq : (![v,w] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![w,v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [heq, ContinuousAlternatingMap.coe_toAlternatingMap] using h

private theorem pairDiagB2769 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X [⋀^Fin 2]→L[ℝ] Y) (v : X) : A ![v,v] = 0 :=
  A.map_eq_zero_of_eq ![v,v] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)

private theorem actualTemporalRecovery_of_basis {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin 4) ℝ X) (τ : X →L[ℝ] ℝ)
    (hT : τ (b 0) = 1) (hS : ∀ i : Fin 3, τ (b i.succ) = 0)
    (W H : X [⋀^Fin 2]→L[ℝ] Y)
    (hMixed : ∀ j : Fin 3, W ![b 0,b j.succ] = (2 : ℝ) • H ![b 0,b j.succ])
    (hSpatial : ∀ i j : Fin 3, W ![b i.succ,b j.succ] = 0) :
    W = twiceOriginalTemporalInsert τ (b 0) H := by
  let Z := twiceOriginalTemporalInsert τ (b 0) H
  have hMixed' (j : Fin 3) : W ![b 0,b j.succ] = Z ![b 0,b j.succ] := by
    rw [hMixed j, show Z = twiceOriginalTemporalInsert τ (b 0) H from rfl,
      twiceOriginalTemporalInsert_apply, hT, hS, one_smul, zero_smul, sub_zero]
  have hSpatial' (i j : Fin 3) : W ![b i.succ,b j.succ] = Z ![b i.succ,b j.succ] := by
    rw [hSpatial i j, show Z = twiceOriginalTemporalInsert τ (b 0) H from rfl,
      twiceOriginalTemporalInsert_apply, hS, hS, zero_smul, zero_smul, sub_zero, smul_zero]
  have hAll (i j : Fin 4) : W ![b i,b j] = Z ![b i,b j] := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => hMixed' j) j
      rw [pairDiagB2769, pairDiagB2769]
    · refine Fin.cases ?_ (fun j => hSpatial' i j) j
      rw [pairSwapB2769 W, pairSwapB2769 Z, hMixed']
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => b)
  intro x
  change W (fun i : Fin 2 => b (x i)) = Z (fun i : Fin 2 => b (x i))
  have hh := pairEtaB2769 (fun i : Fin 2 => b (x i))
  rw [← hh]
  exact hAll (x 0) (x 1)

private theorem nativeLpReadoutLimitB2769 {M Z : Type*} [MeasurableSpace M]
    [NormedAddCommGroup Z] (μ : Measure M)
    (fn : ℕ → M → Z) (f : M → Z) (X : ℕ → Lp Z 2 μ) (x : Lp Z 2 μ)
    (hn : ∀ n, fn n =ᵐ[μ] fun q => X n q) (h : f =ᵐ[μ] fun q => x q)
    (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => eLpNorm (fun q => fn n q - f q) 2 μ) atTop (𝓝 0) := by
  have hf : MemLp f 2 μ := (Lp.memLp x).ae_eq h.symm
  have hfn (n : ℕ) : MemLp (fn n) 2 μ := (Lp.memLp (X n)).ae_eq (hn n).symm
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn hfn f hf).mp
  have heqn (n : ℕ) : (hfn n).toLp (fn n) = X n :=
    Lp.ext ((hfn n).coeFn_toLp.trans (hn n))
  have heq : hf.toLp f = x := Lp.ext (hf.coeFn_toLp.trans h)
  rw [heq,funext heqn]
  exact hX

open Function KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pair_eta alternatingPair from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private metricOrientationSign_norm projectedRead projectSlot projectSlot_norm projectSlotFun_ae
  original_weak_selfdual_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private metricOrientationSign actualTangentNorm actualTangentNormed from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
attribute [local instance] actualTangentNorm actualTangentNormed
open scoped MatrixOrder Matrix.Norms.L2Operator
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

/-- Lift and limit taken for the original graph, in its unchanged physical measure and signed frames. -/
theorem the_same_original_perturbation_lift_converges_in_its_actual_global_l2 :
    ExpectedWholeB2769.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad TForm VRead read density plus κDensity normalConvention hν hGeom hNormal hFlat hFrames Pert V a C Approx Limit

  obtain ⟨F, _κ, hFRepr, _hκRel, _hκ, _hDF, _hDP, _hDκ, _hRm, _hSep, _hCm,
      hCore, _hM, _hCorePlus, _⟩ :=
    OriginalPerturbedBodyVanishingSelfDualCurvatureOnItsActualCore.the_same_original_perturbed_weak_body_has_zero_selfdual_curvature_on_its_actual_core
      S hν hGeom hNormal hFlat hFrames Pert V a
  let Ends := nativeEndRegion G
  obtain ⟨_, R₀, timeRead, _, _, _, hOpen, hSep, hSet, hTime, _⟩ :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  have hRegion : R₀ = Ends := by
    funext e
    ext q
    exact (hSet e q).trans (mem_nativeEndRegion G e q).symm
  subst R₀
  obtain ⟨y0, hy0, hGraph⟩ := a.property
  obtain ⟨seq0, hNative0, hSeq0, _hZero0, _cyl0, _hCyl0, _hTime0, _hMap0, _hCut0,
      ac0, bc0, U0, Z0, R0, hRows0, _hEnds0⟩ :=
    OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence.the_same_original_closed_perturbed_zero_has_its_actual_core_residual_sequence.{u,0}
      S hGeom Ends timeRead hOpen hSet hTime Pert V a.val y0 hGraph hy0
  have hApprox0 : Approx y0 seq0 ac0 bc0 U0 Z0 R0 :=
    ⟨hSeq0,hNative0,fun n => ⟨(hRows0 n).1,(hRows0 n).2.1,(hRows0 n).2.2.1,
      (hRows0 n).2.2.2.1,(hRows0 n).2.2.2.2.1⟩⟩
  obtain ⟨Fref, hFref, _, _, _, _, hFref2, _⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hGeom hNormal hFlat hFrames
  obtain ⟨Fref', _, _, hRefUnique, _, _, hCartan⟩ :=
    OriginalASDFlatReferenceGivesItsActualAffineCurvature.the_original_flat_end_reference_supplies_the_same_affine_curvature_and_equation_offset
      S hν hGeom hNormal hFlat hFrames
  have hRef : Fref = Fref' := hRefUnique Fref hFref
  rw [← hRef] at hCartan
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p k
  obtain ⟨D, Alt, B, _CB, _, _, _, _, hInc, _, _, hSmooth, hWeakInc⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  let Y := X 2 (S.order-2)
  let A := X 1 (S.order-1)
  let xof (x : S.Configuration) : A := ⟨x.val, by
    change x.val ∈ (X 1 (S.order-1) : Set (ASDDomains.JetSpace μ 1 (S.order-1)))
    rw [hX]
    exact x.property⟩
  have hxof : Continuous xof := continuous_subtype_val.subtype_mk _
  let inc : A → Y := fun x => Alt (D x) + B x x
  let j0 : Fin (S.order-2+1) := 0
  let slot : ASDDomains.JetSpace μ 2 (S.order-2) →L[ℝ] Lp VRead 2 μ :=
    PiLp.proj 2 _ j0
  let sl (v : Y) : Lp VRead 2 μ := slot v.val
  have hsl : Continuous sl := slot.continuous.comp continuous_subtype_val
  let raw (x : S.Configuration) : Lp VRead 2 μ := hFref2.toLp (read Fref) + sl (inc (xof x))
  have hRaw : Continuous raw := continuous_const.add (hsl.comp (hInc.comp hxof))
  let CT := ASDAdjoint.CovariantTensor E 2
  let reader (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q ASDDomains.coefficientBasis
  let rd : CT → P → VRead := CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1)
  have hRd (T : CT) (q : P) : rd T q = reader q (T q) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis g T q
  have hRead (H : TForm) (q : P) : read H q = reader q (H q).toContinuousMultilinearMap := hRd _ q
  have hAddRead (H : TForm) (T : CT) (q : P)
      (h : (H q).toContinuousMultilinearMap = (Fref q).toContinuousMultilinearMap + T q) :
      read H q = read Fref q + rd T q := by
    rw [hRead H q, h, map_add, ← hRead Fref q, ← hRd T q]
  have hCoreRead (c : CobordismPerturbations.EquationCore S) (z : ASDDomains.JetSpace μ 2 (S.order-2))
      (hc : z = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (S.order-2) c) :
      rd c.val.val =ᵐ[μ] fun q => slot z q := by
    let w : P → VRead := CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) c.val.val 0
    have hw (q : P) : w q = rd c.val.val q := by
      rw [hRd]
      have hj : CovariantSobolev.jetAt ad g Dref.val c.val.val 0 q =
          fun v => c.val.val q v := by
        funext v
        simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self]
      have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 q (c.val.val q) hj
      change w q = (1 : ℝ) • reader q (c.val.val q) at h
      simpa only [one_smul] using h
    have hW : MemLp w 2 μ := c.val.property.2 j0
    have hslot : slot z = hW.toLp w :=
      congrArg (fun v : ASDDomains.JetSpace μ 2 (S.order-2) => v.ofLp j0) hc
    rw [hslot]
    have hw' : w =ᵐ[μ] rd c.val.val := Eventually.of_forall hw
    exact hw'.symm.trans hW.coeFn_toLp.symm
  have hSmoothRaw (xraw : S.Configuration) (ac : CobordismPerturbations.ConnectionCore S) (H : TForm)
      (hx : xraw.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (S.order-1) ac)
      (hH : ASDClosedGraph.CurvatureRepresents E (CobordismPerturbations.coreConnection S ac) H) :
      read H =ᵐ[μ] fun q => raw xraw q := by
    let x := xof xraw
    obtain ⟨c, hc, hVal⟩ := hSmooth ac x hx
    obtain ⟨Fa, _, hUnique, hFa⟩ := hCartan ac
    have hEq : H = Fa := hUnique H hH
    have hForm (q : P) :
        (H q).toContinuousMultilinearMap = (Fref q).toContinuousMultilinearMap + c.val.val q := by
      apply ContinuousMultilinearMap.ext
      intro v
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      have hLeft := hFa q (v 0) (v 1) s
      have hRight := hVal q (v 0) (v 1)
      have hEnds (z w : ASDAdjoint.Fiber E q) :
          ASDAdjoint.AdjointFiber.toEnd _ (z + w) s =
            ASDAdjoint.AdjointFiber.toEnd _ z s + ASDAdjoint.AdjointFiber.toEnd _ w s := rfl
      have hSum : ASDAdjoint.AdjointFiber.toEnd _ (H q ![v 0,v 1]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v 0,v 1] + c.val.val q ![v 0,v 1]) s := by
        rw [hEq, hLeft, hEnds, hRight, hEnds, original_adjoint_commutator_toEnd_apply]
        abel
      change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (H q v) s =
        ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (Fref q v + c.val.val q v) s
      simpa only [pair_eta] using hSum
    filter_upwards [hCoreRead c (inc x).val hc, hFref2.coeFn_toLp,
      Lp.coeFn_add (hFref2.toLp (read Fref)) (sl (inc x))] with q h1 h2 h3
    change hFref2.toLp (read Fref) q = read Fref q at h2
    rw [hAddRead _ _ q (hForm q), h1, ← h2]
    exact h3.symm

  have hWeakRaw : read F =ᵐ[μ] fun q => raw a.val q := by
    obtain ⟨α, dα, c, hα, _, hWeak, hc, hDiag, hFormula⟩ := hWeakInc (xof a.val)
    let Q : TForm := fun q => alternatingPair (c q) (hDiag q)
    let FF : TForm := fun q => Fref q + Q q
    have hId : ASDClosedGraph.WeakCurvatureIdentity E μ α dα Fref FF := by
      change ∀ᵐ q ∂μ, ∀ (v w : TangentSpace (𝓡 4) q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (FF q ![v,w]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (dα q ![v,w] - dα q ![w,v]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (α q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (α q ![w]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (α q ![w])
            (ASDAdjoint.AdjointFiber.toEnd _ (α q ![v]) s)
      filter_upwards [hFormula] with q hq
      intro v w s
      have hEndAdd (x y : ASDAdjoint.Fiber E q) :
          ASDAdjoint.AdjointFiber.toEnd _ (x + y) s =
            ASDAdjoint.AdjointFiber.toEnd _ x s + ASDAdjoint.AdjointFiber.toEnd _ y s := rfl
      change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + c q ![v,w]) s = _
      rw [hq v w, hEndAdd, hEndAdd, original_adjoint_commutator_toEnd_apply]
      abel
    have hα' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref
        1 (S.order-1) (fun _ => 1) a.val α := by simpa only using hα
    obtain ⟨β, dβ, Rβ, hβ, hB, hR, hIdF⟩ := hFRepr
    have hUniq :=
      OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
        S hGeom a.val α β dα dβ FF F Fref Rβ hα' hβ hWeak hB hFref hR hId hIdF
    have hc' : rd c =ᵐ[μ] fun q => sl (inc (xof a.val)) q := by
      change rd c =ᵐ[μ] fun q => (1 : ℝ) • sl (inc (xof a.val)) q at hc
      simpa only [one_smul] using hc
    filter_upwards [hUniq, hc', hFref2.coeFn_toLp,
      Lp.coeFn_add (hFref2.toLp (read Fref)) (sl (inc (xof a.val)))] with q hu hcq href hraw
    have hForm : (F q).toContinuousMultilinearMap =
        (Fref q).toContinuousMultilinearMap + c q := by
      rw [← hu.2.2]
      rfl
    change hFref2.toLp (read Fref) q = read Fref q at href
    rw [hAddRead _ _ q hForm, hcq, ← href]
    exact hraw.symm
  have hOrientation :=
    OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      S hFrames
  have hSign : AEMeasurable (metricOrientationSign G) μ := hOrientation.2.2.1.aemeasurable
  let Pplus : Lp VRead 2 μ →L[ℝ] Lp VRead 2 μ :=
    (projectSlot hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension).mkContinuous 1
      (fun z => by simpa only [one_mul] using
        projectSlot_norm hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension z)
  have hProjected (H : TForm) (z : Lp VRead 2 μ)
      (hz : read H =ᵐ[μ] fun q => z q) :
      read (plus H) =ᵐ[μ] fun q => Pplus z q := by
    filter_upwards [hz, projectSlotFun_ae hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension z] with q hq hP
    have h := original_weak_selfdual_readout E J g H q
    exact h.trans ((congrArg (projectedRead (metricOrientationSign G q) 0 ASDDomains.coefficientDimension) hq).trans hP.symm)

  -- Obtain the same actual continuous signed tangent frame, not an independent frame field.
  obtain ⟨cyl, _hCyl, _hCylTime, _hCylMap, _hCut, _hBands, _hTail,
      offAxis, ef, hPoint, hFrameAt, hContinuous, hGram, _hOriented⟩ :=
    OriginalASDEndProductHasItsActualContinuousSignedTangentSections.the_same_original_end_product_has_its_actual_continuous_signed_tangent_sections.{u,0}
      S hGeom Ends timeRead hOpen hSet hTime
  let Op (e : Bool) : TopologicalSpace.Opens P := ⟨Ends e,hOpen e⟩
  have hF (e : Bool) :=
    OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates.the_same_original_physical_tangent_fields_have_their_actual_measurable_metric_coordinates
      S hFrames (Op e) 4 (fun i q => ef e q i) (hContinuous e)
  choose cd hcMeas hcOff hcMetric hcSum _hcParseval hcBnd using hF
  have hcOne (e : Bool) (q : P) (i j : Fin 4) : |cd e q i j| ≤ 1 :=
    hcBnd e (fun v k => by simp [hGram e v k k]) q i j
  let c (q : P) (i : Fin 4) : ℝ := cd false q 0 i + cd true q 0 i
  have hc (i : Fin 4) : Measurable (fun q => c q i) := (hcMeas false 0 i).add (hcMeas true 0 i)
  have hOther (e : Bool) (q : P) (hq : q ∈ Ends e) : q ∉ Ends (!e) := by
    cases e with
    | false => exact fun h => Set.disjoint_left.mp hSep hq h
    | true => exact fun h => Set.disjoint_left.mp hSep h hq
  have hcSame (e : Bool) (q : P) (hq : q ∈ Ends e) (i : Fin 4) : c q i = cd e q 0 i := by
    have hh := hcOff (!e) q (hOther e q hq) 0 i
    cases e with
    | false =>
      change cd true q 0 i = 0 at hh
      change cd false q 0 i + cd true q 0 i = cd false q 0 i
      rw [hh,add_zero]
    | true =>
      change cd false q 0 i = 0 at hh
      change cd false q 0 i + cd true q 0 i = cd true q 0 i
      rw [hh,zero_add]
  have hcZero (q : P) (h0 : q ∉ Ends false) (h1 : q ∉ Ends true) (i : Fin 4) :
      c q i = 0 := by
    simp [c, hcOff false q h0, hcOff true q h1]
  have hcBound (q : P) (i : Fin 4) : |c q i| ≤ 1 := by
    by_cases h0 : q ∈ Ends false
    · rw [hcSame false q h0]; exact hcOne false q 0 i
    by_cases h1 : q ∈ Ends true
    · rw [hcSame true q h1]; exact hcOne true q 0 i
    rw [hcZero q h0 h1, abs_zero]; exact zero_le_one
  let T (q : P) : TangentSpace (𝓡 4) q := ∑ i : Fin 4, c q i • CovariantSobolev.metricFrame g q i
  have htFrame (e : Bool) (q : Ends e) : T q.val = ef e q 0 := by
    change (∑ i : Fin 4, c q.val i • _) = _
    simpa only [hcSame e q.val q.property] using (hcSum e q 0).symm
  have htZero (q : P) (h0 : q ∉ Ends false) (h1 : q ∉ Ends true) : T q = 0 := by
    simp [T, hcZero q h0 h1]
  have htCore (q : P) (hq : q ∈ C) : T q = 0 := by
    change q ∉ Ends false ∪ Ends true at hq
    exact htZero q (fun h => hq (Or.inl h)) (fun h => hq (Or.inr h))
  let tau (q : P) := g.tensor q (T q)
  have htRead (q : P) (i : Fin 4) : tau q (CovariantSobolev.metricFrame g q i) = c q i := by
    by_cases h0 : q ∈ Ends false
    · simpa only [tau, htFrame false ⟨q,h0⟩, hcSame false q h0] using (hcMetric false ⟨q,h0⟩ 0 i).symm
    by_cases h1 : q ∈ Ends true
    · simpa only [tau, htFrame true ⟨q,h1⟩, hcSame true q h1] using (hcMetric true ⟨q,h1⟩ 0 i).symm
    simp [tau, htZero q h0 h1, hcZero q h0 h1]
  have hEndTime (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)) :
      T (ASDGeometry.endPoint G side p hp) = ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side) := by
    let q : Ends side := ⟨ASDGeometry.endPoint G side p hp, (hSet side _).mpr ⟨p,hp,ht,rfl⟩⟩
    obtain ⟨z,hz⟩ := (cyl side).surjective q
    let par : UnitS3 × Completion.PositiveTime :=
      (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
    have hEmb : Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
      cases side
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    have hEqPar : par = p := hEmb.injective
      (congrArg Subtype.val ((hPoint side z).trans (congrArg Subtype.val hz)))
    have hFrame := hFrameAt side z 0
    rw [hz] at hFrame
    have hh : HEq (ef side q 0)
        (ASDGeometry.endVector G side par (offAxis side z) (0, ASDGeometry.endTimeSign side)) := hFrame
    have heq : HEq (ASDGeometry.endVector G side par (offAxis side z) (0, ASDGeometry.endTimeSign side))
        (ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)) := by
      have hVec {x y : UnitS3 × Completion.PositiveTime}
          (hx : ASDGeometry.openEndMap (d := disk) side x ∉ Set.range (Completion.surfaceMap disk))
          (hy : ASDGeometry.openEndMap (d := disk) side y ∉ Set.range (Completion.surfaceMap disk))
          (hxy : x = y) :
          HEq (ASDGeometry.endVector G side x hx (0, ASDGeometry.endTimeSign side))
            (ASDGeometry.endVector G side y hy (0, ASDGeometry.endTimeSign side)) := by
        subst y
        rfl
      exact hVec (offAxis side z) hp hEqPar
    exact (htFrame side q).trans (eq_of_heq (hh.trans heq))
  obtain ⟨recover,hRecover⟩ := measuredTemporalRecovery μ ASDDomains.coefficientDimension c hc hcBound
  let Rec (H : TForm) : TForm := fun q => twiceOriginalTemporalInsert (tau q) (T q) (H q)
  let W : TForm := Rec (-plus F)
  have hRecCore (H : TForm) (q : P) (hq : q ∈ C) : Rec H q = 0 := by
    apply ContinuousAlternatingMap.ext
    intro x
    have hτ : tau q = 0 := by simp [tau, htCore q hq]
    change twiceOriginalTemporalInsert (tau q) (T q) (H q) x = _
    rw [hτ]
    have hh := twiceOriginalTemporalInsert_apply (0 : TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (T q) (H q) (x 0) (x 1)
    rw [pairEtaB2769] at hh
    simpa using hh
  have hWCore : ∀ q ∈ C, W q = 0 := hRecCore _
  have hWEnd (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)) :
      let q := ASDGeometry.endPoint G side p hp
      let t := ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)
      ∀ v w : TangentSpace (𝓡 4) q, W q ![v,w] = (-(2 : ℝ)) •
        (g.tensor q t v • plus F q ![t,w] - g.tensor q t w • plus F q ![t,v]) := by
    intro q t v w
    have htEq : T q = t := hEndTime side p ht hp
    change twiceOriginalTemporalInsert (g.tensor q (T q)) (T q) (-(plus F q)) ![v,w] = _
    rw [twiceOriginalTemporalInsert_apply, htEq]
    simp only [ContinuousAlternatingMap.neg_apply, smul_neg, neg_sub_neg, neg_smul]
    rw [← neg_sub]
    exact smul_neg _ _

  have hOriginalLiftRecovered (A : E.NativeConnection)
      (R : CobordismPerturbations.EndRestrictionOutput S A) (Z : TForm)
      (hZ : CobordismPerturbations.LiftRepresents S Pert V A R Z) : Z = Rec (plus Z) := by
    funext q
    by_cases hq : q ∈ C
    · rw [hZ.1 q ((hCore q).mp hq), hRecCore _ q hq]
    have hActive : CobordismPerturbations.ActiveEnd S q :=
      not_not.mp (fun h => hq ((hCore q).mpr h))
    obtain ⟨side,p,ht,hp,hq⟩ := hActive
    subst q
    let q := ASDGeometry.endPoint G side p hp
    let Kb := ASDGeometry.endKnot (K := K) side
    let base := ASDGeometry.endBoundaryPoint G side p hp
    let vTime : TangentSpace Completion.ambientEndModel p := (0, ASDGeometry.endTimeSign side)
    let t := ASDGeometry.endVector G side p hp vTime
    let space (j : Fin 3) :=
      ASDGeometry.endVector G side p hp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val :
          KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) base
            (patchedConeFrame Kb (ν : ℝ) 1 base j), 0)
    have hT : T q = t := hEndTime side p ht hp
    obtain ⟨Fchart, _Jchart, hFchart, _, _, _, _, _, hgerm⟩ :=
      OriginalASDOpenEndMetricHasItsActualProductGerm.the_original_asd_open_end_metric_has_its_actual_product_germ
        S hGeom side p ht hp
    obtain ⟨hp', _, _, hDer, hMetric⟩ := hgerm.self_of_nhds
    have htUnit : g.tensor q t t = 1 := by
      have hs := hMetric vTime vTime
      rw [hDer vTime, hFchart] at hs
      have hCone : patchedConeInner Kb (ν : ℝ) base 0 0 = 0 := by
        simpa only [zero_smul, zero_mul] using
          patchedConeInner_smul_left Kb (ν : ℝ) 0 base 0 0
      change g.tensor q t t = _
      change g.tensor q t t = ASDGeometry.endTimeSign side * ASDGeometry.endTimeSign side +
        patchedConeInner Kb (ν : ℝ) base 0 0 at hs
      rw [hs, hCone, add_zero]
      cases side <;> norm_num [ASDGeometry.endTimeSign]
    obtain ⟨ε,hFrame,hGram',_⟩ :=
      OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
        S hGeom side p ht hp
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map ε.toLinearEquiv
    have hBε (i : Fin 4) : B i = ε (EuclideanSpace.single i (1 : ℝ)) := by
      simp [B, EuclideanSpace.basisFun_apply]
    have hb0 : B 0 = t := by
      rw [hBε]
      simpa [t,vTime] using hFrame 0
    have hbS (j : Fin 3) : B j.succ = space j := by
      rw [hBε]
      simpa [space,Kb,base] using hFrame j.succ
    have hTau0 : tau q (B 0) = 1 := by
      change g.tensor q (T q) (B 0) = 1
      rw [hT,hb0,htUnit]
    have hTauS (j : Fin 3) : tau q (B j.succ) = 0 := by
      have hh := hGram' 0 j.succ
      have hne : (0 : Fin 4) ≠ j.succ := by exact Ne.symm (Fin.succ_ne_zero j)
      change g.tensor q (T q) (B j.succ) = 0
      rw [hT, ← hb0]
      simpa [hBε,hne] using hh
    have hRows :=
      OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows.the_original_perturbed_end_self_dual_residual_reads_its_actual_signed_rows
        S Pert V hGeom A R 0 Z hZ side p ht hp
    let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    let frame := if side then E.outer else E.inner
    letI : frame.IsLinear ℂ := by cases side <;> dsimp [frame] <;> infer_instance
    letI : MemTrivializationAtlas frame := by cases side <;> dsimp [frame] <;> infer_instance
    have hBase : q.val ∈ frame.baseSet := by
      cases side
      · exact E.inner_end ⟨pe, rfl⟩
      · exact E.outer_end ⟨pe, rfl⟩
    let cf := frame.continuousLinearEquivAt ℂ q.val hBase
    let readC (z : E.Fiber q) :=
      (cf.toContinuousLinearMap.restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply ℝ (E.Fiber q) z).comp
          (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)))
    have hReadC (z : E.Fiber q) (v : ASDAdjoint.Fiber E q) :
        ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ v z) = readC z v := by
      change _ = cf (ASDAdjoint.AdjointFiber.toEnd _ v z)
      rw [Trivialization.continuousLinearEquivAt_apply]
      cases side <;> rfl
    let endRead (Q : TForm) (v w : TangentSpace (𝓡 4) q) (z : E.Fiber q) :=
      ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (Q q ![v,w]) z)
    have endRead_eq (Q : TForm) (v w : TangentSpace (𝓡 4) q) (z : E.Fiber q) :
        endRead Q v w z = readC z (Q q ![v,w]) := hReadC z _
    have endRead_zero (v w : TangentSpace (𝓡 4) q) (z : E.Fiber q) :
        endRead 0 v w z = 0 := by
      rw [endRead_eq]
      exact map_zero _
    have hMixed (j : Fin 3) : Z q ![B 0,B j.succ] = (2 : ℝ) • plus Z q ![B 0,B j.succ] := by
      rw [hb0,hbS]
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro z
      apply endCoefficient_injective E side p hp
      change ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (Z q ![t,space j]) z) =
        ASDReference.endCoefficient E side q
          (ASDAdjoint.AdjointFiber.toEnd _ ((2 : ℝ) • plus Z q ![t,space j]) z)
      rw [hReadC,hReadC,map_smul]
      have hMix := hRows.1 j z
      have hRes := hRows.2.2.1 j z
      change endRead Z t (space j) z = _ at hMix
      change endRead 0 t (space j) z +
        (endRead 0 (space (coneHodgeFirst j)) (space (coneHodgeSecond j)) z + _) =
        (2 : ℝ) • endRead (plus ((0 : TForm) + Z)) t (space j) z at hRes
      simp only [endRead_zero, zero_add] at hRes
      have hs := hMix.trans hRes
      rwa [endRead_eq,endRead_eq] at hs
    have hSpatial (i j : Fin 3) : Z q ![B i.succ,B j.succ] = 0 := by
      rw [hbS,hbS]
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro z
      apply endCoefficient_injective E side p hp
      change ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (Z q ![space i,space j]) z) =
        ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (0 : ASDAdjoint.Fiber E q) z)
      rw [hReadC,hReadC,map_zero]
      have hs := hRows.2.1 i j z
      change endRead Z (space i) (space j) z = 0 at hs
      rwa [endRead_eq] at hs
    change Z q = twiceOriginalTemporalInsert (tau q) (T q) (plus Z q)
    rw [hT, ← hb0]
    exact actualTemporalRecovery_of_basis B (tau q) hTau0 hTauS (Z q) (plus Z q) hMixed hSpatial

  have hLiftRead (H : TForm) (inputClass : Lp VRead 2 μ)
      (hh : read H =ᵐ[μ] fun q => inputClass q) :
      read (Rec H) =ᵐ[μ] fun q => recover inputClass q := by
    filter_upwards [hRecover inputClass,hh] with q hRec hH
    apply PiLp.ext
    intro idxRaw
    let idx : LiftIndex ASDDomains.coefficientDimension := idxRaw
    let α := idx.2
    let dim := ASDDomains.coefficientDimension
    let basis := ASDDomains.coefficientBasis
    let coeffLin : ASDAdjoint.Fiber E q →ₗ[ℝ] ℝ :=
      ∑ l : Fin dim,
        CFC.sqrt (CovariantSobolev.fiberGram ad (V := ASDAdjoint.Fiber E) basis q) α l •
        (basis.coord l).comp (CovariantSobolev.fiberCoordinates ad (V := ASDAdjoint.Fiber E) q).toLinearMap
    have hLin (v : ASDAdjoint.Fiber E q) :
        coeffLin v = CovariantSobolev.metricFiberCoefficient ad basis q v α := by
      unfold coeffLin CovariantSobolev.metricFiberCoefficient
      rw [LinearMap.sum_apply]
      rfl
    let f := CovariantSobolev.metricFrame g q
    have hRow (A : TForm) (w : Fin 2 → Fin 4) :
        (read A q) (w, α) = coeffLin (A q (fun i => f (w i))) := by
      change 1 * CovariantSobolev.metricFiberCoefficient ad basis q (A q (fun i => f (w i))) α = _
      rw [one_mul,hLin]
    have hPairRow (i j : Fin 4) :
        (read H q) (![i,j],α) = coeffLin (H q ![f i,f j]) := by
      rw [hRow]
      congr 2
      funext k
      fin_cases k <;> rfl
    have hContract (j : Fin 4) : coeffLin (H q ![T q,f j]) =
        ∑ k : Fin 4, c q k * (read H q) (![k,j],α) := by
      let δ (k : Fin 4) : ℝ := if k = j then 1 else 0
      have hδ : (∑ k : Fin 4, δ k • f k) = f j := by simp [δ]
      have hc2 := contraction_two_slots (H q).toContinuousMultilinearMap.toMultilinearMap
        coeffLin f (c q) δ
      change coeffLin (H q ![T q, ∑ k : Fin 4, δ k • f k]) = _ at hc2
      rw [hδ] at hc2
      rw [hc2]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single j]
      · rw [hPairRow]
        simp [δ]
      · intro l _ hl
        simp [δ, hl]
      · simp
    have hR (i j : Fin 4) :
        (read (Rec H) q) (![i,j],α) = (2 : ℝ) *
          (∑ k : Fin 4, (
            c q i * c q k * (read H q) (![k,j],α) -
            c q j * c q k * (read H q) (![k,i],α))) := by
      rw [hRow]
      have he : (fun k : Fin 2 => f ((![i,j] : Fin 2 → Fin 4) k)) = ![f i,f j] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      change coeffLin (twiceOriginalTemporalInsert (tau q) (T q) (H q) ![f i,f j]) = _
      rw [twiceOriginalTemporalInsert_apply,map_smul,map_sub,map_smul,map_smul]
      change (2 : ℝ) * (tau q (f i) * coeffLin (H q ![T q,f j]) -
        tau q (f j) * coeffLin (H q ![T q,f i])) = _
      rw [htRead,htRead,hContract,hContract]
      congr 1
      simp only [Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
    have hi := hR (idx.1 (0 : Fin 2)) (idx.1 (1 : Fin 2))
    rw [pairEtaB2769] at hi
    change read (Rec H) q ((idx.1,α) : LiftIndex dim) = _
    rw [hi, hH]
    exact (hRec (idx.1,α)).symm
  have hReadAddTotal (H I : TForm) (q : P) :
      read (H + I) q = read H q + read I q := by
    rw [hRead,hRead,hRead]
    exact map_add (reader q) _ _
  have hReadNeg (H : TForm) (q : P) : read (-H) q = -read H q := by
    rw [hRead,hRead]
    exact map_neg (reader q) _
  have hReadPlusRaw (H : TForm) (q : P) :
      read (plus H) q =
        projectedRead (metricOrientationSign G q) 0 ASDDomains.coefficientDimension (read H q) :=
    original_weak_selfdual_readout E J g H q
  have hReadPlusAdd (H I : TForm) (q : P) :
      read (plus (H + I)) q = read (plus H) q + read (plus I) q := by
    simp only [hReadPlusRaw,hReadAddTotal,map_add]
  have hFClass : read (plus F) =ᵐ[μ] fun q => Pplus (raw a.val) q := hProjected _ _ hWeakRaw
  let Vlim := -(Pplus (raw a.val))
  have hVlim : read (-plus F) =ᵐ[μ] fun q => Vlim q := by
    filter_upwards [hFClass,Lp.coeFn_neg (Pplus (raw a.val))] with q hf hn
    rw [hReadNeg, hf]
    exact hn.symm
  have hWClass : read W =ᵐ[μ] fun q => recover Vlim q := hLiftRead _ _ hVlim

  have hApproach :
      ∀ (y : CobordismPerturbations.EquationSpace S), y.val = 0 →
      ∀ (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
        (ac : ℕ → CobordismPerturbations.ConnectionCore S)
        (bc : ℕ → CobordismPerturbations.EquationCore S)
        (U Z : ℕ → TForm)
        (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S (ac n))),
        Approx y pseq ac bc U Z R →
        ∃ fseq vseq : ℕ → Lp VRead 2 μ,
          Tendsto fseq atTop (𝓝 (raw a.val)) ∧ Tendsto vseq atTop (𝓝 Vlim) ∧
          ∀ n, (read (U n) =ᵐ[μ] fun q => fseq n q) ∧
            (read (plus (Z n)) =ᵐ[μ] fun q => vseq n q) ∧
            (read (Z n) =ᵐ[μ] fun q => recover (vseq n) q) := by
    intro y hy pseq ac bc U Z R hApp
    obtain ⟨hSeq,_hGraphSeq,hRows⟩ := hApp
    let fseq (n : ℕ) := raw (pseq n).1
    let obsClass (n : ℕ) := slot (pseq n).2.val
    let vseq (n : ℕ) := obsClass n - Pplus (fseq n)
    have hCfg : Tendsto fseq atTop (𝓝 (raw a.val)) := by
      exact ((hRaw.comp continuous_fst).tendsto (a.val,y)).comp hSeq
    have hObsLim : Tendsto obsClass atTop (𝓝 0) := by
      have ha : Continuous (fun z : S.Configuration × CobordismPerturbations.EquationSpace S =>
          slot z.2.val) := slot.continuous.comp (continuous_subtype_val.comp continuous_snd)
      have h := (ha.tendsto (a.val,y)).comp hSeq
      change Tendsto obsClass atTop (𝓝 (slot y.val)) at h
      rwa [hy,map_zero] at h
    have hPlusLim : Tendsto (fun n => Pplus (fseq n)) atTop (𝓝 (Pplus (raw a.val))) :=
      (Pplus.continuous.tendsto _).comp hCfg
    have hv : Tendsto vseq atTop (𝓝 Vlim) := by
      simpa only [vseq,Vlim,zero_sub] using hObsLim.sub hPlusLim
    refine ⟨fseq,vseq,hCfg,hv,?_⟩
    intro n
    obtain ⟨hA,hB,hU,hZ,hEquation⟩ := hRows n
    have hUr : read (U n) =ᵐ[μ] fun q => fseq n q :=
      hSmoothRaw (pseq n).1 (ac n) (U n) hA hU
    have hP : read (plus (U n)) =ᵐ[μ] fun q => Pplus (fseq n) q := hProjected _ _ hUr
    have hO : read (plus (U n + Z n)) =ᵐ[μ] fun q => obsClass n q := by
      filter_upwards [hCoreRead (bc n) (pseq n).2.val hB] with q hq
      change read (plus (U n + Z n)) q = slot (pseq n).2.val q
      rw [← hq, hRd, hRead, hEquation]
    have hV : read (plus (Z n)) =ᵐ[μ] fun q => vseq n q := by
      filter_upwards [hO,hP,Lp.coeFn_sub (obsClass n) (Pplus (fseq n))] with q ho hu hvq
      rw [hReadPlusAdd] at ho
      change vseq n q = obsClass n q - Pplus (fseq n) q at hvq
      rw [hvq, ← ho, ← hu]
      abel
    have hR : read (Z n) =ᵐ[μ] fun q => recover (vseq n) q := by
      rw [hOriginalLiftRecovered _ _ _ hZ]
      exact hLiftRead _ _ hV
    exact ⟨hUr,hV,hR⟩
  obtain ⟨_, v0, _, hV0, hClass0⟩ := hApproach y0 hy0 seq0 ac0 bc0 U0 Z0 R0 hApprox0
  have hProj0 (n : ℕ) : Pplus (recover (v0 n)) = v0 n := by
    apply Lp.ext
    exact (hProjected _ _ (hClass0 n).2.2).symm.trans (hClass0 n).2.1
  have hProjRecovery : Pplus (recover Vlim) = Vlim := by
    have hh := ((Pplus.continuous.comp recover.continuous).tendsto Vlim).comp hV0
    have he : (fun n => Pplus (recover (v0 n))) = v0 := funext hProj0
    change Tendsto (fun n => Pplus (recover (v0 n))) atTop (𝓝 (Pplus (recover Vlim))) at hh
    rw [he] at hh
    exact tendsto_nhds_unique hh hV0
  have hWPClass : read (plus W) =ᵐ[μ] fun q => Vlim q := by
    have h := hProjected _ _ hWClass
    rwa [hProjRecovery] at h
  have hActualCancel : ∀ᵐ q ∂μ, plus W q = -(plus F q) := by
    filter_upwards [hWPClass.trans hVlim.symm] with q h
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    apply measured_tensor_readout_injective ad g ASDDomains.coefficientBasis q
    change reader q (plus W q).toContinuousMultilinearMap =
      reader q ((-plus F) q).toContinuousMultilinearMap
    rw [← hRead,← hRead,h]
  have hUniversal :
      ∀ (y : CobordismPerturbations.EquationSpace S), y.val = 0 →
      ∀ (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
        (ac : ℕ → CobordismPerturbations.ConnectionCore S)
        (bc : ℕ → CobordismPerturbations.EquationCore S)
        (U Z : ℕ → TForm)
        (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S (ac n))),
        Approx y pseq ac bc U Z R → Limit F W U Z := by
    intro y hy pseq ac bc U Z R hApp
    obtain ⟨X,Y,hX,hY,hReadn⟩ := hApproach y hy pseq ac bc U Z R hApp
    refine ⟨(fun n => ⟨(Lp.memLp (X n)).ae_eq (hReadn n).1.symm,
      (Lp.memLp (recover (Y n))).ae_eq (hReadn n).2.2.symm,
      (Lp.memLp (Y n)).ae_eq (hReadn n).2.1.symm⟩), ?_, ?_, ?_⟩
    · exact nativeLpReadoutLimitB2769 μ _ _ X _ (fun n => (hReadn n).1) hWeakRaw hX
    · exact nativeLpReadoutLimitB2769 μ _ _ Y _ (fun n => (hReadn n).2.1) hWPClass hY
    · exact nativeLpReadoutLimitB2769 μ _ _ (fun n => recover (Y n)) _
        (fun n => (hReadn n).2.2) hWClass ((recover.continuous.tendsto _).comp hY)
  exact ⟨F,W,hFRepr,(Lp.memLp _).ae_eq hWeakRaw.symm,(Lp.memLp _).ae_eq hFClass.symm,
    (Lp.memLp _).ae_eq hWClass.symm,(Lp.memLp _).ae_eq hWPClass.symm,hWCore,hWEnd,hActualCancel,
    hUniversal,y0,seq0,ac0,bc0,U0,Z0,R0,hy0,hGraph,hApprox0,
    hUniversal y0 hy0 seq0 ac0 bc0 U0 Z0 R0 hApprox0⟩

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationLiftConvergesInItsActualGlobalL2
