import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

-- Same exact B1055 coordinate identity.
elab "cartanZero1055" : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "actual_scalar_zero_coordinates")

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCartanCorrectedScalarHasLocalL2OnItsActualFiniteEndBands

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct

private def recordBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"B1065:{stage}:NOT_PASS"
  stderr.flush

run_cmd recordBoundary "ACTUAL_FROZEN_PARENTS"

private theorem restricted_memLp_of_finite_band
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] {μ : Measure P}
    (f g : P → F) (c : ℝ) (band K₀ : Set P)
    (hBand : MeasurableSet band) (hMass : μ band < ⊤) (hK₀ : MeasurableSet K₀)
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hPoint : ∀ p ∈ K₀, ‖f p‖ ≤ ‖g p‖ + band.indicator (fun _ => |c|) p) :
    MemLp f 2 (μ.restrict K₀) := by
  have hInd : MemLp (band.indicator (fun _ => |c|)) 2 μ :=
    memLp_indicator_const 2 hBand |c| (Or.inr hMass.ne)
  have hUpper : MemLp (fun p => ‖g p‖ + band.indicator (fun _ => |c|) p) 2 μ :=
    hg.norm.add hInd
  apply (hUpper.mono_measure Measure.restrict_le_self).mono'
    (hf.mono_measure Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hK₀] with p hp
  exact hPoint p hp

run_cmd recordBoundary "TRUE_FINITE_BAND_MAJORANT_RESTRICTS_IN_L2"

set_option linter.style.haveILetI false in
theorem the_same_cartan_corrected_zero_jet_is_l2_on_the_original_restricted_finite_time_band :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Vadj := ASDAdjoint.Fiber E;
  let Fadj := ASDAdjoint.AdjointModel;
  (∀ a : P,
    @Measurable P (Fadj →L[ℝ] Fadj) (borel P) (borel (Fadj →L[ℝ] Fadj))
      (fun q : P => ((trivializationAt Fadj Vadj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Fadj Vadj a).symmL ℝ q))) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let ad := ASDAdjoint.AdjointModel;
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val ASDDomains.coefficientBasis (fun _ => 1) T (0 : ℕ);
    let cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e (z : cyl) =>
      ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
    ∀ (region : Bool → Set P) (time : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
        time e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (time e)) →
      let step : Bool → ℝ → P → ℝ := by
        classical
        exact fun e a q =>
          if q ∈ region e then Real.smoothTransition (time e q - a) else 0;
      ∀ (T V ζ : ASDAdjoint.CovariantTensor E 0) (c : ℝ),
        T = (fun q => V q + c • (step false 2 q • ζ q)) →
        (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) →
        CovariantSobolev.SmoothTensor ad T → MemLp (zero V) 2 μ →
        ∀ (M : ℝ), 2 ≤ M → ∀ K₀ : Set P, MeasurableSet K₀ →
          (∀ q ∈ K₀, q ∈ region false → time false q ≤ M) →
          MemLp (zero T) 2 (μ.restrict K₀) := by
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
  intro E J g μ Vadj Fadj hAdj hGeom A DA ad zero cyl off region time hOpen _hDisjoint
    hRegion hTime hTimeMeas step T V ζ c hTValue hζ hTS hV M hM K₀ hK₀ hKTime
  let J₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  letI : MeasurableSpace J₀ := borel J₀
  letI : BorelSpace J₀ := ⟨rfl⟩
  have hZeroEq : zero T = CovariantWeakSobolev.weightedTensor ad g
      ASDDomains.coefficientBasis (fun _ => 1) T :=
    original_zero_weighted_jet_eq_weighted_tensor E J g A.val.val DA T
  have hZeroMeas : Measurable (zero T) := by
    rw [hZeroEq]
    exact original_scalar_metric_readout_measurable E J hAdj g T hTS
  obtain ⟨_,_,_,_,hProduct,B,hB,hUnitBound⟩ :=
    same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region time hOpen hRegion hTime
  let band (a b : ℝ) : Set P := {q | q ∈ region false ∧ time false q ∈ Set.Icc a b}
  let base := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
    (ASDGeometry.endKnot (K := K) false) (ν : ℝ)
  have hUnit : (volume : Measure ℝ) (Set.Icc 3 4) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hUnitMass : μ (band 3 4) = base Set.univ :=
    (hProduct false 3 4 (by norm_num) (by norm_num)).trans (by rw [hUnit,mul_one])
  have hBase : base Set.univ < ⊤ := by
    have hLe : μ (band 3 4) ≤ B := by
      simpa only [band,Nat.cast_zero,add_zero] using hUnitBound false 0
    rw [← hUnitMass]
    exact hLe.trans_lt hB
  have hSlabMass : μ (band 2 M) < ⊤ := by
    have hExact : μ (band 2 M) = base Set.univ * (volume : Measure ℝ) (Set.Icc 2 M) :=
      hProduct false 2 M (by norm_num) hM
    rw [hExact, Real.volume_Icc]
    exact ENNReal.mul_lt_top hBase ENNReal.ofReal_lt_top
  have hSlab : MeasurableSet (band 2 M) :=
    (hOpen false).measurableSet.inter ((hTimeMeas false) measurableSet_Icc)
  have hZeroLin (p : P) :
      zero T p = zero V p + (c * step false 2 p) • zero ζ p := by
    have ht := congrArg (fun Z : ASDAdjoint.CovariantTensor E 0 => Z p 0) hTValue
    change T p 0 = V p 0 + c • (step false 2 p • ζ p 0) at ht
    change CovariantSobolev.weightedJet ad g DA.val ASDDomains.coefficientBasis (fun _ => 1) T 0 p =
      CovariantSobolev.weightedJet ad g DA.val ASDDomains.coefficientBasis (fun _ => 1) V 0 p +
        (c * step false 2 p) •
          CovariantSobolev.weightedJet ad g DA.val ASDDomains.coefficientBasis (fun _ => 1) ζ 0 p
    rw [cartanZero1055 E J g DA.val T p, cartanZero1055 E J g DA.val V p,
      cartanZero1055 E J g DA.val ζ p, ht, smul_smul, map_add, map_smul]
    rfl
  apply restricted_memLp_of_finite_band (zero T) (zero V) c (band 2 M) K₀
    hSlab hSlabMass hK₀ hZeroMeas.aestronglyMeasurable hV
  intro p hp
  by_cases hInside : p ∈ band 2 M
  · have hr : p ∈ region false := hInside.1
    have hStep : 0 ≤ step false 2 p ∧ step false 2 p ≤ 1 := by
      have hs : step false 2 p = Real.smoothTransition (time false p - 2) := by
        simp only [step, ite_eq_left hr]
      rw [hs]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [hZeroLin p, Set.indicator_of_mem hInside]
    calc
      _ ≤ ‖zero V p‖ + ‖(c * step false 2 p) • zero ζ p‖ := norm_add_le _ _
      _ = ‖zero V p‖ + |c| * (step false 2 p * ‖zero ζ p‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hStep.1, mul_assoc]
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (abs_nonneg c) <|
        (mul_le_of_le_one_left (norm_nonneg _) hStep.2).trans (hζ p hr)) _
  · have hStep : step false 2 p = 0 := by
      by_cases hr : p ∈ region false
      · have hLow : time false p ≤ 2 := by
          apply le_of_not_ge
          intro hb
          exact hInside ⟨hr,hb,hKTime p hp hr⟩
        simp only [step, ite_eq_left hr]
        exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hLow)
      · simp only [step, ite_eq_right hr]
    simp only [hZeroLin p, hStep, mul_zero, zero_smul, Set.indicator_of_notMem hInside,
      add_zero, le_refl]

run_cmd recordBoundary "SAME_CARTAN_ZERO_JET_ON_ITS_ORIGINAL_FINITE_TIME_BAND"

end KnotHolonomy.ProofExecution20261113.OriginalASDCartanCorrectedScalarHasLocalL2OnItsActualFiniteEndBands
