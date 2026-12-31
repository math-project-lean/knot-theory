import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open private pointwise_original_signed_split from
  KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
open private original_weak_selfdual_readout projectSlot projectSlotFun projectSlotFun_ae
  projectSlot_norm metricOrientationSign_norm metricOrientationSign_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private norm_sq_integrable norm_sq_l1_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private original_pointwise_zero_tensor_has_zero_old_read from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open private uncut_signed_curvature_transport original_b2238_regions_supply_their_actual_uncut_b2481_reads
  split_actual_body_and_end_measures mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

abbrev Triples := EuclideanSpace ℂ (Fin 3 × Fin 2 × Fin 2)

def traceRows (v : Fin 3 → Matrix2) : Triples :=
  WithLp.toLp 2 (fun a => (Real.sqrt 2)⁻¹ • v a.1 a.2.1 a.2.2)

def formRows (ν : ℕ) (A : SmoothConnection K)
    (y : KnotHolonomy.Family.KnotComplement.Complement K) : Triples :=
  traceRows fun i => A.val y (patchedConeFrame K (ν : ℝ) 1 y i)

def spatialRows (ν : ℕ) (A : SmoothConnection K)
    (y : KnotHolonomy.Family.KnotComplement.Complement K) : Triples :=
  let e := patchedConeFrame K (ν : ℝ) 1 y
  traceRows fun i => complementCurvature K A.val y (e (coneHodgeFirst i)) (e (coneHodgeSecond i))

def quadraticRows (ν : ℕ) (A B : SmoothConnection K)
    (y : KnotHolonomy.Family.KnotComplement.Complement K) : Triples :=
  let e := patchedConeFrame K (ν : ℝ) 1 y
  let a := fun i => A.val y (e i) - B.val y (e i)
  traceRows fun i =>
    a (coneHodgeFirst i) * a (coneHodgeSecond i) -
      a (coneHodgeSecond i) * a (coneHodgeFirst i)

abbrev FamilyAt (K : Representative) :=
  ∀ e : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) e)

def actualTimedLift (S : ASDSetup.Raw.{u} disk ν omega) («Π₀» : FamilyAt K)
    (V : ∀ e, SmoothGradientOutput ν («Π₀» e)) (path : Bool → ℝ → Perturbation)
    (A : S.bundle.NativeConnection) (R : EndRestrictionOutput S A)
    (W : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  (∀ q, ¬ ActiveEnd S q → W q = 0) ∧
  ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val),
    ∀ (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
      (v w : TangentSpace Completion.ambientEndModel p)
      (z : S.bundle.Fiber (ASDGeometry.endPoint S.completion side p hp)),
      ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp)
        (ASDAdjoint.AdjointFiber.toEnd _
          (W (ASDGeometry.endPoint S.completion side p hp)
            ![ASDGeometry.endVector S.completion side p hp v,
              ASDGeometry.endVector S.completion side p hp w]) z) =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        (ASDGeometry.signedEndVelocity side v •
          ((2 * Real.pi^2) • (((V side).gradient (path side p.2.val) (R.connection side p.2 ht)).val
            (ASDGeometry.endBoundaryPoint S.completion side p hp)
            (ASDGeometry.endSpatialVector S.completion side p hp w))) -
         ASDGeometry.signedEndVelocity side w •
          ((2 * Real.pi^2) • (((V side).gradient (path side p.2.val) (R.connection side p.2 ht)).val
            (ASDGeometry.endBoundaryPoint S.completion side p hp)
            (ASDGeometry.endSpatialVector S.completion side p hp v)))) i j *
          ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp) z j)

def sliceAnalyticInputs {P₀ : WeightedFamily K}
    (V : SmoothGradientOutput ν P₀) (π₀ : Perturbation) (A : SmoothConnection K)
    (ε C M L B : ℝ)
    (F G : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))) : Prop :=
  let μ := patchedConeMeasure K (ν : ℝ)
  (∀ᵐ y ∂μ, F y = spatialRows ν A y) ∧
  (∀ᵐ y ∂μ, G y = formRows ν (V.gradient π₀ A) y) ∧
  ‖G‖ ≤ B * ‖π₀‖ ∧
  (‖F‖ < ε →
    ∃ (A₀ : SmoothConnection K) (H : ℝ) (a q : Lp Triples 2 μ),
      (∀ y, spatialRows ν A₀ y = 0) ∧
      (∀ y, formRows ν (V.gradient π₀ A₀) y = 0) ∧
      (∀ᵐ y ∂μ, a y = formRows ν A y - formRows ν A₀ y) ∧
      (∀ᵐ y ∂μ, q y = quadraticRows ν A A₀ y) ∧
      ‖a‖ ≤ H ∧ H ≤ C * ‖F - q‖ ∧ ‖q‖ ≤ M * H^2 ∧ C * M * H ≤ 1/2 ∧
      ‖G‖ ≤ L * ‖π₀‖ * ‖a‖)

def sameUncutPhysicalSlices (S : ASDSetup.Raw.{u} disk ν omega)
    («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
    (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
    (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
    (F W : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
      let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
      let μ := endBaseVolume K ν e
      ∃ (U G : Lp Triples 2 μ),
        sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B e) U G ∧
        ∀ᵐ y ∂μ,
          let q := (c (endTimeCylinder K e (t,y))).val
          ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W) q‖^2 =
              (2 * Real.pi^2)^2 * ‖G y‖^2 ∧
          ∃ T : Triples, ‖readOriginalFullCurvature S F q‖^2 / 2 =
            ‖U y‖^2 + ‖T‖^2

def smallSelection (γ : ℝ) (path : Bool → ℝ → Perturbation)
    (ε C M L B : Bool → ℝ) : Prop :=
  ∀ e, 0 < ε e ∧ 0 ≤ C e ∧ 0 ≤ M e ∧ 0 ≤ L e ∧ 0 ≤ B e ∧
    ∀ t : ℝ, 1 < t →
      2 * Real.pi^2 * max (2 * C e * L e) (B e / ε e) * ‖path e t‖ ≤ γ

def sharpBodyTable (S : ASDSetup.Raw.{u} disk ν omega)
    (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
    (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  let c := fixedDivisor value (withActualGeometricValue B further)
  (∀ i, ComputesSameOriginalValueEnvelope S (X i) (B i)) ∧
  (∀ i, 0 < c i ∧ (B i : ℝ) / c i ≤ 1/2) ∧
  ∀ a, ∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (T : ℕ → ASDClosedGraph.TwoForm S.bundle) (H : ℕ → PhysicalBodyRead S),
    A.val.val = coreConnection S a ∧
    (∀ i, fixedPhysicalAtomRead S (X i) A (T i)) ∧
    (∀ i, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (T i) = T i) ∧
    (∀ i q, q ∉ tsupport (X i).ζ → T i q = 0) ∧
    (∀ i, (fun q => H i q) =ᵐ[S.measure] readOriginalFullCurvature S (T i)) ∧
    (∀ b, HasSum (fun i => (b i / c i) • H i) (Ω a b)) ∧
    (∀ b, ‖Ω a b‖^2 / (2 : ℝ) ≤ (1/2 : ℝ)^2 * ‖b‖^2) ∧
    (∀ b, ∀ᵐ q ∂S.measure, ActiveEnd S q → Ω a b q = 0)

def fullCoreRows (S : ASDSetup.Raw.{u} disk ν omega)
    («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
    (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
    (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
    (a : ActualCore S) (y : EquationSpace S) (F W : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  ∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (R : EndRestrictionOutput S (coreConnection S a))
    (D : ASDClosedGraph.TwoForm S.bundle) (d : EquationCore S),
    sameNativeSmoothPrototype S a A F ∧
    actualTimedLift S «Π₀» V path (coreConnection S a) R W ∧
    sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W ∧
    plus D = D ∧
    (readOriginalFullCurvature S D =ᵐ[S.measure] fun q => Ω a b q) ∧
    y.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-2) d ∧
    ∀ q, d.val.val q = (plus F q).toContinuousMultilinearMap +
      (plus W q).toContinuousMultilinearMap + (D q).toContinuousMultilinearMap

def actualFullZeroTrace (S : ASDSetup.Raw.{u} disk ν omega)
    («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
    (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
    (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
    (x : S.Configuration) (a : ℕ → ActualCore S)
    (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle) : Prop :=
  (∃ z : EquationSpace S, z.val = 0 ∧
    Tendsto (fun n => (actualCoreOf S (a n),y n)) atTop (𝓝 (x,z))) ∧
  ∀ n, fullCoreRows S «Π₀» V path γ ε C M L B Ω b (a n) (y n) (F n) (W n)

def nativeKappa (S : ASDSetup.Raw.{u} disk ν omega) (x : S.Configuration) (κ : ℝ) : Prop :=
  ASDClosedGraph.OriginalKappaRelation S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order x κ

theorem actual_slice_comparison {P₀ : WeightedFamily K}
    (V : SmoothGradientOutput ν P₀) (π₀ : Perturbation) (A : SmoothConnection K)
    (ε C M L B γ : ℝ)
    (F G : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)))
    (h : sliceAnalyticInputs V π₀ A ε C M L B F G)
    (hε : 0 < ε) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hγ : 2 * Real.pi^2 * max (2 * C * L) (B / ε) * ‖π₀‖ ≤ γ) :
    (2 * Real.pi^2)^2 * ‖G‖^2 ≤ γ^2 * ‖F‖^2 := by
  let J := max (2 * C * L) (B / ε)
  have hG : ‖G‖ ≤ J * ‖π₀‖ * ‖F‖ := by
    by_cases hlo : ‖F‖ < ε
    · obtain ⟨A₀,H,a,q,_,_,_,_,ha,hH,hq,hsmall,hLip⟩ := h.2.2.2 hlo
      have h0 := (norm_nonneg a).trans ha
      have h1 := hH.trans (mul_le_mul_of_nonneg_left (norm_sub_le F q) hC)
      have h2 := mul_le_mul_of_nonneg_left hq hC
      have h3 := mul_le_mul_of_nonneg_right hsmall h0
      have h4 : H ≤ 2 * C * ‖F‖ := by linarith
      calc
        ‖G‖ ≤ L * ‖π₀‖ * ‖a‖ := hLip
        _ ≤ L * ‖π₀‖ * (2 * C * ‖F‖) := by gcongr; exact ha.trans h4
        _ = (2 * C * L) * ‖π₀‖ * ‖F‖ := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have hdiv : B ≤ J * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
      have hJ : 0 ≤ J := (div_nonneg hB hε.le).trans (le_max_right _ _)
      calc
        ‖G‖ ≤ B * ‖π₀‖ := h.2.2.1
        _ ≤ J * ε * ‖π₀‖ := by gcongr
        _ ≤ J * ‖F‖ * ‖π₀‖ := by gcongr; exact le_of_not_gt hlo
        _ = _ := by ring
  have hfg : (2 * Real.pi^2) * ‖G‖ ≤ γ * ‖F‖ := by
    calc
      _ ≤ (2 * Real.pi^2) * (J * ‖π₀‖ * ‖F‖) := by gcongr
      _ = (2 * Real.pi^2 * J * ‖π₀‖) * ‖F‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hγ (norm_nonneg F)
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hfg 2

theorem read_integral_sq {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Y}
    (x : Lp E 2 μ) (f : Y → E) (hx : (fun q => x q) =ᵐ[μ] f) :
    (∫ q, ‖f q‖^2 ∂μ) = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq x,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with q hq
  exact (congrArg (fun z : E => ‖z‖^2) hq).symm.trans (real_inner_self_eq_norm_sq _).symm

theorem actual_both_parts_converge {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Y}
    (s : Set Y) (D Z : ℕ → Lp E 2 μ) (v : Lp E 2 μ)
    (hD : ∀ n, ∀ᵐ q ∂μ, q ∉ s → D n q = 0)
    (hZ : ∀ n, ∀ᵐ q ∂μ, q ∈ s → Z n q = 0)
    (hs : Tendsto (fun n => D n + Z n) atTop (𝓝 v)) :
    ∃ d z, Tendsto D atTop (𝓝 d) ∧ Tendsto Z atTop (𝓝 z) ∧ d + z = v ∧
      ‖v‖^2 / (2 : ℝ) = ‖d‖^2 / 2 + ‖z‖^2 / 2 := by
  have hdiff (n m : ℕ) : dist (D n) (D m) ≤ dist (D n + Z n) (D m + Z m) := by
    have hstep := same_disjoint_native_interior_and_end_loads_have_exact_energy_sum
      μ s (D n - D m) (Z n - Z m) (by
        filter_upwards [hD n,hD m,Lp.coeFn_sub (D n) (D m)] with q hn hm hqm hq
        change (D n - D m) q = D n q - D m q at hqm
        rw [hqm,hn hq,hm hq,sub_self]) (by
        filter_upwards [hZ n,hZ m,Lp.coeFn_sub (Z n) (Z m)] with q hn hm hqm hq
        change (Z n - Z m) q = Z n q - Z m q at hqm
        rw [hqm,hn hq,hm hq,sub_self])
    rw [dist_eq_norm, dist_eq_norm, show D n + Z n - (D m + Z m) = D n - D m + (Z n - Z m) by abel]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [hstep.2, sq_nonneg ‖Z n - Z m‖]
  have hC : CauchySeq D := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq ε hε
    exact ⟨N,fun m hm n hn => lt_of_le_of_lt (hdiff m n) (hN m hm n hn)⟩
  obtain ⟨d,hd⟩ := cauchySeq_tendsto_of_complete hC
  have hz : Tendsto Z atTop (𝓝 (v - d)) := (hs.sub hd).congr (fun n => by
    change D n + Z n - D n = Z n
    abel)
  refine ⟨d,v-d,hd,hz,by abel,?_⟩
  have hr := ((hd.norm.pow 2).div_const (2 : ℝ)).add ((hz.norm.pow 2).div_const (2 : ℝ))
  exact tendsto_nhds_unique ((hs.norm.pow 2).div_const (2 : ℝ)) (hr.congr fun n =>
    (same_disjoint_native_interior_and_end_loads_have_exact_energy_sum μ s (D n) (Z n)
      (hD n) (hZ n)).2.symm)

theorem actual_integrated_end_control
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
    (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
    (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
    (F W : ASDClosedGraph.TwoForm S.bundle) (f z : PhysicalBodyRead S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let Z := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W
    smallSelection γ path ε C M L B →
    actualTimedLift S «Π₀» V path (coreConnection S a) R W →
    sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
    ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
    ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S Z) →
    (∀ᵐ q ∂S.measure, ¬ ActiveEnd S q → z q = 0) ∧ ‖z‖^2 ≤ γ^2 * (‖f‖^2 / 2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  intro Z hγ hLift hSlices hf hz
  have hOff (q : NativeP S) (h : ¬ ActiveEnd S q) : readOriginalFullCurvature S Z q = 0 := by
    apply original_pointwise_zero_tensor_has_zero_old_read S
    have hLiftZero := hLift.1 q h
    letI : NormedAddCommGroup (S.bundle.Fiber q) :=
      ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : InnerProductSpace ℂ (S.bundle.Fiber q) :=
      ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : NormedSpace ℝ (S.bundle.Fiber q) :=
      ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : FiniteDimensional ℂ (S.bundle.Fiber q) :=
      ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : CompleteSpace (S.bundle.Fiber q) :=
      ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    apply ContinuousAlternatingMap.ext
    intro v
    simp [Z, ASDClosedGraph.selfDualPart, hLiftZero, ASDGeometry.hodgeAt,
      ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smulRight_apply]
  refine ⟨?_,?_⟩
  · filter_upwards [hz] with q hq hn
    exact hq.trans (hOff q hn)
  let U := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
  let J := fun q => ‖readOriginalFullCurvature S Z q‖^2
  have hIU : Integrable U S.measure := (norm_sq_integrable (MemLp.ae_eq hf (Lp.memLp f))).div_const 2
  have hIJ : Integrable J S.measure := norm_sq_integrable (MemLp.ae_eq hz (Lp.memLp z))
  obtain ⟨hOpen,hSep,c,hc⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  let core := nativeCore S.completion
  let region := nativeEndRegion S.completion
  let μ := S.measure
  have hsplit (g : NativeP S → ℝ) (hg : Integrable g μ) :
      (∫ q, g q ∂μ) = (∫ q in core, g q ∂μ) +
        ((∫ q in region false, g q ∂μ) + (∫ q in region true, g q ∂μ)) := by
    have h := split_actual_body_and_end_measures S hOpen hSep
    have hC : Integrable g (μ.restrict core) := hg.integrableOn
    have hL : Integrable g (μ.restrict (region false)) := hg.integrableOn
    have hR : Integrable g (μ.restrict (region true)) := hg.integrableOn
    exact (congrArg (fun m : Measure (NativeP S) => ∫ q, g q ∂m) h).trans
      (by rw [integral_add_measure hC (hL.add_measure hR),integral_add_measure hL hR])
  have hCore : (∫ q in core, J q ∂μ) = 0 := by
    have hmeas : MeasurableSet core :=
      ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
    rw [← integral_zero (NativeP S) ℝ (μ := μ.restrict core)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hmeas] with q hq
    have ha : ¬ ActiveEnd S q := by
      rintro ⟨e,p,t,hp,he⟩
      have hreg := (mem_nativeEndRegion S.completion e q).mpr ⟨p,hp,t,he.symm⟩
      cases e
      · exact hq (Or.inl hreg)
      · exact hq (Or.inr hreg)
    simp [J,hOff q ha]
  have hEnd (e : Bool) : (∫ q in region e, J q ∂μ) ≤ γ^2 * (∫ q in region e, U q ∂μ) := by
    letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    obtain ⟨hJ,tJ⟩ := uncut_signed_curvature_transport S e (c e) (hc e) J hIJ
    obtain ⟨hU,tU⟩ := uncut_signed_curvature_transport S e (c e) (hc e) U hIU
    dsimp only [region,μ]
    rw [tJ,tU]
    unfold uncutRealTimeProduct at hJ hU ⊢
    rw [integral_prod _ hJ, integral_prod _ hU, ← integral_const_mul]
    apply integral_mono_ae hJ.integral_prod_left (hU.integral_prod_left.const_mul _)
    filter_upwards [hSlices e (c e) (hc e), hU.prod_right_ae,
      ae_restrict_mem ((isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).measurableSet)] with t ht hu ht'
    obtain ⟨F₀,G₀,han,hrow⟩ := ht ht'
    obtain ⟨hε,hC,_,hL,hB,hbound⟩ := hγ e
    have hcomp := actual_slice_comparison _ _ _ _ _ _ _ _ γ F₀ G₀ han hε hC hL hB (hbound t ht')
    let yq := fun y => (c e (endTimeCylinder K e (t,y))).val
    have hLeft : (∫ y, J (yq y) ∂endBaseVolume K ν e) = (2 * Real.pi^2)^2 * ‖G₀‖^2 := by
      rw [← read_integral_sq G₀ (fun y => G₀ y) Filter.EventuallyEq.rfl, ← integral_const_mul]
      exact integral_congr_ae (hrow.mono fun y hy => hy.1)
    have hRight : ‖F₀‖^2 ≤ ∫ y, U (yq y) ∂endBaseVolume K ν e := by
      rw [← read_integral_sq F₀ (fun y => F₀ y) Filter.EventuallyEq.rfl]
      apply integral_mono_ae (norm_sq_integrable (Lp.memLp F₀)) hu
      filter_upwards [hrow] with y hy
      obtain ⟨T,hT⟩ := hy.2
      exact (le_add_of_nonneg_right (sq_nonneg ‖T‖)).trans_eq hT.symm
    exact hLeft.le.trans (hcomp.trans (mul_le_mul_of_nonneg_left hRight (sq_nonneg _)))
  have hcoreU : 0 ≤ (∫ q in core, U q ∂μ) := integral_nonneg fun q => by unfold U; positivity
  have hz' : (∫ q, J q ∂μ) = ‖z‖^2 := read_integral_sq z _ hz
  have hf' : (∫ q, U q ∂μ) = ‖f‖^2 / 2 := by
    unfold U
    rw [integral_div,read_integral_sq f _ hf]
  rw [← hz', ← hf',hsplit J hIJ,hsplit U hIU,hCore]
  linarith [hEnd false,hEnd true,mul_nonneg (sq_nonneg γ) hcoreU]

theorem actual_continuous_reads
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν)
    (hS : S.GeometryConditions) (hNormal : ActualFlatNormalConvention S)
    (hFlat : S.BoundaryIsFlat)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∃ raw proj : S.Configuration → PhysicalBodyRead S, Continuous raw ∧ Continuous proj ∧
      (∀ y, ∃ T, sameNativeWeakCurvature S y T) ∧
      ∀ y T, sameNativeWeakCurvature S y T →
        ((fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S T) ∧
        ((fun q => proj y q) =ᵐ[S.measure] readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric T)) := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (NativeP S) := borel _
  let μ := S.measure
  have hσ :=
    (OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      S hFrames).2.2.1
  obtain ⟨Fref, href, _, _, _, _, hFin, _⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hS hNormal hFlat hFrames
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference.val.val S.nativeAdjoint p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint p k
  let A := X 1 (S.order-1)
  let Y := X 2 (S.order-2)
  let toA : S.Configuration → A := fun y => ⟨y.val, by
    change y.val ∈ (X 1 (S.order-1) : Set _)
    rw [hX 1 (S.order-1)]
    exact y.property⟩
  have htoA : Continuous toA := continuous_subtype_val.subtype_mk _
  have hParent :=
    OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa.the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa
      S hν hS
  obtain ⟨inc, hCont, hRows, _⟩ := hParent.2.2.2 X hX Fref href hFin
  have bridge (y : S.Configuration) (T : ASDClosedGraph.TwoForm S.bundle)
      (hT : sameNativeWeakCurvature S y T) :
      MemLp (readOriginalFullCurvature S T) 2 μ ∧
      (readOriginalFullCurvature S T =ᵐ[μ] fun q =>
        readOriginalFullCurvature S Fref q +
          (inc (toA y)).val.ofLp ⟨0, Nat.succ_pos (S.order-2)⟩ q) := by
    obtain ⟨H, hH, hMem, hRead⟩ := hRows (toA y)
    have hH' : sameNativeWeakCurvature S y H := hH
    have hEq := read_original_same_configuration_ae S hS y T H hT hH'
    exact ⟨MemLp.ae_eq hEq.symm hMem, hEq.trans hRead⟩
  let Z := Lp ActualReadVector 2 μ
  let proj : Y →L[ℝ] Z :=
    (PiLp.proj 2 _ ⟨0, Nat.succ_pos (S.order-2)⟩).comp Y.subtypeL
  let A0 := hFin.toLp (readOriginalFullCurvature S Fref)
  let W := fun y : S.Configuration => A0 + proj (inc (toA y))
  have hWcont : Continuous W := continuous_const.add (proj.continuous.comp (hCont.comp htoA))
  have hToLp (y : S.Configuration) (T : ASDClosedGraph.TwoForm S.bundle)
      (hT : MemLp (readOriginalFullCurvature S T) 2 μ)
      (hT' : readOriginalFullCurvature S T =ᵐ[μ] fun q =>
        readOriginalFullCurvature S Fref q +
          (inc (toA y)).val.ofLp ⟨0, Nat.succ_pos (S.order-2)⟩ q) :
      hT.toLp (readOriginalFullCurvature S T) = W y := by
    apply Lp.ext
    filter_upwards [hT.coeFn_toLp, hFin.coeFn_toLp, Lp.coeFn_add A0 (proj (inc (toA y))), hT']
      with q hTq hRefq hSumq hReadq
    exact hTq.trans (hReadq.trans (hSumq.trans (congrArg (fun r => r + proj (inc (toA y)) q) hRefq)).symm)
  let R := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart E g
  let r := ASDDomains.coefficientDimension
  let hB := metricOrientationSign_norm G
  let Q : Z →L[ℝ] Z := (projectSlot hσ.aemeasurable hB 0 r).mkContinuous 1 (fun z => by
    simpa only [one_mul] using projectSlot_norm hσ.aemeasurable hB 0 r z)
  have hPlusAE (T : ASDClosedGraph.TwoForm E) (hT : MemLp (R T) 2 μ) :
      (fun q => Q (hT.toLp (R T)) q) =ᵐ[μ] R (plus T) := by
    filter_upwards [projectSlotFun_ae hσ.aemeasurable hB 0 r (hT.toLp (R T)), hT.coeFn_toLp]
      with q hslot hc
    have hpoint := original_weak_selfdual_readout E J g T q
    change Q (hT.toLp (R T)) q = _
    change Q (hT.toLp (R T)) q = _ at hslot
    rw [hslot, hc]
    exact hpoint.symm
  refine ⟨W,fun y => Q (W y),hWcont,Q.continuous.comp hWcont,?_,?_⟩
  · intro y
    obtain ⟨T,hT,_⟩ := hRows (toA y)
    exact ⟨T,hT⟩
  · intro y T h
    obtain ⟨hT,hRead⟩ := bridge y T h
    change ((fun q => W y q) =ᵐ[μ] R T) ∧ ((fun q => Q (W y) q) =ᵐ[μ] R (plus T))
    rw [← hToLp y T hT hRead]
    exact ⟨hT.coeFn_toLp,hPlusAE T hT⟩

theorem high_graph_zero_slot (S : ASDSetup.Raw.{u} disk ν omega)
    (c : EquationCore S) (y : EquationSpace S)
    (F W D : ASDClosedGraph.TwoForm S.bundle)
    (hc : y.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-2) c) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ q, c.val.val q = (F q).toContinuousMultilinearMap +
      (W q).toContinuousMultilinearMap + (D q).toContinuousMultilinearMap) →
    ∀ᵐ q ∂S.measure, y.val.ofLp 0 q =
      readOriginalFullCurvature S F q + readOriginalFullCurvature S W q +
        readOriginalFullCurvature S D q := by
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let TForm := ASDClosedGraph.TwoForm E
  let VRead := ActualReadVector
  let read := readOriginalFullCurvature S
  let j0 : Fin (S.order-2+1) := 0
  let slot : ASDDomains.JetSpace μ 2 (S.order-2) →L[ℝ] Lp VRead 2 μ :=
    PiLp.proj 2 _ j0
  let CT := ASDAdjoint.CovariantTensor E 2
  let reader (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q ASDDomains.coefficientBasis
  let rd : CT → P → VRead := CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1)
  have hRd (T : CT) (q : P) : rd T q = reader q (T q) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis g T q
  have hRead (H : TForm) (q : P) : read H q = reader q (H q).toContinuousMultilinearMap := hRd _ q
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
  intro heq
  filter_upwards [hCoreRead c y.val hc] with q hq
  change slot y.val q = read F q + read W q + read D q
  rw [← hq,hRd,heq,hRead,hRead,hRead,map_add,map_add]

theorem native_charge_read
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (x : S.Configuration) (F : ASDClosedGraph.TwoForm S.bundle)
    (hRepr : sameNativeWeakCurvature S x F) (f p : PhysicalBodyRead S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
    ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F)) →
    ∃ κ, nativeKappa S x κ ∧ (∀ κ', nativeKappa S x κ' → κ' = κ) ∧
      ‖f‖^2 / 2 = 4 * Real.pi^2 * κ + 2 * (‖p‖^2 / 2) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
  let density := fun T q => ‖read T q‖^2 / (2 : ℝ)
  intro hf hp
  have hF := MemLp.ae_eq hf (Lp.memLp f)
  have hPlus := MemLp.ae_eq hp (Lp.memLp p)
  have hPoint (T : ASDClosedGraph.TwoForm S.bundle) (q : P) :
      κDensity T q = (‖read T q‖^2 - 2 * ‖read (plus T) q‖^2) / (8 * Real.pi^2) := by
    exact pointwise_original_signed_split S hν hGeom T q
  have hUniq :=
    (OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits
      S hν hGeom).1
  have hIntF := norm_sq_integrable hF
  have hIntP := norm_sq_integrable hPlus
  have hIntκ : Integrable (κDensity F) μ := by
    have h := (hIntF.sub (hIntP.const_mul (2 : ℝ))).const_mul (8 * Real.pi ^ 2)⁻¹
    apply h.congr
    filter_upwards with q
    change (8 * Real.pi ^ 2)⁻¹ * (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) = κDensity F q
    simpa only [div_eq_inv_mul] using (hPoint F q).symm
  have hDF : Integrable (density F) μ := by
    simpa only [density, div_eq_inv_mul] using hIntF.const_mul (2 : ℝ)⁻¹
  have hDP : Integrable (density (plus F)) μ := by
    simpa only [density, div_eq_inv_mul] using hIntP.const_mul (2 : ℝ)⁻¹
  let κ := ∫ q, κDensity F q ∂μ
  have hRel : nativeKappa S x κ := ⟨F,hRepr,hIntκ,rfl⟩
  have hDensity (q : P) : density F q = (4 * Real.pi ^ 2) * κDensity F q + 2 * density (plus F) q := by
    have h := (eq_div_iff (by positivity : (8 * Real.pi ^ 2 : ℝ) ≠ 0)).mp (hPoint F q)
    change ‖read F q‖ ^ 2 / (2 : ℝ) =
      (4 * Real.pi ^ 2) * κDensity F q + 2 * (‖read (plus F) q‖ ^ 2 / (2 : ℝ))
    linear_combination -(1/2 : ℝ) * h
  refine ⟨κ,hRel,fun κ' hκ' => hUniq x κ' κ hκ' hRel,?_⟩
  have hId : (∫ q, density F q ∂μ) = (4 * Real.pi^2) * κ + 2 * (∫ q, density (plus F) q ∂μ) := by
    calc
      _ = ∫ q, (4 * Real.pi^2) * κDensity F q + 2 * density (plus F) q ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hDensity)
      _ = _ := by rw [integral_add (hIntκ.const_mul _) (hDP.const_mul _),integral_const_mul,integral_const_mul]
  unfold density at hId
  rw [integral_div,integral_div,read_integral_sq f _ hf,read_integral_sq p _ hp] at hId
  exact hId

def ActualFullEnergyControlWithTheSameInteriorAndEnds : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
      (∀ i q, q ∈ tsupport (X i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω ∧
        ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
          (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
          (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          0 ≤ γ → γ < 1 → smallSelection γ path ε C M L B →
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∃ (H : ASDClosedGraph.TwoForm S.bundle) (κ : ℝ)
            (f p z d : PhysicalBodyRead S) (fn zn : ℕ → PhysicalBodyRead S),
            sameNativeWeakCurvature S x H ∧ nativeKappa S x κ ∧
            (∀ κ', nativeKappa S x κ' → κ' = κ) ∧
            ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S H) ∧
            ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)) ∧
            (∀ n, (fun q => fn n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) ∧
            (∀ n, (fun q => zn n q) =ᵐ[S.measure] readOriginalFullCurvature S
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W n))) ∧
            Tendsto fn atTop (𝓝 f) ∧ Tendsto zn atTop (𝓝 z) ∧
            Tendsto (fun n => Ω (a n) b) atTop (𝓝 d) ∧
            p + z + d = 0 ∧
            (∀ n, ‖zn n‖^2 ≤ γ^2 * (‖fn n‖^2 / 2)) ∧
            ‖p‖^2 / 2 = ‖z‖^2 / 2 + ‖d‖^2 / 2 ∧
            2 * (‖z‖^2 / 2) ≤ γ^2 * (‖f‖^2 / 2) ∧
            ‖d‖^2 / 2 ≤ (1/2 : ℝ)^2 * ‖b‖^2 ∧
            ‖f‖^2 / 2 = 4 * Real.pi^2 * κ + 2 * (‖p‖^2 / 2) ∧
            (1 - γ^2) * (‖f‖^2 / 2) ≤ 4 * Real.pi^2 * κ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            -((1/2 : ℝ)^2 * ‖b‖^2 / (2 * Real.pi^2)) ≤ κ ∧
            ‖f‖^2 / 2 ≤ (4 * Real.pi^2 * κ + 2 * (1/2 : ℝ)^2 * ‖b‖^2) / (1 - γ^2)

theorem the_original_forced_body_has_its_actual_global_energy_control :
    ActualFullEnergyControlWithTheSameInteriorAndEnds.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames X value further hInt
  let L : Set (NativeP S) := {q | ¬ CobordismPerturbations.ActiveEnd S q}
  have hSupport (i : ℕ) : tsupport (X i).ζ ⊆ L := fun q hq => hInt i q hq
  obtain ⟨B,hGeo,hSeries⟩ := the_same_fixed_compact_native_interior_table_has_its_physical_energy S hG hFrames X
  let tame := withActualGeometricValue B further
  let c := fixedDivisor value tame
  have hSlot (i : ℕ) : B i ≤ tame i 0 := le_rfl
  obtain ⟨C,hC,hc,hRat,hRows⟩ := hSeries L hSupport value tame 0 hSlot
  choose A T H Ω hA hT hPlus hSingleOff hRead hNorm hHas hSize hOff using hRows
  have hSharp (n : ActualCore S) (b : Coefficients) : ‖Ω n b‖^2 / (2 : ℝ) ≤ (1/2 : ℝ)^2 * ‖b‖^2 := by
    have hBound (i : ℕ) : (B i : ℝ) / c i ≤ 1/2 :=
      (new_actual_body_table_retains_its_geometric_value_slot B further value i).2
    obtain ⟨Ω',hF,hBound'⟩ :=
      same_body_coefficients_sum_in_the_normalized_exterior_energy
        (fun i => (B i : ℝ)) c (1/2) (by norm_num) (fun i => (B i).coe_nonneg)
        hc hBound (H n) (hNorm n) b
    rwa [show Ω' = Ω n b from hF.unique (hHas n b)] at hBound'
  have hOut (a : ActualCore S) (b : Coefficients) :
      ∀ᵐ q ∂S.measure, ActiveEnd S q → Ω a b q = 0 := by
    filter_upwards [hOff a b] with q hq h
    exact hq (fun r => r h)
  refine ⟨B,Ω,⟨hGeo,new_actual_body_table_retains_its_geometric_value_slot B further value,
    fun a => ⟨A a,T a,H a,hA a,hT a,hPlus a,hSingleOff a,hRead a,hHas a,hSharp a,hOut a⟩⟩,?_⟩
  intro «Π₀» V path γ ε C M L₀ B₀ b x a y F W hγ hγ1 hsel htrace
  obtain ⟨⟨y₀,hy₀,hLim⟩,hStage⟩ := htrace
  obtain ⟨raw,proj,hraw,hproj,hex,hBoth⟩ := actual_continuous_reads S hν hG hN hFlat hFrames
  obtain ⟨F₀,hF₀⟩ := hex x
  obtain ⟨hf,hp⟩ := hBoth x F₀ hF₀
  obtain ⟨κ,hκ,huniq,hYM⟩ := native_charge_read S hν hG x F₀ hF₀ (raw x) (proj x) hf hp
  let slot : ASDDomains.JetSpace S.measure 2 (S.order-2) →L[ℝ] PhysicalBodyRead S :=
    PiLp.proj 2 _ 0
  let fn := fun n => raw (actualCoreOf S (a n))
  let pn := fun n => proj (actualCoreOf S (a n))
  let zn := fun n => slot (y n).val - pn n - Ω (a n) b
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  have stages (n : ℕ) :
      ((fun q => fn n q) =ᵐ[S.measure] read (F n)) ∧
      ((fun q => zn n q) =ᵐ[S.measure] read (plus (W n))) ∧
      (∀ᵐ q ∂S.measure, ¬ ActiveEnd S q → zn n q = 0) ∧
      ‖zn n‖^2 ≤ γ^2 * (‖fn n‖^2 / 2) := by
    obtain ⟨Aₙ,R,D,d,hproto,hLift,hSlices,hD,hDread,hjet,heq⟩ := hStage n
    obtain ⟨hfₙ,hpₙ⟩ := hBoth (actualCoreOf S (a n)) (F n) hproto.2.2
    have hslot := high_graph_zero_slot S d (y n) (plus (F n)) (plus (W n)) D hjet heq
    have hz : (fun q => zn n q) =ᵐ[S.measure] read (plus (W n)) := by
      filter_upwards [hslot,hDread,hpₙ,Lp.coeFn_sub (slot (y n).val) (pn n),
        Lp.coeFn_sub (slot (y n).val - pn n) (Ω (a n) b)] with q hs hd hq hsub htot
      change slot (y n).val q = read (plus (F n)) q + read (plus (W n)) q + read D q at hs
      change pn n q = read (plus (F n)) q at hq
      change read D q = Ω (a n) b q at hd
      change (slot (y n).val - pn n) q = slot (y n).val q - pn n q at hsub
      change zn n q = (slot (y n).val - pn n) q - Ω (a n) b q at htot
      change zn n q = read (plus (W n)) q
      rw [htot,hsub,hs,hq,hd]
      abel
    exact ⟨hfₙ,hz,actual_integrated_end_control S hG «Π₀» V path γ ε C M L₀ B₀
      (a n) R (F n) (W n) (fn n) (zn n) hsel hLift hSlices hfₙ hz⟩
  have ha : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hLim
  have hfn : Tendsto fn atTop (𝓝 (raw x)) := (hraw.tendsto x).comp ha
  have hpn : Tendsto pn atTop (𝓝 (proj x)) := (hproj.tendsto x).comp ha
  have hy : Tendsto (fun n => slot (y n).val) atTop (𝓝 0) := by
    have hy' : Tendsto (fun n => y n) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hLim
    have ht : Tendsto (fun n => slot (y n).val) atTop (𝓝 (slot y₀.val)) :=
      (slot.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hy')
    rwa [hy₀,map_zero] at ht
  have hsum : Tendsto (fun n => Ω (a n) b + zn n) atTop (𝓝 (-proj x)) := by
    have ht := hy.sub hpn
    rw [zero_sub] at ht
    exact ht.congr fun n => by change slot (y n).val - pn n = Ω (a n) b + zn n; unfold zn; abel
  obtain ⟨d,z,hd,hz,hs,hEq⟩ := actual_both_parts_converge L (fun n => Ω (a n) b)
    zn (-proj x) (fun n => hOff (a n) b) (fun n => (stages n).2.2.1) hsum
  rw [norm_neg] at hEq
  have hsplit : ‖proj x‖^2 / 2 = ‖z‖^2 / 2 + ‖d‖^2 / 2 := hEq.trans (add_comm _ _)
  have hEnd : ‖z‖^2 ≤ γ^2 * (‖raw x‖^2 / 2) :=
    le_of_tendsto_of_tendsto (hz.norm.pow 2)
      (((hfn.norm.pow 2).div_const 2).const_mul (γ^2))
      (Eventually.of_forall fun n => (stages n).2.2.2)
  have hBody : ‖d‖^2 / 2 ≤ (1/2 : ℝ)^2 * ‖b‖^2 :=
    le_of_tendsto ((hd.norm.pow 2).div_const 2)
      (Eventually.of_forall fun n => hSharp (a n) b)
  have hAbs : (1 - γ^2) * (‖raw x‖^2 / 2) ≤
      4 * Real.pi^2 * κ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 := by linarith only [hYM,hsplit,hEnd,hBody]
  have hpos : 0 < 1 - γ^2 := by nlinarith
  refine ⟨F₀,κ,raw x,proj x,z,d,fn,zn,hF₀,hκ,huniq,hf,hp,
    fun n => (stages n).1, fun n => (stages n).2.1,hfn,hz,hd,?_,
    fun n => (stages n).2.2.2,hsplit,by linarith only [hEnd],hBody,hYM,hAbs,?_,?_⟩
  · rw [add_assoc,add_comm z,hs,add_neg_cancel]
  · rw [← neg_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi^2)).2
    linarith only [hAbs,
      mul_nonneg hpos.le (div_nonneg (sq_nonneg ‖raw x‖) (by norm_num : (0:ℝ) ≤ 2))]
  · exact (le_div_iff₀ hpos).mpr ((mul_comm _ _).le.trans hAbs)

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``actual_both_parts_converge
  let some (.thmInfo info) := env.find? decl | throwError "B3013 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget.same_disjoint_native_interior_and_end_loads_have_exact_energy_sum, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3013 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3013_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3013 unexpected axioms {decl} {axs}"
  logInfo m!"B3013_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``actual_integrated_end_control
  let some (.thmInfo info) := env.find? decl | throwError "B3013 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``actual_slice_comparison, 15),
    (``read_integral_sq, 3),
    (``original_b2238_regions_supply_their_actual_uncut_b2481_reads, 6),
    (``uncut_signed_curvature_transport, 9),
    (``split_actual_body_and_end_measures, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3013 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3013_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3013 unexpected axioms {decl} {axs}"
  logInfo m!"B3013_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``actual_continuous_reads
  let some (.thmInfo info) := env.find? decl | throwError "B3013 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume, 5),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa.the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces.read_original_same_configuration_ae, 9)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3013 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3013_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3013 unexpected axioms {decl} {axs}"
  logInfo m!"B3013_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``native_charge_read
  let some (.thmInfo info) := env.find? decl | throwError "B3013 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits, 7),
    (``read_integral_sq, 3),
    (``pointwise_original_signed_split, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3013 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3013_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3013 unexpected axioms {decl} {axs}"
  logInfo m!"B3013_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_original_forced_body_has_its_actual_global_energy_control
  let some (.thmInfo info) := env.find? decl | throwError "B3013 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy.the_same_fixed_compact_native_interior_table_has_its_physical_energy, 8),
    (``KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget.new_actual_body_table_retains_its_geometric_value_slot, 4),
    (``KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget.same_body_coefficients_sum_in_the_normalized_exterior_energy, 8),
    (``actual_integrated_end_control, 19),
    (``actual_continuous_reads, 10),
    (``native_charge_read, 10),
    (``actual_both_parts_converge, 7),
    (``high_graph_zero_slot, 8)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3013 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3013_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3013 unexpected axioms {decl} {axs}"
  logInfo m!"B3013_STD3 {decl} {axs}"

#print axioms the_original_forced_body_has_its_actual_global_energy_control
end KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
