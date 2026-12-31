import KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
import KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl
import Mathlib.Tactic.FieldSimp
import KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGapIsFixedBeforeBothActualWeights
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open CovariantSobolev
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
open private slice_power from KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower
open private liftNullToSlices from
  KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative

namespace KnotHolonomy.ProofExecution20261113.OriginalBothEndsBoundOneScalarReadWithoutAProjectedTest

universe u

private theorem small_end_drift :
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
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let height := actualCompletedHeight disk;
  let time := fun p : P => height p.val;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  ∀ (β : Tensor 1) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let βr := fun p : P => CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (β p);
  ∀ C : ℝ, 0 < C → ∃ τ b₀ : ℝ, 5 ≤ τ ∧ 0 ≤ b₀ ∧ C * (2 * b₀) ≤ 1/2 ∧
    ∀ e, ∀ᵐ p : P ∂μ.restrict (R e), τ < time p → ‖βr p‖^2 ≤ b₀^2 := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom Tensor
    φ hReg height time endMap domain R b Adj β aH hAW βr
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  intro C hC
  obtain ⟨M,hM,hMb⟩ :=
    same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound
      S hGeom 1 S.order hGeom.order_admissible
  let U₀ := ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH
  have hz : MemLp U₀ ∞ μ := by
    rw [memLp_iff]
    exact (hMb aH).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top))
  let B := (eLpNorm U₀ ∞ μ).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let b₀ := (4 * C)⁻¹
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have hbC : C * (2 * b₀) ≤ 1 / 2 := by
    apply le_of_eq
    dsimp only [b₀]
    field_simp
    ring
  have hRep : βr =ᵐ[μ] fun q => φ q • U₀ q := by
    filter_upwards [hAW] with q hq
    have hRead : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) β q = βr q := by
      simp [CovariantWeakSobolev.weightedTensor,βr,CFCMetricReadout.originalTensorReadout]
      rfl
    exact hRead.symm.trans hq
  have hBound : ∀ᵐ p : P ∂μ, ‖U₀ p‖ ≤ B := by
    have hbd : ∀ᵐ p : P ∂μ, ‖U₀ p‖ₑ ≤ eLpNorm U₀ ∞ μ := by
      rw [eLpNorm_exponent_top hz.aestronglyMeasurable]
      exact enorm_ae_le_eLpNormEssSup U₀ μ
    filter_upwards [hbd] with p hp
    simpa only [B,toReal_enorm] using ENNReal.toReal_mono hz.eLpNorm_ne_top hp
  have hw : S.EndWeightConditions (fun _ => True) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg).1
  obtain ⟨region,readTime,p₀,hU,_,hopen,hread,htEq,_,hreadEnd,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom
  have hUR : region = R := funext hU
  have htimes (e : Bool) (p : P) (hp : p ∈ R e) :
      φ p = Real.exp (-S.delta e * time p) := by
    rw [← hUR] at hp
    obtain ⟨z,hz',htz,hqz⟩ := (hread e p).mp hp
    have hval := hw.1.2.2.2 e z htz hz'
    rw [ite_eq_left trivial] at hval
    have ht : time p = z.2.val := by
      rw [← hqz]
      exact (htEq e _).symm.trans (hreadEnd e z hz' htz)
    rw [ht,← hqz]
    exact hval
  let T₀ := fun e => -Real.log (b₀ / (B+1)) / S.delta e
  let τ := max 5 (max (T₀ false) (T₀ true))
  refine ⟨τ,b₀,le_max_left _ _,hb₀.le,hbC,?_⟩
  intro e
  have hδ : 0 < S.delta e := hw.1.2.2.1 e trivial
  have hT : T₀ e ≤ τ := by
    refine le_trans ?_ (le_max_right _ _)
    cases e
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hop : IsOpen (R e) := by rw [← hUR]; exact hopen e
  have hopm : @MeasurableSet P (borel P) (R e) := MeasurableSpace.GenerateMeasurable.basic _ hop
  filter_upwards [ae_restrict_mem hopm,ae_restrict_of_ae hRep,
    ae_restrict_of_ae hBound] with p hp hpβ hpB
  intro ht
  have hcut := (div_lt_iff₀ hδ).mp (hT.trans_lt ht)
  have hpB' : 0 < B + 1 := by positivity
  have hw' : φ p ≤ b₀ / (B + 1) := by
    rw [htimes e p hp,← Real.exp_log (div_pos hb₀ hpB')]
    apply Real.exp_le_exp.mpr
    linarith only [hcut]
  have hpφ : 0 < φ p := (hw.1.2.1 p).1
  rw [hpβ,norm_smul,Real.norm_of_nonneg hpφ.le]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left (hpB.trans (le_add_of_nonneg_right zero_le_one)) hpφ.le).trans
      ((le_div_iff₀ hpB').mp hw')) 2

theorem both_ends :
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
  S.GeometryConditions →
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let height := actualCompletedHeight disk;
  let _time := fun p : P => height p.val;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let _R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  ∀ (β : Tensor 1) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let _βr := fun p : P => CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (β p);
  ∀ (ell : ℕ) (_z₀ : Circle),
    0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
    S.BoundaryIsFlat →
    (∀ e : Bool,
      ∃ (b : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => b z.proj z.2) ∧ 0 < r ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega b r) →
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : Tensor 0),
    SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (V q);
  let grad := fun (V : Tensor 0) (q : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (weightedJet ad g DA.val b (fun _ => 1) V 1 q);
  let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  ∃ (B L : ℝ) (U : Bool → Set P), 0 < B ∧ 0 < L ∧
    (∀ e, MeasurableSet (U e)) ∧
    (∀ p, p ∉ U false → p ∉ U true → 1 ≤ B * φ p) ∧
    ∀ (V : Tensor 0) (a : Core 0 1) (D : ℝ),
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk D → a.val.val q = 0) →
      (fun q => (φ q)⁻¹ • a.val.val q) = V → MemLp (grad V) 2 μ →
      ∀ (z : Lp Z 2 μ) (K : ℝ), 0 ≤ K →
        (∀ᵐ p : P ∂μ, ∀ r : ℝ, ‖z p‖^2 ≤ K * ‖coef V p - r • coef j p‖^2) →
        ∀ e, (∫ p, (U e).indicator (fun q => ‖z q‖^2) p ∂μ) ≤
          K * L * ∫ p, ‖grad V p‖^2 ∂μ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom Core Tensor
    φ hReg height time endMap domain R b Adj β aH hAW βr
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  intro ell z₀ hν he ho hu hflat hcollar A DA j hj hjo hunit hcom coef grad Z
  obtain ⟨C,hC,hSpatial⟩ :=
    OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap.the_actual_spatial_coulomb_slices_have_the_same_angular_gap
      S ell z₀ hν he ho hu hflat hcollar hGeom hReg
  obtain ⟨τ,b₀,hτ,hb,hbC,htail⟩ := small_end_drift S hGeom hReg β aH hAW C hC
  obtain ⟨B,hB,hinv⟩ := (compact_scalar_inputs S hGeom hReg).2 j hj hjo hunit τ
  obtain ⟨region,readTime,_,hU,_,hopen,hread,htEq,_,hr,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom
  obtain ⟨cyl,hc,hTime,hVol,_⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u,0}
      S hGeom region readTime hopen hread hr
  let U := fun e => region e ∩ {p | τ < time p}
  have hregion (e : Bool) : @MeasurableSet P (borel P) (region e) :=
    MeasurableSpace.GenerateMeasurable.basic _ (hopen e)
  have hUs (e : Bool) : @MeasurableSet P (borel P) (U e) := by
    have ht : Continuous time := (actualCompletedHeight_continuous disk).comp continuous_subtype_val
    have hcut : IsOpen {p : P | τ < time p} := isOpen_lt continuous_const ht
    exact (hregion e).inter (MeasurableSpace.GenerateMeasurable.basic _ hcut)
  refine ⟨B,4 * C ^ 2,U,hB,by positivity,hUs,?_,?_⟩
  · intro p hn hs
    apply hinv p
    by_contra hp
    obtain ⟨e,z,htz,heq⟩ :=
      original_completion_outside_compact_body_on_original_open_end G τ (by linarith) p hp
    have hmem : p ∈ region e := by
      rw [hU]
      exact ⟨z,show 1 < z.2.val by linarith,heq⟩
    have ht : time p = z.2.val :=
      (congrArg height heq).symm.trans (actualCompletedHeight_openEnd disk e z)
    have he' : p ∈ U e := ⟨hmem,htz.trans_eq ht.symm⟩
    cases e
    · exact hn he'
    · exact hs he'
  · intro V a D ha hV hgrad z κ hK hz e
    let L := ASDGeometry.endKnot (K := K) e
    let Base := KnotHolonomy.Family.KnotComplement.Complement L
    let Time := ↥(Set.Ioi (1 : ℝ))
    let mvol := patchedConeMeasure L (ν : ℝ)
    let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ)
    let _ : IsFiniteMeasure mvol := patchedConeMeasure_isFinite L hν
    have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol =
        volume.restrict (Set.Ioi (1 : ℝ)) := map_comap_subtype_coe measurableSet_Ioi volume
    let _ : SigmaFinite timeVol :=
      SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable
        (by rw [hTimeMap]; infer_instance)
    let c : Base × Time → P := fun u => (cyl e u).val
    have hcont : Continuous c := continuous_subtype_val.comp (cyl e).continuous
    have hcm : @Measurable (Base × Time) P _ (borel P) c := hcont.measurable
    have ht (x : Base) (t : Time) : time (c (x,t)) = t.val :=
      (htEq e _).symm.trans (hTime e (x,t))
    have hu' (x : Base) (t : Time) : c (x,t) ∈ U e ↔ τ < t.val := by
      change c (x,t) ∈ region e ∧ τ < time (c (x,t)) ↔ _
      rw [ht,and_iff_right (show c (x,t) ∈ region e from (cyl e (x,t)).property)]
    refine slice_power μ mvol timeVol (region e) (U e) {t | τ < t.val}
      c hcm (hVol e) (hregion e) (hUs e) inter_subset_left hu'
      z (grad V) (fun p r => ‖coef V p - r • coef j p‖^2)
      κ (4 * C ^ 2) hK (by positivity) hgrad hz ?_
    have hU' : region = R := funext hU
    have he' : ∀ᵐ p : P ∂μ.restrict (region e), τ < time p → ‖βr p‖^2 ≤ b₀^2 := by
      rw [hU']
      exact htail e
    have hb' := liftNullToSlices μ mvol timeVol (region e) c hcm (hVol e)
      (fun p => τ < time p → ‖βr p‖^2 ≤ b₀^2) he'
    filter_upwards [hb'] with t hbt
    intro hτt hgt
    let tm : Completion.PositiveTime := ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩
    obtain ⟨hp,_,_,_,_,_,_,_,_,hcore⟩ := hSpatial β DA j hj hunit hcom e tm t.property
    let q : Base → P := fun x => ASDGeometry.endPoint G e (x.val,tm) (hp x)
    have hcq : (fun x => c (x,t)) = q := funext fun x => Subtype.ext (hc e (x,t))
    have hβt : ∀ᵐ x ∂mvol, ‖βr (q x)‖^2 ≤ b₀^2 := by
      filter_upwards [hbt] with x hx
      rw [← hcq]
      exact hx ((show τ < t.val from hτt).trans_eq (ht x t).symm)
    obtain ⟨_,_,_,_,_,_,_,hgap⟩ := hcore a D ha
    have hgq : MemLp (fun x => grad V (q x)) 2 mvol := by
      rw [← hcq]
      exact hgt
    let W : Tensor 0 := fun p => (φ p)⁻¹ • a.val.val p
    have heW : W = V := hV
    have hgW : MemLp (fun x => grad W (q x)) 2 mvol := by rw [heW]; exact hgq
    have h := hgap b₀ hb hbC hβt hgW
    let r := (∫ x, inner ℝ (coef W (q x)) (coef j (q x)) ∂mvol) / mvol.real Set.univ
    refine ⟨r,?_⟩
    have hh : Integrable (fun x => ‖coef W (q x) - r • coef j (q x)‖^2) mvol ∧
        (∫ x, ‖coef W (q x) - r • coef j (q x)‖^2 ∂mvol) ≤
          4 * C ^ 2 * (∫ x, ‖grad W (q x)‖^2 ∂mvol) := ⟨h.1,h.2.2.2.2⟩
    rw [heW,← hcq] at hh
    exact hh

private theorem checkedExpected :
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
  S.GeometryConditions →
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let height := actualCompletedHeight disk;
  let _time := fun p : P => height p.val;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let _R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  ∀ (β : Tensor 1) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let _βr := fun p : P => CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (β p);
  ∀ (ell : ℕ) (_z₀ : Circle),
    0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
    S.BoundaryIsFlat →
    (∀ e : Bool,
      ∃ (b : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => b z.proj z.2) ∧ 0 < r ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega b r) →
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : Tensor 0),
    SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (V q);
  let grad := fun (V : Tensor 0) (q : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (weightedJet ad g DA.val b (fun _ => 1) V 1 q);
  let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  ∃ (B L : ℝ) (U : Bool → Set P), 0 < B ∧ 0 < L ∧
    (∀ e, MeasurableSet (U e)) ∧
    (∀ p, p ∉ U false → p ∉ U true → 1 ≤ B * φ p) ∧
    ∀ (V : Tensor 0) (a : Core 0 1) (D : ℝ),
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk D → a.val.val q = 0) →
      (fun q => (φ q)⁻¹ • a.val.val q) = V → MemLp (grad V) 2 μ →
      ∀ (z : Lp Z 2 μ) (K : ℝ), 0 ≤ K →
        (∀ᵐ p : P ∂μ, ∀ r : ℝ, ‖z p‖^2 ≤ K * ‖coef V p - r • coef j p‖^2) →
        ∀ e, (∫ p, (U e).indicator (fun q => ‖z q‖^2) p ∂μ) ≤
          K * L * ∫ p, ‖grad V p‖^2 ∂μ := both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothEndsBoundOneScalarReadWithoutAProjectedTest
