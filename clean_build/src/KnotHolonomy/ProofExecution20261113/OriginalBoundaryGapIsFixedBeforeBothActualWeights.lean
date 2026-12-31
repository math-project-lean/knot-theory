import KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative
import KnotHolonomy.ProofExecution20261113.OriginalAngularMatrixDifferenceControlsBothActualScalarGaps
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeFibers

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualPreweightBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryGapIsFixedBeforeBothActualWeights

universe u

open private removeMeasuredMean from KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap
open private liftNullToSlices actualL2Slices twoErrorsOnOneSequence oneWeakSlice rescaleOnSlice
  from KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative

theorem the_same_end_scalar_gap_precedes_both_weights_and_supplies_the_physical_weak_slices :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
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
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let Base := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => Base e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let time := fun p : P => height p.val;
  let βr := fun (p : P) => CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (β p);
  ∃ τ₀ : ℝ, 5 ≤ τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ →
    (∀ e, ∀ᵐ p : P ∂μ.restrict (R e), τ < time p → ‖βr p‖ ^ 2 ≤ ((4 * C)⁻¹) ^ 2) ∧
  ∀ (Y : Submodule ℝ (Jet 0)),
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension));
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
  let reads := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) =>
    ∀ (a : Core₁) (v : H), v.val = jet₁ a → ∀ᵐ p : P ∂μ,
      Dp v p = (φ p)⁻¹ • grad (fun q => φ q • a.val.val q) p ∧
      Dm v p = φ p • grad (fun q => (φ q)⁻¹ • a.val.val q) p;
  let axis : Bool → P → Z := fun (e : Bool) (p : P) => (φ p * χ e p) • coef j p;
  let center := fun (h : H) (a : Bool → ℝ) (p : P) =>
    (show Z from h.val.ofLp 0 p) - (a false / (baseVol false).real Set.univ) • axis false p -
      (a true / (baseVol true).real Set.univ) • axis true p;
  let projection := fun (v : P → Z) (p : P) =>
    inner ℝ ((φ p)⁻¹ • v p) (coef j p);
  let Candidate := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (y : Y) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ) =>
    zeroY y = h.val.ofLp 0 ∧ reads Dp Dm ∧
    (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) ∧
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), time (cyl e p).val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    (∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => projection (h.val.ofLp 0) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (h.val.ofLp 0) (cyl e (x,t)).val ∂baseVol e) = a e ∧
      Integrable (fun x : Base e => projection (center h a) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (center h a) (cyl e (x,t)).val ∂baseVol e) = 0);
  let Slices := fun (Dm : H →L[ℝ] Lp GradF 2 μ) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ) =>
    ∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => ‖center h a (cyl e (x,t)).val‖ ^ 2) (baseVol e) ∧
      Integrable (fun x : Base e => ‖Dm h (cyl e (x,t)).val‖ ^ 2) (baseVol e) ∧
      (∫ x : Base e, ‖center h a (cyl e (x,t)).val‖ ^ 2 ∂baseVol e) ≤
        4 * C ^ 2 * (∫ x : Base e, ‖Dm h (cyl e (x,t)).val‖ ^ 2 ∂baseVol e);
  ∀ (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (y : Y) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ),
    Candidate Dp Dm y h cyl a → Slices Dm h cyl a
:= by
  classical
  intro K disk ν omega S₀ ell z₀ hν he ho hu hflat hcollar
  obtain ⟨C,hC,hAll⟩ :=
    OriginalAngularMatrixDifferenceControlsBothActualScalarGaps.the_actual_angular_connection_error_controls_both_scalar_gaps
      S₀ ell z₀ hν he ho hu hflat hcollar
  refine ⟨C,hC,?_⟩
  intro S hs G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro timeSet Time Base Cyl baseVol timeVol cylVol
  intro endMap height domain R χ T coef φ Native Jet hWeight
  letI : BorelSpace P := ⟨rfl⟩
  intro β A aH hAWeighted time βr
  obtain ⟨M,hM,hMb⟩ :=
    same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound S hS 1 S.order hS.order_admissible
  let U₀ := ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH
  have hz : MemLp U₀ ∞ μ := by
    rw [memLp_iff]
    exact (hMb aH).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top))
  let B := (eLpNorm U₀ ∞ μ).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let b₀ := (4 * C)⁻¹
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  have hbC : C * (2 * b₀) ≤ 1 / 2 := by
    apply le_of_eq
    dsimp only [b₀]
    field_simp <;> ring
  have hRep : βr =ᵐ[μ] fun q => φ q • U₀ q := by
    filter_upwards [hAWeighted] with q hq
    have hRead : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) β q = βr q := by
      simp [CovariantWeakSobolev.weightedTensor,βr,CFCMetricReadout.originalTensorReadout] <;> rfl
    exact hRead.symm.trans hq
  have hBound : ∀ᵐ p : P ∂μ, ‖U₀ p‖ ≤ B := by
    have hbd : ∀ᵐ p : P ∂μ, ‖U₀ p‖ₑ ≤ eLpNorm U₀ ∞ μ := by
      rw [eLpNorm_exponent_top hz.aestronglyMeasurable]
      exact enorm_ae_le_eLpNormEssSup U₀ μ
    filter_upwards [hbd] with p hp
    simpa only [B,toReal_enorm] using ENNReal.toReal_mono hz.eLpNorm_ne_top hp
  have hW : S.EndWeightConditions (fun _ => True) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).1
  obtain ⟨region,readTime,p₀,hU,hDisj,hopen,hread,htEq,hTimeM,hreadEnd,hp₀,_,_,_,_,hbox,Kb,hKb,hband⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : region = R := funext hU
  have htimes (e : Bool) (p : P) (hp : p ∈ R e) :
      φ p = Real.exp (-S.delta e * time p) := by
    rw [← hUR] at hp
    obtain ⟨z,hz',htz,hqz⟩ := (hread e p).mp hp
    have hval := hW.1.2.2.2 e z htz hz'
    rw [if_pos trivial] at hval
    have ht : time p = z.2.val := by
      rw [← hqz]
      exact (htEq e _).symm.trans (hreadEnd e z hz' htz)
    rw [ht,← hqz]
    exact hval
  let T₀ := fun e => -Real.log (b₀ / (B + 1)) / S.delta e
  let τ₀ := max 5 (max (T₀ false) (T₀ true))
  have hτ₀ : 5 ≤ τ₀ := le_max_left _ _
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ
  have h5 : 5 ≤ τ := hτ₀.trans hτ
  have htail : ∀ e, ∀ᵐ p : P ∂μ.restrict (R e), τ < time p → ‖βr p‖ ^ 2 ≤ b₀ ^ 2 := by
    intro e
    have hδ : 0 < S.delta e := hW.1.2.2.1 e trivial
    have hT : T₀ e ≤ τ₀ := by
      refine le_trans ?_ (le_max_right _ _)
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hop : IsOpen (R e) := by rw [← hUR]; exact hopen e
    have hopm : @MeasurableSet P (borel P) (R e) := MeasurableSpace.GenerateMeasurable.basic _ hop
    filter_upwards [ae_restrict_mem hopm, ae_restrict_of_ae hRep,
      ae_restrict_of_ae hBound] with p hp hpβ hpB
    intro ht
    have hcut := (div_lt_iff₀ hδ).mp ((hT.trans hτ).trans_lt ht)
    have hpB' : 0 < B + 1 := by positivity
    have hw : φ p ≤ b₀ / (B + 1) := by
      rw [htimes e p hp, ← Real.exp_log (div_pos hb₀ hpB')]
      apply Real.exp_le_exp.mpr
      linarith only [hcut]
    have hpφ : 0 < φ p := (hW.1.2.1 p).1
    rw [hpβ,norm_smul,Real.norm_of_nonneg hpφ.le]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (hpB.trans (le_add_of_nonneg_right zero_le_one)) hpφ.le).trans
        ((le_div_iff₀ hpB').mp hw)) 2
  refine ⟨htail,?_⟩
  intro Y zeroY DA j hj hj0 hCom H Core₁ jet₁ GradF grad reads
  intro axis center projection Candidate Slices Dp Dm y h cyl a hcand
  obtain ⟨_,hr,_,hc,hTime,hVol,hmean⟩ := hcand
  have hflat' : S.BoundaryIsFlat := by
    intro e
    rw [hs]
    exact hflat e
  obtain ⟨_,_,hSpatial⟩ :=
    OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap.the_actual_spatial_coulomb_slices_have_the_same_angular_gap
      S ell z₀ hν he ho hu hflat' (by intro e; rw [hs]; exact hcollar e) hS hWeight
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan region readTime (fun _ => True) hopen hDisj hread htEq
      (fun e => (hTimeM e).1) (fun e => ⟨p₀ e,(hp₀ e).1⟩) hstr hWeight 1 H hH
  rw [hUR] at hDisj
  have hfinite (e : Bool) : IsFiniteMeasure (baseVol e) := by
    have hb' := hband e 0
    have eq := hbox e 3 4 (by norm_num) (by norm_num)
    norm_num [Real.volume_Icc] at hb' eq
    exact ⟨lt_of_le_of_lt (eq ▸ hb') hKb⟩
  have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = volume.restrict timeSet :=
    map_comap_subtype_coe measurableSet_Ioi volume
  letI : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  let F : H →L[ℝ] Jet 1 := H.subtypeL
  let Z0 : H →L[ℝ] Lp Z 2 μ := originalJetComponent μ F (0 : Fin 2)
  have hzero (x : H) (d : Core₁) (hx : x.val = jet₁ d) :
      ∀ᵐ p : P ∂μ, Z0 x p = coef d.val.val p := by
    let J₀ := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) d.val.val 0
    have hJet : (fun p : P => originalJetComponent μ F (0 : Fin 2) x p) =ᵐ[μ] J₀ := by
      rw [originalJetComponent_value]
      change (fun q : P => x.val.ofLp (0 : Fin 2) q) =ᵐ[μ] _
      rw [hx]
      exact (show MemLp J₀ 2 μ from d.val.property.2 (0 : Fin 2)).coeFn_toLp
    filter_upwards [hJet] with q hq
    refine hq.trans ?_
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) d.val.val 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref d.val.val]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hNormCoef (p : P) (x : (Tan p) [×0]→L[ℝ] Adj p) :
      ‖CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b x‖ = ‖x 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g p b
      (CFCMetricReadout.originalMetricONB g p) x).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan p => ‖x v‖ ^ 2) (Subsingleton.elim _ _)
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (hdense h)
  intro e
  letI : IsFiniteMeasure (baseVol e) := hfinite e
  let c : Cyl e → P := fun u => (cyl e u).val
  have hcont : Continuous c := continuous_subtype_val.comp (cyl e).continuous
  have hβ := liftNullToSlices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e)
    (fun p => τ < time p → ‖βr p‖ ^ 2 ≤ b₀ ^ 2) (htail e)
  have htest (n : ℕ) : ∀ᵐ t : Time ∂timeVol, ∃ (d : Core₁) (L : ℝ),
      (∀ p : P, p.val ∉ originalCompletionCompactBody disk L → d.val.val p = 0) ∧
      ∀ᵐ x : Base e ∂baseVol e, Z0 (z n) (c (x,t)) = coef d.val.val (c (x,t)) ∧
        Dm (z n) (c (x,t)) =
          φ (c (x,t)) • grad (fun q => (φ q)⁻¹ • d.val.val q) (c (x,t)) := by
    obtain ⟨d,L,hz',hs,_⟩ := hz n
    have hi : ∀ᵐ p : P ∂μ, Z0 (z n) p = coef d.val.val p ∧
        Dm (z n) p = φ p • grad (fun q => (φ q)⁻¹ • d.val.val q) p :=
      (hzero (z n) d hz').and ((hr d (z n) hz').mono fun _ hq => hq.2)
    filter_upwards [liftNullToSlices μ (baseVol e) timeVol (R e) c hcont.measurable
      (hVol e) _ (ae_restrict_of_ae hi)] with t hdt
    exact ⟨d,L,hs,hdt⟩
  have hzs (n : ℕ) := actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Z0 (z n))
  have hgs (n : ℕ) := actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Dm (z n))
  obtain ⟨r,_,herror⟩ := twoErrorsOnOneSequence μ (baseVol e) timeVol (R e) c
    hcont.measurable (hVol e) (fun n => Z0 (z n)) (fun n => Dm (z n)) (Z0 h) (Dm h)
    ((Z0.continuous.tendsto h).comp hlim) ((Dm.continuous.tendsto h).comp hlim)
  filter_upwards [hmean e, hβ, herror, ae_all_iff.mpr htest, ae_all_iff.mpr hzs,
    ae_all_iff.mpr hgs, actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Z0 h),
    actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Dm h)]
    with t hmean' hβ' herr hread' hz' hg' hu' hv'
  intro ht
  let tm : Completion.PositiveTime := ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩
  obtain ⟨hp,Z₃,J₃,hφ,_,hField,_,hUnit,hParallel,hcore⟩ := hSpatial β DA j hj hj0 hCom e tm t.property
  let q : Base e → P := fun x => ASDGeometry.endPoint G e (x.val,tm) (hp x)
  have hq (x : Base e) : c (x,t) = q x := Subtype.ext (hc e (x,t))
  let w := Real.exp (-S.delta e * tm.val)
  have hw : 0 < w := Real.exp_pos _
  have hwc (x : Base e) : φ (c (x,t)) = w := (congrArg φ (hq x)).trans (hφ x)
  have hβt : ∀ᵐ x ∂baseVol e, ‖βr (q x)‖ ^ 2 ≤ b₀ ^ 2 := by
    filter_upwards [hβ'] with x hx
    rw [← hq]
    exact hx (ht.trans_eq (hTime e (x,t)).symm)
  let U := fun x => Z0 h (c (x,t))
  let V := fun x => Dm h (c (x,t))
  let J₀ : Base e → Z := fun x => coef j (c (x,t))
  let d := a e / (baseVol e).real Set.univ * w
  have hcenter (x : Base e) : center h a (c (x,t)) = U x - d • J₀ x := by
    have hp' : c (x,t) ∈ R e := (cyl e (x,t)).property
    have hχ : χ e (c (x,t)) = 1 := by
      dsimp only [χ]
      rw [if_pos hp']
      apply Real.smoothTransition.one_of_one_le
      have hh : height (c (x,t)).val = t.val := hTime e (x,t)
      linarith
    have off (i : Bool) (hn : c (x,t) ∉ R i) : axis i (c (x,t)) = 0 := by
      dsimp only [axis,χ]
      rw [if_neg hn,mul_zero,zero_smul]
    have onEnd : axis e (c (x,t)) = w • J₀ x := by
      dsimp only [axis]
      rw [hχ,mul_one,hwc]
    change U x - (a false / (baseVol false).real Set.univ) • axis false (c (x,t)) -
      (a true / (baseVol true).real Set.univ) • axis true (c (x,t)) = _
    dsimp only [d]
    rw [mul_smul,← onEnd]
    cases e
    · rw [off true (Set.disjoint_left.mp hDisj hp'),smul_zero,sub_zero]
    · rw [off false (Set.disjoint_left.mp hDisj.symm hp'),smul_zero,sub_zero]
  have hpair : (fun x => inner ℝ (U x - d • J₀ x) (J₀ x)) =
      fun x => w * projection (center h a) (c (x,t)) := by
    funext x
    dsimp only [projection]
    rw [hcenter,hwc,real_inner_smul_left,mul_inv_cancel_left₀ hw.ne']
  obtain ⟨_,_,him,hzm⟩ := hmean' ht
  have hi : Integrable (fun x => inner ℝ (U x - d • J₀ x) (J₀ x)) (baseVol e) := by
    rw [hpair]
    exact him.const_mul w
  have hm : (∫ x, inner ℝ (U x - d • J₀ x) (J₀ x) ∂baseVol e) = 0 := by
    rw [hpair,integral_const_mul]
    exact (congrArg (w * ·) hzm).trans (mul_zero _)
  have hs (n : ℕ) : ∃ b' : ℝ,
      Integrable (fun x => ‖Z0 (z (r n)) (c (x,t)) - b' • J₀ x‖ ^ 2) (baseVol e) ∧
      (∫ x, ‖Z0 (z (r n)) (c (x,t)) - b' • J₀ x‖ ^ 2 ∂baseVol e) ≤
        4 * C ^ 2 * (∫ x, ‖Dm (z (r n)) (c (x,t))‖ ^ 2 ∂baseVol e) := by
    obtain ⟨aₙ,L,hout,hreads⟩ := hread' (r n)
    let W : T := fun p => (φ p)⁻¹ • aₙ.val.val p
    obtain ⟨ζ,_,hBoundζ,_,hDsq,_,hDiff,_⟩ := hcore aₙ L hout
    refine rescaleOnSlice (baseVol e) (4 * C ^ 2) w hw _ J₀ (fun x => coef W (q x))
      _ (fun x => grad W (q x)) (hg' (r n)) ?_ ?_
    · filter_upwards [hreads] with x hx
      constructor
      · rw [hx.1,hq]
        change coef aₙ.val.val (q x) = w • coef W (q x)
        dsimp only [coef,W]
        rw [map_smul, show φ (q x) = w from hφ x, smul_inv_smul₀ hw.ne']
      · rw [hx.2,hwc,hq]
    · intro hGrad
      let L₃ := ASDGeometry.endKnot (K := K) e
      let D₃ := hilbertNativeAdjointConnection (𝓡 3) Z₃.val Z₃.property.1
      let frame := patchedConeFrame L₃ ν z₀
      let out : NativeField L₃ := fun y => (0, -D₃ ζ y)
      let vals := fieldCoordinates L₃ ν z₀ out
      have hcont : Continuous vals := by
        have hc := smoothNativeField_coordinates_continuous L₃ hν.ne' z₀
          (nativeConeExtendedHessian L₃ hν.ne' z₀ Z₃.val Z₃.property.1 Z₃.property.2 (ζ,0))
        rw [nativeConeExtendedHessian_gauge] at hc
        exact hc
      have hex (y : Base e) : extendedInner L₃ ν z₀ y (out y) (out y) =
          ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2 := by
        rw [extendedInner,coloredCometric_frame L₃ hν.ne']
        change ⟪(0 : HilbertSU2),0⟫_ℝ +
          (∑ i : Fin 3, ⟪-(D₃ ζ y (frame y i)),-(D₃ ζ y (frame y i))⟫_ℝ) = _
        simp only [real_inner_self_eq_norm_sq,norm_neg,norm_zero,zero_pow (Nat.succ_ne_zero _),zero_add]
      have hsums (y : Base e) : ‖vals y‖ ^ 2 = ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2 := by
        change ‖fiberCoordinates L₃ ν z₀ y (out y)‖ ^ 2 = _
        rw [fiberCoordinates_norm_sq L₃ hν.ne',hex]
      have hmem : NativeMemL2 L₃ ν z₀ out := by
        refine hGrad.of_le hcont.aestronglyMeasurable (Eventually.of_forall ?_)
        intro y
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        exact (hsums y).trans_le (hDsq y)
      have hsize' : ∀ᵐ y ∂baseVol e, (∑ i : Fin 3,
          ‖nativeMatrixOneForm L₃ Z₃.val Z₃.property.1 y (frame y i) -
            nativeMatrixOneForm L₃ (S₀.boundary e).val (S₀.boundary e).property.1 y (frame y i)‖ ^ 2) ≤ b₀ ^ 2 := by
        rw [← hs]
        filter_upwards [hβt] with y hy
        exact (hField y).trans hy
      obtain ⟨Mζ,hMζ,hmζ⟩ := hBoundζ
      have hg := removeMeasuredMean S₀ z₀ hν C hAll e ζ J₃ Z₃.val Z₃.property.1 hmem
        ⟨Mζ,hMζ,fun y _ => hmζ y⟩ hUnit hParallel b₀ hb₀.le hbC hsize'
      let m' := (∫ y, ⟪ζ y,J₃ y⟫_ℝ ∂baseVol e) / (baseVol e).real Set.univ
      change Integrable (fun y => ‖ζ y - m' • J₃ y‖ ^ 2) (baseVol e) ∧
        (∫ y, ‖ζ y - m' • J₃ y‖ ^ 2 ∂baseVol e) ≤
          4 * C ^ 2 * (∫ y, extendedInner L₃ ν z₀ y (out y) (out y) ∂baseVol e) at hg
      simp_rw [hDiff,hex] at hg
      have hI : (∫ y, ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2 ∂baseVol e) ≤
          (∫ y, ‖grad W (q y)‖ ^ 2 ∂baseVol e) := by
        have hh : Integrable (fun y => ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2) (baseVol e) := by
          simp_rw [← hsums]
          exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp hmem
        exact integral_mono hh ((memLp_two_iff_integrable_sq_norm hGrad.aestronglyMeasurable).mp hGrad) hDsq
      have hjq : J₀ = fun x => coef j (q x) := funext fun x => congrArg (coef j) (hq x)
      rw [hjq]
      exact ⟨m',hg.1,hg.2.trans (mul_le_mul_of_nonneg_left hI (by positivity))⟩
  have hj' (x : Base e) : ‖J₀ x‖ = 1 := (hNormCoef _ _).trans (hj0 _)
  have fin := oneWeakSlice (baseVol e) (4 * C ^ 2) (by positivity) U J₀ V d
    (fun n x => Z0 (z (r n)) (c (x,t))) (fun n x => Dm (z (r n)) (c (x,t)))
    hu' hv' (fun n => hz' (r n)) (fun n => hg' (r n)) hj' hi hm hs herr
  change Integrable (fun x => ‖center h a (c (x,t))‖^2) (baseVol e) ∧
    Integrable (fun x => ‖V x‖^2) (baseVol e) ∧
    (∫ x, ‖center h a (c (x,t))‖^2 ∂baseVol e) ≤
      4 * C ^ 2 * (∫ x, ‖V x‖^2 ∂baseVol e)
  simp_rw [hcenter]
  exact ⟨fin.1,(memLp_two_iff_integrable_sq_norm hv'.aestronglyMeasurable).mp hv',fin.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryGapIsFixedBeforeBothActualWeights

end

attribute [local instance high] actualPreweightBorel
