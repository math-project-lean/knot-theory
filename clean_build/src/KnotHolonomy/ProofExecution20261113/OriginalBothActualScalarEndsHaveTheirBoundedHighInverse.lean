import KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarHasItsBothActualHighCartanColumns
import KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution
import KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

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

local instance (priority := high) actualHighScalarInverseBorel140
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsHaveTheirBoundedHighInverse
universe u

private theorem actualForwardAndLift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  S.GeometryConditions → 0 < ν →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  ∀ (Xs : (n : ℕ) → Submodule ℝ (Jet n)), (∀ n, (Xs n : Set (Jet n)) = Native n) →
  let X := Xs 2;
  let Y := Xs 0;
  ∀ (hk : 2 ≤ k) (loX : Xs k →L[ℝ] X) (loY : Xs h →L[ℝ] Y),
    (∀ (v : Xs k) (i : Fin 3),
       (loX v).val.ofLp i = v.val.ofLp (Fin.castLE (Nat.succ_le_succ hk) i)) →
    (∀ f : Xs h, (loY f).val.ofLp 0 = f.val.ofLp 0) →
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (fun q =>
        ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad Adj a).symmL ℝ q)) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fun q =>
        ((trivializationAt ad Adj a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad Adj q).symmL ℝ q)) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fun q =>
        ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan a).symmL ℝ q)) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fun q =>
        ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ Lk : Xs k →L[ℝ] Xs h, loY.comp Lk = L.comp loX ∧
    (∀ (u : CoreAll k) (x : Xs k), x.val = jetAll k u →
      ∀ᵐ q : P ∂μ, (Lk x).val.ofLp 0 q = (φ q)⁻¹ • coef (Δ (fun p => φ p • u.val.val p)) q) ∧
    ∀ x f, L x = loY f → ∃! v : Xs k, loX v = x := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref b ad hGeom hν Adj Tan AdjMap TanMap μ Z endMap
  intro T coef φ Core coreJet Native Jet hRegular k h CoreAll jetAll Xs hXs X Y
  intro hk loX loY hLoX hLoY hFrames zeroY β A DA aH hAW Δ L hL
  letI : BorelSpace P := ⟨rfl⟩
  let s := S.order
  let red : Bool → Prop := fun _ => True
  let cyl := UnitS3 × Completion.PositiveTime
  let XA := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 1 s
  have hXA : (XA : Set (ASDDomains.JetSpace μ 1 s)) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 1 s
  have hfull :=
    OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift.the_same_two_reducible_ends_and_body_give_the_actual_full_high_scalar_lift
      S hGeom hν hRegular hFrames XA hXA Xs hXs β DA aH hAW L hL
  refine Exists.elim hfull ?_
  intro lower hLower
  have hSame : lower = loX := (hLower.2.2.2.1 loX (fun v => hLoX v 0)).symm
  have hrecover (x : X) (f : Xs h) (hx : L x = loY f) : ∃! v : Xs k, loX v = x := by
    rw [← hSame]
    exact hLower.2.2.2.2 x f (by rw [hx,hLoY])
  have href :=
    OriginalBothActualScalarEndsLiftTheirSameLowSolution.the_same_low_solution_has_both_actual_high_end_weighted_pieces
      S hGeom hν hRegular hFrames XA hXA Xs hXs β DA aH hAW L hL
  refine Exists.elim href ?_
  intro Nref hRef₁
  refine Exists.elim hRef₁ ?_
  intro Kc hRef₂
  have hNrefCore := hRef₂.2.2.1
  have hNativeDiff := hRef₂.2.2.2.1
  have hAdj (a : P) := (hFrames a).1
  have hTan (a : P) := (hFrames a).2.2.2
  have hOpenW0 :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom
  refine Exists.elim hOpenW0 ?_
  intro region hOpenW1
  refine Exists.elim hOpenW1 ?_
  intro r hOpenW2
  refine Exists.elim hOpenW2 ?_
  intro p₀ hOpenW3
  have hd := hOpenW3.2.1
  have hOpen := hOpenW3.2.2.1
  have hRegion := hOpenW3.2.2.2.1
  have hHeight := hOpenW3.2.2.2.2.1
  have hm := hOpenW3.2.2.2.2.2.1
  have hTime := hOpenW3.2.2.2.2.2.2.1
  have hp := hOpenW3.2.2.2.2.2.2.2.1
  let q₀ := ASDGeometry.endPoint G false (p₀ false) (hp false).1
  let V := Model 4
  let em := endMap
  let off := fun e (z : cyl) => endMap e z ∉ Set.range (Completion.surfaceMap disk)
  have hReadCont (e : Bool) := (hm e).1
  have hNonempty (e : Bool) : ∃ z : cyl, off e z := ⟨p₀ e,(hp e).1⟩
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hRefSmooth : CovariantSobolev.SmoothTensor ad β :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref β DA
  let readTime := r
  have hShells :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hGeom).1
  let Tensor := ASDAdjoint.CovariantTensor E
  let JetP := fun p n : ℕ => ASDDomains.JetSpace μ p n
  let NativeP := fun p n : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n
  let CoreP := fun p n : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p n
  let jet := fun (p n : ℕ) (a : CoreP p n) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p n a
  let scalar := fun (u : T) (q : P) => S.weight q • u q
  let Δref := scalarNativeDeltaCore E J g Aref Dref
  have hs : 4 ≤ s := hGeom.order_admissible
  have hs₁ : 1 ≤ s := by omega
  let invW (q : P) := (S.weight q)⁻¹
  have hProp : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E S.atlas red S.delta S.weight := hRegular
  have hRes : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) red S.delta S.weight := hProp.1
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hRes.1
  have hwPos (q : P) : 0 < S.weight q := (hRes.2.1 q).1
  have hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ invW :=
    hw.inv₀ (fun q => (hwPos q).ne')
  let α (a : Tensor 1) : Tensor 1 := fun q => S.weight q • a q
  let aNorm : Tensor 1 := fun q => invW q • β q
  have haNorm : CovariantSobolev.SmoothTensor ad aNorm :=
    original_smooth_scalar_mul_tensor E J invW hwi 1 β hRefSmooth
  have hαNorm : α aNorm = β := by
    funext q
    change S.weight q • ((S.weight q)⁻¹ • β q) = β q
    calc
      _ = (S.weight q * (S.weight q)⁻¹) • β q := smul_smul _ _ _
      _ = _ := by rw [mul_inv_cancel₀ (hwPos q).ne', one_smul]
  have hConnNorm : ASDAdjoint.addToConnection E Aref (α aNorm) = A :=
    congrArg (ASDAdjoint.addToConnection E Aref) hαNorm
  let DNorm : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref (α aNorm)) := hConnNorm.symm ▸ DA
  have hRetarget (A A' : E.NativeConnection) (e : A = A')
      (D : ASDAdjoint.NativeAdjointConnection E J A') (f : Tensor 0) :
      scalarNativeDeltaCore E J g A (e.symm ▸ D) f = scalarNativeDeltaCore E J g A' D f := by
    cases e
    rfl
  have hΔNorm (f : Tensor 0) :
      scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (α aNorm)) DNorm f =
        Δ f :=
    hRetarget _ A hConnNorm DA f
  let coeffP (p : ℕ) (T : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  let zRead (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (p := p) (V := Adj) ad g q b
  have hTensorCoeff (p : ℕ) (T : Tensor p) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = zRead p q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [CovariantWeakSobolev.weightedTensor,zRead,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have hZeroCoeff (p : ℕ) (T : Tensor p) (q : P) : coeffP p T 0 q = zRead p q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (T q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change T q (fun l => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 l)) q) =
      T q (fun l => CovariantSobolev.metricFrame g q (i.1 l))
    exact congrArg (T q) (funext fun l => FiberBundle.extend_apply_self _ _)
  let aNative : XA := ⟨aH.val, (Set.ext_iff.mp hXA aH.val).2 aH.property⟩
  have hA0 : (fun q : P => aNative.val.ofLp 0 q) =ᵐ[μ] coeffP 1 aNorm 0 := by
    have hRead := hAW
    change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) β q)
        =ᵐ[μ] (fun q => S.weight q • aH.val.ofLp 0 q) at hRead
    filter_upwards [hRead] with q hq
    rw [hTensorCoeff] at hq
    rw [hZeroCoeff]
    change (aH.val.ofLp 0) q = zRead 1 q (invW q • β q)
    rw [map_smul,hq,smul_smul]
    change _ = ((S.weight q)⁻¹ * S.weight q) • (aH.val.ofLp 0) q
    rw [inv_mul_cancel₀ (hwPos q).ne',one_smul]
  have hA01 :
      ∀ i : Fin 2, let slot : Fin (s+1) := ⟨i.val,by omega⟩;
        (fun q : P => aNative.val.ofLp slot q) =ᵐ[μ] coeffP 1 aNorm i.val :=
    OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet.the_same_smooth_representative_identifies_the_original_first_covariant_jet_in_the_completion
      S hGeom 1 s hs₁ XA hXA aNative aNorm haNorm hA0
  let coeff := coeffP 0
  have hRestr := OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
    S hGeom Xs hXs
  obtain ⟨restrict, hRestrSlot, hRestrInj, _, _, _, hRestrCore, _⟩ := hRestr
  have same_zero_output (y z : Y) (hz : y.val.ofLp 0 = z.val.ofLp 0) : y = z := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hz
  have same_loX (x : Xs k) : loX x = restrict 2 k hk x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    exact (hLoX x i).trans (hRestrSlot 2 k hk x i).symm
  have downCore (u : CoreP 0 k) (x : Xs k) (hx : x.val = jet 0 k u) :
      ∃ v : CoreP 0 2, v.val.val = u.val.val ∧ (loX x).val = jet 0 2 v := by
    obtain ⟨v,hVal,hJet⟩ := hRestrCore 2 k hk u x hx
    exact ⟨v,hVal,(congrArg Subtype.val (same_loX x)).trans hJet⟩
  have refParent :=
    OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction.the_same_original_weight_conjugated_reference_laplacian_extends_to_every_higher_native_domain
      S hGeom hTan red hRegular region hOpen hRegion Xs hXs Nref hNrefCore
  obtain ⟨_D,N,_,_,hNDown⟩ := refParent
  have hkh : k = h+2 := by
    have hso : 4 ≤ S.order := hs
    dsimp only [k,h]
    omega
  have refBlock (n : ℕ) (hn : n = h+2) (hl : 2 ≤ n) (down : Xs n →L[ℝ] Xs 2)
      (hd : ∀ (x : Xs n) (i : Fin 3), (down x).val.ofLp i =
        x.val.ofLp (Fin.castLE (Nat.succ_le_succ hl) i)) :
      ∃ R : Xs n →L[ℝ] Xs h, loY.comp R = Nref.comp down := by
    subst n
    exact ⟨N h, hNDown h down loY hd hLoY⟩
  obtain ⟨Nhigh,hNhigh⟩ := refBlock k hkh hk loX hLoX
  let Good : Set (Xs k) :=
    {x | ∃ (u : CoreP 0 k) (H : ℝ),
      x.val = jet 0 k u ∧
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk H → u.val.val q = 0) ∧
      CovariantSobolev.SmoothTensor ad (scalar u.val.val) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (scalar u.val.val) ∧
      ∀ j : ℕ, MemLp (coeff (scalar u.val.val) j) ∞ μ}
  have hGood : Dense Good :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hGeom hAdj hTan region readTime red hOpen hd hRegion hHeight hReadCont hNonempty
      hShells hRegular k (Xs k) (hXs k)
  let incA (ac : CoreP 1 s) : XA := ⟨jet 1 s ac, by
    change jet 1 s ac ∈ (XA : Set (JetP 1 s))
    rw [hXA]
    exact subset_closure (mem_range_self ac)⟩
  have hDenseA : DenseRange incA := by
    intro a
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ha : a.val ∈ closure (Set.range (jet 1 s)) := by
      change a.val ∈ NativeP 1 s
      exact (Set.ext_iff.mp hXA a.val).1 a.property
    obtain ⟨z,⟨ac,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp ha ε hε
    exact ⟨incA ac,mem_range_self _,hz⟩
  let pertParent :=
    OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction.the_actual_weight_conjugated_native_connection_difference_has_the_same_closed_higher_action
      S hGeom hTan red hRegular region hOpen hRegion q₀ XA (Xs k) (Xs h) hXA (hXs k) (hXs h)
  obtain ⟨_CP,P₁,P₂,_,_,hPCore⟩ := pertParent
  let Pert := P₁ aNative + P₂ aNative aNative
  have smooth_α (a : Tensor 1) (ha : CovariantSobolev.SmoothTensor ad a) :
      CovariantSobolev.SmoothTensor ad (α a) :=
    original_smooth_scalar_mul_tensor E J S.weight hw 1 a ha
  have same_core_tensor (a b : CoreP 0 h) (hVal : a.val.val = b.val.val) : a = b :=
    Subtype.ext (Subtype.ext hVal)
  have pert_on_good (x : Xs k) (hx : x ∈ Good) :
      loY (Pert x) = L (loX x) - Nref (loX x) := by
    obtain ⟨u,_H,hu,_,huSmooth,huOrb,huInf⟩ := hx
    let v : Tensor 0 := scalar u.val.val
    have fixedParent :=
      OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn.the_literal_bounded_cartan_argument_gives_the_higher_native_connection_difference_column
        S hGeom hTan red hRegular region hOpen hRegion hs
        v huSmooth huOrb huInf q₀ XA (Xs h) hXA (hXs h)
    obtain ⟨_CQ,Q₁,Q₂,_,_,hQCore,hQZero⟩ := fixedParent
    let lhs (a : XA) := P₁ a x + P₂ a a x
    let rhs (a : XA) := Q₁ a + Q₂ a a
    have hLhs : Continuous lhs := by
      letI : SeminormedAddCommGroup (Xs k →L[ℝ] Xs h) :=
        ContinuousLinearMap.toSeminormedAddCommGroup
      letI : NormedSpace ℝ (Xs k →L[ℝ] Xs h) := ContinuousLinearMap.toNormedSpace
      exact (P₁.continuous.clm_apply continuous_const).add
        ((P₂.continuous.clm_apply continuous_id).clm_apply continuous_const)
    have hRhs : Continuous rhs := Q₁.continuous.add (Q₂.continuous.clm_apply continuous_id)
    have hAgree (ac : CoreP 1 s) : lhs (incA ac) = rhs (incA ac) := by
      have hActual :=
        OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
          S (α ac.val.val) (smooth_α ac.val.val ac.val.property.1)
      obtain ⟨_,_,⟨Dₐ⟩⟩ := hActual
      obtain ⟨f,hf,hfJet⟩ := hPCore ac u (incA ac) x rfl hu Dₐ
      obtain ⟨p,hp,hpJet⟩ := hQCore ac (incA ac) rfl Dₐ
      have hfp : f = p := same_core_tensor f p (hf.trans hp.symm)
      apply Subtype.ext
      exact hfJet.trans ((congrArg (jet 0 h) hfp).trans hpJet.symm)
    have hDenseEq : lhs aNative = rhs aNative := by
      have hall : Set.range incA ⊆ {a | lhs a = rhs a} := by
        rintro _ ⟨ac,rfl⟩
        exact hAgree ac
      exact closure_minimal hall (isClosed_eq hLhs hRhs) (hDenseA aNative)
    have hRough := hQZero model aNative aNorm haNorm hA01 DNorm
    change (fun q : P => (rhs aNative).val.ofLp 0 q) =ᵐ[μ]
      coeff (fun q : P => invW q •
        (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (α aNorm)) DNorm v q -
          Δref v q)) 0 at hRough
    have hHighRead : (fun q : P => (Pert x).val.ofLp 0 q) =ᵐ[μ]
        coeff (fun q : P => invW q • (Δ v q - Δref v q)) 0 := by
      change (fun q : P => (lhs aNative).val.ofLp 0 q) =ᵐ[μ] _
      rw [hDenseEq]
      simpa only [hΔNorm] using hRough
    obtain ⟨u₂,hu₂,hu₂Jet⟩ := downCore u x hu
    have hLow := hNativeDiff u₂ (loX x) hu₂Jet
    change (fun q : P => ((L-Nref) (loX x)).val.ofLp 0 q) =ᵐ[μ]
      coef (fun q : P => invW q • (Δ (scalar u₂.val.val) q - Δref (scalar u₂.val.val) q)) at hLow
    rw [hu₂] at hLow
    apply same_zero_output
    rw [hLoY]
    apply Lp.ext
    refine hHighRead.trans (Filter.EventuallyEq.trans ?_ hLow.symm)
    exact Filter.Eventually.of_forall (hZeroCoeff 0 (fun q : P => invW q • (Δ v q - Δref v q)))
  have hPertDown (x : Xs k) : loY (Pert x) = L (loX x) - Nref (loX x) :=
    closure_minimal (show Good ⊆ {x | loY (Pert x) = L (loX x) - Nref (loX x)} from
      fun _ hx => pert_on_good _ hx)
      (isClosed_eq (loY.continuous.comp Pert.continuous)
        ((L.continuous.comp loX.continuous).sub (Nref.continuous.comp loX.continuous))) (hGood x)
  let Lk := Nhigh + Pert
  have hLk (x : Xs k) : loY (Lk x) = L (loX x) := by
    have hN : loY (Nhigh x) = Nref (loX x) := DFunLike.congr_fun hNhigh x
    change loY (Nhigh x + Pert x) = _
    rw [map_add,hN,hPertDown]
    exact (add_comm (Nref (loX x)) (L (loX x) - Nref (loX x))).trans (sub_add_cancel _ _)
  refine ⟨Lk,?_,?_,hrecover⟩
  · apply ContinuousLinearMap.ext
    exact hLk
  intro u x hx
  obtain ⟨v,hv,hj⟩ := downCore u x hx
  have h0 := hL v (loX x) hj
  change (fun q : P => (L (loX x)).val.ofLp 0 q) =ᵐ[μ]
    (fun q => (φ q)⁻¹ • coef (Δ (fun p => φ p • v.val.val p)) q) at h0
  rw [hv,← hLk,hLoY] at h0
  exact h0

private theorem exactHighInverse
    {X Y U V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (L : X →L[ℝ] Y) (col : Bool → ℝ →L[ℝ] Y) (yJ : Y) (x₀ : X)
    (e : (X × ℝ) ≃L[ℝ] ↥((ℝ ∙ yJ)ᗮ))
    (loX : U →L[ℝ] X) (loY : V →L[ℝ] Y)
    (Lk : U →L[ℝ] V) (d : Bool → V) (xₖ : U) (fJ : V)
    (hne : yJ ≠ 0)
    (hiff : ∀ (x : X) (s t : ℝ), L x + col false s + col true t = 0 ↔ s = t ∧ x = s • x₀)
    (hsol : ∀ y : Y, (∃ (x : X) (s t : ℝ), L x + col false s + col true t = y) ↔
        inner ℝ yJ y = 0)
    (he : ∀ z : X × ℝ, (e z).val = L z.1 + col true z.2)
    (hXinj : Function.Injective loX) (hYinj : Function.Injective loY)
    (hLk : loY.comp Lk = L.comp loX) (hd : ∀ ε, loY (d ε) = col ε 1)
    (hxₖ : loX xₖ = x₀) (hfJ : loY fJ = yJ)
    (hlift : ∀ x f, L x = loY f → ∃! v : U, loX v = x)
    (hfix : ∀ (f : V) (hf : inner ℝ yJ (loY f) = 0),
        let z := e.symm ⟨loY f,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hf⟩
        loY (f - z.2 • d true) = L z.1 ∧
        (∀ Z : U, loX Z = z.1 →
         let r := -(inner ℝ xₖ Z + z.2) / (‖xₖ‖^2 + 2)
         ∀ (v : U) (s t : ℝ),
           (L (loX v) + col false s + col true t = loY f ∧ inner ℝ xₖ v + s + t = 0) ↔
            v = Z + r • xₖ ∧ s = r ∧ t = z.2 + r)) :
  let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY;
  Λ fJ = ‖yJ‖ ^ 2 ∧ 0 < Λ fJ ∧
  (∃ ι : ℝ →L[ℝ] V, (∀ t, ι t = (t / ‖yJ‖ ^ 2) • fJ) ∧ ∀ t, Λ (ι t) = t) ∧
  (∀ (x : U) (s t : ℝ), Lk x + s • d false + t • d true = 0 ↔ s = t ∧ x = s • xₖ) ∧
  (∀ f : V, (∃ (x : U) (s t : ℝ), Lk x + s • d false + t • d true = f) ↔ Λ f = 0) ∧
  ∃ Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker,
    (∀ z : U × ℝ, (Ehigh z).val = Lk z.1 + z.2 • d true) ∧
    (∀ z : U × ℝ, loY (Ehigh z).val = (e (loX z.1,z.2)).val) ∧
    (∃ B : ℝ, 0 < B ∧ (∀ z, ‖Ehigh z‖ ≤ B * ‖z‖) ∧ (∀ f, ‖Ehigh.symm f‖ ≤ B * ‖f‖)) ∧
    (∀ f : ↥Λ.ker,
      let z := Ehigh.symm f
      let r := -(inner ℝ xₖ z.1 + z.2) / (‖xₖ‖^2 + 2)
      ∀ (v : U) (s t : ℝ),
        (Lk v + s • d false + t • d true = f.val ∧ inner ℝ xₖ v + s + t = 0) ↔
          v = z.1 + r • xₖ ∧ s = r ∧ t = z.2 + r) := by
  classical
  intro Λ
  have hvalue : Λ fJ = ‖yJ‖ ^ 2 := by
    change inner ℝ yJ (loY fJ) = _
    rw [hfJ,real_inner_self_eq_norm_sq]
  have hjpos : 0 < ‖yJ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) _
  let ι : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight ((‖yJ‖ ^ 2)⁻¹ • fJ)
  have hι (t : ℝ) : ι t = (t / ‖yJ‖ ^ 2) • fJ := by
    change t • ((‖yJ‖ ^ 2)⁻¹ • fJ) = _
    rw [smul_smul,div_eq_mul_inv]
  have hιΛ (t : ℝ) : Λ (ι t) = t := by
    rw [hι,map_smul,hvalue, smul_eq_mul,div_mul_cancel₀ _ hjpos.ne']
  have hscale (ε : Bool) (t : ℝ) : loY (t • d ε) = col ε t := by
    rw [map_smul,hd,← map_smul,smul_eq_mul,mul_one]
  have hLdown (x : U) : loY (Lk x) = L (loX x) :=
    DFunLike.congr_fun hLk x
  have hdown (x : U) (s t : ℝ) :
      loY (Lk x + s • d false + t • d true) = L (loX x) + col false s + col true t := by
    rw [map_add,map_add,hLdown,hscale,hscale]
  have hker (x : U) (s t : ℝ) :
      Lk x + s • d false + t • d true = 0 ↔ s = t ∧ x = s • xₖ := by
    rw [← hYinj.eq_iff,map_zero,hdown,hiff]
    have hrep : loX x = s • x₀ ↔ x = s • xₖ := by
      rw [← hxₖ,← map_smul,hXinj.eq_iff]
    rw [hrep]
  let B : U × ℝ →L[ℝ] V := Lk.comp (ContinuousLinearMap.fst ℝ U ℝ) +
    (ContinuousLinearMap.snd ℝ U ℝ).smulRight (d true)
  have hcomm (z : U × ℝ) : loY (B z) = (e (loX z.1,z.2)).val := by
    change loY (Lk z.1 + z.2 • d true) = _
    rw [he,map_add,hLdown,hscale]
  have hB (z : U × ℝ) : B z ∈ Λ.ker := by
    change inner ℝ yJ (loY (B z)) = 0
    rw [hcomm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e _).property
  let F : U × ℝ →L[ℝ] ↥Λ.ker := B.codRestrict Λ.ker hB
  have hi : Function.Injective F := by
    intro z z' hz
    have hh : loY (B z) = loY (B z') := congrArg loY (congrArg Subtype.val hz)
    rw [hcomm,hcomm] at hh
    have hp : (loX z.1,z.2) = (loX z'.1,z'.2) := e.injective (Subtype.ext hh)
    have hsnd := congrArg (fun w : X × ℝ => w.2) hp
    exact Prod.ext (hXinj (congrArg Prod.fst hp)) hsnd
  have hs : Function.Surjective F := by
    intro f
    have hf : inner ℝ yJ (loY f.val) = 0 := f.property
    let f₀ : ↥((ℝ ∙ yJ)ᗮ) := ⟨loY f.val,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hf⟩
    let z := e.symm f₀
    have hz : loY (f.val - z.2 • d true) = L z.1 := (hfix f.val hf).1
    obtain ⟨v,hv,_⟩ := hlift z.1 (f.val - z.2 • d true) hz.symm
    refine ⟨(v,z.2),Subtype.ext (hYinj ?_)⟩
    change loY (B (v,z.2)) = loY f.val
    rw [hcomm]
    change (e (loX v,z.2)).val = f₀.val
    rw [hv]
    exact congrArg Subtype.val (e.apply_symm_apply f₀)
  letI : CompleteSpace ↥Λ.ker := Λ.isClosed_ker.completeSpace_coe
  let Ehigh := ContinuousLinearEquiv.ofBijective F
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hread (z : U × ℝ) : (Ehigh z).val = Lk z.1 + z.2 • d true := rfl
  have hsolve (f : V) : (∃ (x : U) (s t : ℝ), Lk x + s • d false + t • d true = f) ↔ Λ f = 0 := by
    constructor
    · rintro ⟨x,s,t,hxt⟩
      exact (hsol (loY f)).mp ⟨loX x,s,t,(hdown x s t).symm.trans (congrArg loY hxt)⟩
    · intro hf
      let v : ↥Λ.ker := ⟨f,hf⟩
      let z := Ehigh.symm v
      refine ⟨z.1,0,z.2,?_⟩
      rw [zero_smul,add_zero,← hread z]
      exact congrArg Subtype.val (Ehigh.apply_symm_apply v)
  refine ⟨hvalue,by rw [hvalue]; exact hjpos,⟨ι,hι,hιΛ⟩,hker,hsolve,Ehigh,hread,hcomm,?_,?_⟩
  · refine ⟨‖Ehigh.toContinuousLinearMap‖ + ‖Ehigh.symm.toContinuousLinearMap‖ + 1,by positivity,?_,?_⟩
    · intro z
      exact (Ehigh.toContinuousLinearMap.le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg Ehigh.symm.toContinuousLinearMap]) (norm_nonneg z))
    · intro f
      exact (Ehigh.symm.toContinuousLinearMap.le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg Ehigh.toContinuousLinearMap]) (norm_nonneg f))
  · intro f z r v s t
    have hf : inner ℝ yJ (loY f.val) = 0 := f.property
    let f₀ : ↥((ℝ ∙ yJ)ᗮ) := ⟨loY f.val,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hf⟩
    have hl : (loX z.1,z.2) = e.symm f₀ := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      exact (hcomm z).symm.trans (congrArg loY (congrArg Subtype.val (Ehigh.apply_symm_apply f)))
    have hz₁ : loX z.1 = (e.symm f₀).1 := congrArg Prod.fst hl
    have hz₂ : z.2 = (e.symm f₀).2 := congrArg Prod.snd hl
    have hor := (hfix f.val hf).2 z.1 hz₁ v s t
    have ha : Lk v + s • d false + t • d true = f.val ↔
        L (loX v) + col false s + col true t = loY f.val := by
      rw [← hdown,hYinj.eq_iff]
    dsimp only [r]
    rw [ha,hz₂]
    exact hor

theorem the_same_high_scalar_operator_has_the_actual_weighted_defect_and_bounded_reduced_inverse :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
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
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  ∀ (Xs : (n : ℕ) → Submodule ℝ (Jet n)), (∀ n, (Xs n : Set (Jet n)) = Native n) →
  let X := Xs 2;
  let Y := Xs 0;
  ∃ (hk : 2 ≤ k) (loX : Xs k →L[ℝ] X) (loY : Xs h →L[ℝ] Y),
    (∀ (v : Xs k) (i : Fin 3),
       (loX v).val.ofLp i = v.val.ofLp (Fin.castLE (Nat.succ_le_succ hk) i)) ∧
    Function.Injective loX ∧ (∀ f : Xs h, (loY f).val.ofLp 0 = f.val.ofLp 0) ∧
    Function.Injective loY ∧
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (fun q =>
        ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad Adj a).symmL ℝ q)) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fun q =>
        ((trivializationAt ad Adj a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad Adj q).symmL ℝ q)) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fun q =>
        ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan a).symmL ℝ q)) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fun q =>
        ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) ∧
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ (col : Bool → ℝ →L[ℝ] Y) (yJ : Y),
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) ∧
    (∀ᵐ p : P ∂μ, zeroY yJ p = φ p • coef j p) ∧
    ‖yJ‖ ^ 2 = (∫ p : P, φ p ^ 2 ∂μ) ∧ yJ ≠ 0 ∧
    (L.rangeᗮ ⊓ (ℝ ∙ col false 1)ᗮ ⊓ (ℝ ∙ col true 1)ᗮ = ℝ ∙ yJ) ∧
    L.ker = ⊥ ∧ IsClosed (L.range : Set Y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖^2 ≤ ‖L x‖^2) ∧
    (∀ y : Y, (∃ (x : X) (s t : ℝ), L x + col false s + col true t = y) ↔
        inner ℝ yJ y = 0) ∧
    (∀ y : Y, (∃! z : X × ℝ, L z.1 + col true z.2 = y) ↔ inner ℝ yJ y = 0) ∧
    (L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1) = (ℝ ∙ yJ)ᗮ) ∧
    IsClosed ((L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1) : Submodule ℝ Y) : Set Y) ∧
    Module.finrank ℝ (L.rangeᗮ) = 2 ∧
    Module.finrank ℝ ((L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1))ᗮ) = 1 ∧
  ∃ (c : Core) (x₀ : X),
    c.val.val = (fun q => (φ q)⁻¹ • ((1 - χ false q - χ true q) • j q)) ∧
    (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → c.val.val q = 0) ∧
    x₀.val = coreJet c ∧
    (∀ (x : X) (s t : ℝ), L x + col false s + col true t = 0 ↔ s = t ∧ x = s • x₀) ∧
    ∃ e : (X × ℝ) ≃L[ℝ] ↥((ℝ ∙ yJ)ᗮ),
      (∀ z : X × ℝ, (e z).val = L z.1 + col true z.2) ∧
      (∀ f : ↥((ℝ ∙ yJ)ᗮ), L (e.symm f).1 + col true (e.symm f).2 = f.val) ∧
      (∃ B : ℝ, 0 < B ∧ (∀ z, ‖e z‖ ≤ B * ‖z‖) ∧ (∀ f, ‖e.symm f‖ ≤ B * ‖f‖)) ∧
      (∀ f : ↥((ℝ ∙ yJ)ᗮ),
        let z := e.symm f
        let r := -(inner ℝ x₀ z.1 + z.2) / (‖x₀‖^2 + 2)
        ∀ (x : X) (s t : ℝ),
          (L x + col false s + col true t = f.val ∧ inner ℝ x₀ x + s + t = 0) ↔
            x = z.1 + r • x₀ ∧ s = r ∧ t = z.2 + r) ∧
  ∃ (cₖ : CoreAll k) (dCore : Bool → CoreAll h) (xₖ : Xs k) (d : Bool → Xs h),
      cₖ.val.val = c.val.val ∧ xₖ.val = jetAll k cₖ ∧ loX xₖ = x₀ ∧
      (∀ p : P, p.val ∉ originalCompletionCompactBody disk 4 → cₖ.val.val p = 0) ∧
      (∀ e, (dCore e).val.val = (fun p => (φ p)⁻¹ • Δ (fun q => χ e q • j q) p) ∧
        (d e).val = jetAll h (dCore e) ∧ loY (d e) = col e 1 ∧
        ∀ q : P, q ∉ {p : P | p ∈ R e ∧ height p.val ∈ Set.Icc (2:ℝ) 3} →
          (dCore e).val.val q = 0) ∧
  ∃ (fJ : Xs h) (Lk : Xs k →L[ℝ] Xs h), fJ.val = jetAll h c₀ ∧ loY fJ = yJ ∧
    loY.comp Lk = L.comp loX ∧
    (∀ (u : CoreAll k) (x : Xs k), x.val = jetAll k u →
      ∀ᵐ q : P ∂μ, (Lk x).val.ofLp 0 q = (φ q)⁻¹ • coef (Δ (fun p => φ p • u.val.val p)) q) ∧
  let U := Xs k;
  let V := Xs h;
  let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY;
  Λ fJ = ‖yJ‖ ^ 2 ∧ 0 < Λ fJ ∧
  (∃ ι : ℝ →L[ℝ] V, (∀ t, ι t = (t / ‖yJ‖ ^ 2) • fJ) ∧ ∀ t, Λ (ι t) = t) ∧
  (∀ (x : U) (s t : ℝ), Lk x + s • d false + t • d true = 0 ↔ s = t ∧ x = s • xₖ) ∧
  (∀ f : V, (∃ (x : U) (s t : ℝ), Lk x + s • d false + t • d true = f) ↔ Λ f = 0) ∧
  ∃ Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker,
    (∀ z : U × ℝ, (Ehigh z).val = Lk z.1 + z.2 • d true) ∧
    (∀ z : U × ℝ, loY (Ehigh z).val = (e (loX z.1,z.2)).val) ∧
    (∃ B : ℝ, 0 < B ∧ (∀ z, ‖Ehigh z‖ ≤ B * ‖z‖) ∧ (∀ f, ‖Ehigh.symm f‖ ≤ B * ‖f‖)) ∧
    (∀ f : ↥Λ.ker,
      let z := Ehigh.symm f
      let r := -(inner ℝ xₖ z.1 + z.2) / (‖xₖ‖^2 + 2)
      ∀ (v : U) (s t : ℝ),
        (Lk v + s • d false + t • d true = f.val ∧ inner ℝ xₖ v + s + t = 0) ↔
          v = z.1 + r • xₖ ∧ s = r ∧ t = z.2 + r) := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalExtendedScalarHasItsBothActualHighCartanColumns.the_same_actual_cartan_columns_and_compact_axis_lift_to_their_original_high_orders
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  refine ⟨C,M,hBoth.1,hBoth.2.1,?_⟩
  intro S hs hgap hsmall G P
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
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight k h CoreAll jetAll Xs hXs X Y
  have hh := hBoth.2.2 S hs hgap hsmall hS hAdj hTan hWeight Xs hXs
  refine Exists.elim hh ?_
  intro hk hh'
  refine Exists.elim hh' ?_
  intro loX hh''
  refine Exists.elim hh'' ?_
  intro loY hdown
  have hYread := hdown.2.2.1
  refine ⟨hk,loX,loY,hdown.1,hdown.2.1,hYread,hdown.2.2.2.1,hdown.2.2.2.2.1,?_⟩
  intro zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL
  refine Exists.elim (hdown.2.2.2.2.2 β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL) ?_
  intro col hcols
  refine Exists.elim hcols ?_
  intro yJ hupp
  refine ⟨col,yJ,?_⟩
  refine ⟨hupp.1,?_⟩
  have htop1 := hupp.2
  refine ⟨htop1.1,?_⟩
  have htop2 := htop1.2
  refine ⟨htop2.1,?_⟩
  have htop3 := htop2.2
  refine ⟨htop3.1,?_⟩
  have htop4 := htop3.2
  refine ⟨htop4.1,?_⟩
  have htop5 := htop4.2
  refine ⟨htop5.1,?_⟩
  have htop6 := htop5.2
  refine ⟨htop6.1,?_⟩
  have htop7 := htop6.2
  refine ⟨htop7.1,?_⟩
  have htop8 := htop7.2
  refine ⟨htop8.1,?_⟩
  have htop9 := htop8.2
  refine ⟨htop9.1,?_⟩
  have htop10 := htop9.2
  refine ⟨htop10.1,?_⟩
  have htop11 := htop10.2
  refine ⟨htop11.1,?_⟩
  have htop12 := htop11.2
  refine ⟨htop12.1,?_⟩
  have htop13 := htop12.2
  refine ⟨htop13.1,?_⟩
  have htop14 := htop13.2
  refine Exists.elim htop14 ?_
  intro c hxc
  refine Exists.elim hxc ?_
  intro x₀ hxc₀
  refine ⟨c,x₀,hxc₀.1,hxc₀.2.1,hxc₀.2.2.1,hxc₀.2.2.2.1,?_⟩
  refine Exists.elim hxc₀.2.2.2.2 ?_
  intro e hep
  refine ⟨e,hep.1,hep.2.1,hep.2.2.1,hep.2.2.2.1,?_⟩
  refine Exists.elim hep.2.2.2.2 ?_
  intro cₖ h₁
  refine Exists.elim h₁ ?_
  intro dCore h₂
  refine Exists.elim h₂ ?_
  intro xₖ h₃
  refine Exists.elim h₃ ?_
  intro d hp
  refine ⟨cₖ,dCore,xₖ,d,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,?_⟩
  refine Exists.elim (actualForwardAndLift S hS (by exact_mod_cast hν) hWeight Xs hXs hk
    loX loY hdown.1 hYread hdown.2.2.2.2.1 β DA aH hAWeighted L hL) ?_
  intro Lk hHigh
  let JT (n : ℕ) (W : T) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) W n
  have hmem (n : ℕ) (a : CoreAll n) : jetAll n a ∈ (Xs n : Set (Jet n)) := by
    rw [hXs]
    exact subset_closure (mem_range_self a)
  let liftJet (n : ℕ) (a : CoreAll n) : Xs n := ⟨jetAll n a,hmem n a⟩
  have hjet (n : ℕ) (a : CoreAll n) (i : Fin (n+1)) :
      (fun p : P => (liftJet n a).val.ofLp i p) =ᵐ[μ] JT i.val a.val.val :=
    (show MemLp (JT i.val a.val.val) 2 μ from a.val.property.2 i).coeFn_toLp
  let fJ := liftJet h c₀
  have hfJ : loY fJ = yJ := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    change (loY fJ).val.ofLp 0 = zeroY yJ
    rw [hYread]
    apply Lp.ext
    have hz := hjet h c₀ 0
    rw [hc₀] at hz
    refine hz.trans ?_
    filter_upwards [htop1.1] with q hq
    rw [hq]
    have hread (w : T) : JT 0 w q = coef w q := by
      change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) w 0 q = _
      rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref w]
      apply PiLp.ext
      intro i
      exact one_mul _
    change JT 0 (fun p => φ p • j p) q = φ q • coef j q
    rw [hread]
    let B := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
    change B (φ q • j q) = φ q • B (j q)
    exact B.map_smul _ _
  refine ⟨fJ,Lk,rfl,hfJ,hHigh.1,hHigh.2.1,?_⟩
  have cu : IsClosed (Xs k : Set (Jet k)) := by rw [hXs]; exact isClosed_closure
  have cv : IsClosed (Xs h : Set (Jet h)) := by rw [hXs]; exact isClosed_closure
  letI : CompleteSpace ↥(Xs k) := cu.completeSpace_coe
  letI : CompleteSpace ↥(Xs h) := cv.completeSpace_coe
  exact exactHighInverse L col yJ x₀ e loX loY Lk d xₖ fJ htop3.1 hxc₀.2.2.2.1 htop8.1 hep.1
    hdown.2.1 hdown.2.2.2.1 hHigh.1 (fun ε => (hp.2.2.2.2.1 ε).2.2.1) hp.2.2.1 hfJ hHigh.2.2
    (fun f hf => ⟨(hp.2.2.2.2.2 f hf).1,(hp.2.2.2.2.2 f hf).2.2⟩)

end KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsHaveTheirBoundedHighInverse

end

attribute [local instance high] actualHighScalarInverseBorel140