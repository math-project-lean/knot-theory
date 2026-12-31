import KnotHolonomy.ProofExecution20261113.OriginalBothScalarRangesHaveTheirExactClosedDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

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

local instance (priority := high) actualBothColumnsBorel135
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarHasItsBothActualHighCartanColumns
universe u
open private bothDirectionsOfTheSameFrame from KnotHolonomy.ProofExecution20261113.OriginalBothScalarRangesHaveTheirExactClosedDefects
open private iterated_zero from KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
open private parallelTrace from KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
open private constant_open_scalar_jets from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

theorem the_same_actual_cartan_columns_and_compact_axis_lift_to_their_original_high_orders :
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
      ∀ (f : Xs h) (hf : inner ℝ yJ (loY f) = 0),
        let z := e.symm ⟨loY f,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hf⟩
        loY (f - z.2 • d true) = L z.1 ∧
        (∀ a : ℝ, loY (f - a • d false - (z.2 + a) • d true) = L (z.1 + a • x₀)) ∧
        (∀ Z : Xs k, loX Z = z.1 →
         let r := -(inner ℝ xₖ Z + z.2) / (‖xₖ‖^2 + 2)
         ∀ (v : Xs k) (s t : ℝ),
           (L (loX v) + col false s + col true t = loY f ∧ inner ℝ xₖ v + s + t = 0) ↔
            v = Z + r • xₖ ∧ s = r ∧ t = z.2 + r) := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalBothScalarRangesHaveTheirExactClosedDefects.the_same_actual_low_scalar_and_its_extension_have_closed_ranges_and_the_exact_two_and_one_defects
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
  have hFrames := fun a : P =>
    And.intro (hAdj a) (And.intro ((bothDirectionsOfTheSameFrame ad Adj a).mp (hAdj a))
      (And.intro ((bothDirectionsOfTheSameFrame (Model 4) Tan a).mpr (hTan a)) (hTan a)))
  have hX : (X : Set (Jet 2)) = Native 2 := hXs 2
  have hY : (Y : Set (Jet 0)) = Native 0 := hXs 0
  have hk : 2 ≤ k := by
    have hs4 := hS.order_admissible
    dsimp only [k]
    omega
  refine Exists.elim (
    OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
      S hS Xs hXs) ?_
  intro lower hLower
  have hr := hLower.1
  have hinj := hLower.2.1
  let loX := lower 2 k hk
  let loY := lower 0 h (Nat.zero_le h)
  have hXread (v : Xs k) (i : Fin 3) :
      (loX v).val.ofLp i = v.val.ofLp (Fin.castLE (Nat.succ_le_succ hk) i) := hr 2 k hk v i
  have hYread (v : Xs h) : (loY v).val.ofLp 0 = v.val.ofLp 0 := hr 0 h (Nat.zero_le h) v 0
  refine ⟨hk,loX,loY,hXread,hinj 2 k hk,hYread,hinj 0 h (Nat.zero_le h),hFrames,?_⟩
  intro zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL
  refine Exists.elim (hBoth.2.2 S hs hgap hsmall hS hAdj hTan hWeight X Y hX hY
    β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL) ?_
  intro col hpcol
  refine Exists.elim hpcol ?_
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
  have hcol := hupp.1
  refine Exists.elim htop14 ?_
  intro c hxc
  refine Exists.elim hxc ?_
  intro x₀ hxc₀
  have hAxisC := hxc₀.1
  have hx₀ := hxc₀.2.2.1
  have hiff := hxc₀.2.2.2.1
  refine ⟨c,x₀,hAxisC,hxc₀.2.1,hx₀,hiff,?_⟩
  refine Exists.elim hxc₀.2.2.2.2 ?_
  intro e hep
  have hEsolve := hep.2.1
  refine ⟨e,hep.1,hEsolve,hep.2.2.1,hep.2.2.2,?_⟩
  have hAxisAll :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  have hpar := hAxisAll.2.1
  have profile := hAxisAll.2.2.1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS) ?_
  intro U hEndsU
  refine Exists.elim hEndsU ?_
  intro readTime hEndsTime
  refine Exists.elim hEndsTime ?_
  intro p₀ hEnds
  have hUR : U = R := funext hEnds.1
  rw [hUR] at hEnds
  have hd := hEnds.2.1
  have ho := hEnds.2.2.1
  have hreg := hEnds.2.2.2.1
  have ht := hEnds.2.2.2.2.1
  have hr := hEnds.2.2.2.2.2.2.1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hS R readTime ho hd hreg hr) ?_
  intro Λ hCutAll
  have hΛ := hCutAll.2.1
  have hcut := hCutAll.2.2.1
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,if_pos h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, if_neg h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  have hχsmooth (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ e) := by
    rw [hχ e]
    exact (hcut e 2 (by norm_num)).1
  let band (e : Bool) : Set P := {q | q ∈ R e ∧ height q.val ∈ Set.Icc (2 : ℝ) 3}
  let K4 : Set P := {q | q.val ∈ originalCompletionCompactBody disk 4}
  have hClosed4 : IsClosed K4 :=
    (original_completion_compact_body_isCompact disk 4).isClosed.preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient disk))
  have hFinite4 : μ K4 < ⊤ :=
    OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body S hS 4
  have liftCompact (W : T) (hw : CovariantSobolev.SmoothTensor ad W)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 W) (hsup : ∀ p : P, p ∉ K4 → W p = 0)
      (k : ℕ) : ∃ c : CoreAll k, c.val.val = W := by
    let JT := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) W
    have hzero : ∀ n q, q ∉ K4 → JT n q = 0 := by
      intro n q hq
      apply WithLp.ofLp_injective 2
      funext i
      have hz : CovariantSobolev.jetAt ad g Dref.val W n q
          (fun l => CovariantSobolev.metricFrame g q (i.1 l)) = 0 :=
        iterated_zero g Dref.val W hClosed4.isOpen_compl hsup n _ q hq
      simp [JT,CovariantSobolev.weightedJet,hz]
    have hMem (n : ℕ) : MemLp (JT n) 2 μ := by
      let V := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 n
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      have hB : @Measurable P V (borel P) (borel V) (JT n) :=
        OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
          S hAdj hTan 0 W hw (fun _ => 1) measurable_const n
      have hMeas : AEStronglyMeasurable (JT n) μ := hB.aestronglyMeasurable
      refine Exists.elim (
        OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
          S hS 0 W hw ho 4 n) ?_
      intro C hBound
      have hbd := hBound.2
      refine (memLp_two_iff_integrable_sq_norm hMeas).mpr ?_
      have hInt : Integrable (K4.indicator (fun _ : P => C ^ 2)) μ :=
        (integrable_indicator_iff hClosed4.measurableSet).2 (integrableOn_const hFinite4.ne)
      refine hInt.mono' (hMeas.norm.pow 2) (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hq : q ∈ K4
      · rw [Set.indicator_of_mem hq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd q hq).1 2
      · simp [Set.indicator_of_notMem hq,hzero n q hq]
    exact ⟨⟨⟨W,hw,fun i => hMem i.val⟩,ho⟩,rfl⟩

  have out (q : P) (hq : q ∉ K4) : 4 < height q.val ∧ ∃ e, q ∈ R e := by
    obtain ⟨e,z,ht,hz⟩ :=
      original_completion_outside_compact_body_on_original_open_end G 4 (by norm_num) q hq
    refine ⟨?_,e,z,lt_trans (by norm_num : (1 : ℝ) < 4) ht,hz⟩
    change 4 < actualCompletedHeight disk q.val
    rw [← hz,actualCompletedHeight_openEnd]
    exact ht
  have hheight4 (q : P) (hq : q ∉ K4) : 4 < height q.val := (out q hq).1
  have hsZ (q : P) (s : ℝ) : s • ((0 : ℝ) • j q) = 0 :=
    (smul_smul s (0 : ℝ) (j q)).trans
      ((congrArg (fun t : ℝ => t • j q) (mul_zero s)).trans (zero_smul ℝ (j q)))
  have hc4 (q : P) (hq : q ∉ K4) : c.val.val q = 0 := by
    rw [hAxisC]
    change (φ q)⁻¹ • ((1 - χ false q - χ true q) • j q) = 0
    obtain ⟨ht,e,he⟩ := out q hq
    have ha : χ e q = 1 := by
      simp only [χ,if_pos he,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ height q.val - 2)]
    cases e
    · rw [ha,show χ true q = 0 from if_neg (fun h => Set.disjoint_left.mp hd he h),sub_self,sub_zero]
      exact hsZ q (φ q)⁻¹
    · rw [ha,show χ false q = 0 from if_neg (fun h => Set.disjoint_left.mp hd h he),sub_zero,sub_self]
      exact hsZ q (φ q)⁻¹
  have hTrace (e : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
      (hv : ∀ q ∈ R e, f q = η (height q.val))
      (q : P) (h : q ∈ R e) :
      Δ (fun p => f p • j p) q = -deriv (deriv η) (readTime e q) • j q := by
    have hed (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ range (Completion.surfaceMap disk)) (ha : 1 < z.2.val) :
        f (ASDGeometry.endPoint G e z hz) = η z.2.val := by
      exact (hv _ ((hreg e _).2 ⟨z,hz,ha,rfl⟩)).trans
        (congrArg η ((ht e _).symm.trans (hr e z hz ha)))
    change scalarNativeDeltaCore E J g A DA _ q = _
    rw [parallelTrace S A DA j hj hpar f hf q]
    suffices hh : originalRealScalarLaplacian g f hf q = -deriv (deriv η) (readTime e q) by rw [hh]
    obtain ⟨z,hz,ha,rfl⟩ := (hreg e q).1 h
    rw [hr e z hz ha]
    exact (KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace
      S hS e (R e) (ho e) (hreg e) f hf η hη hed z hz ha).2
  let V (e : Bool) : T := fun p => χ e p • j p
  have hOff (e : Bool) (q : P) (hu : q ∉ R e) : Δ (V e) q = 0 := by
    have hk : χ e =ᶠ[𝓝 q] fun _ => (0:ℝ) := by
      rw [hχ e]
      have hc := hcut e 2 (by norm_num)
      have hn : q ∉ tsupport (fun p : P => Λ e 2 p.val) := fun h => hu (hc.2.1 h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport (f := fun x : P => Λ e 2 x.val) hp
    obtain ⟨U,hU,hopen,hu⟩ := mem_nhds_iff.mp (show {p : P | χ e p = (0 : ℝ)} ∈ 𝓝 q from hk)
    have heq : EqOn (χ e) (fun _ => (0 : ℝ)) U := fun _ h => hU h
    have h0 := fun x z => (constant_open_scalar_jets g (χ e) (hχsmooth e) U hopen (0 : ℝ) heq q hu x z).2
    change scalarNativeDeltaCore E J g A DA (fun p => χ e p • j p) q = 0
    rw [parallelTrace S A DA j hj hpar (χ e) (hχsmooth e) q]
    have hc : originalRealScalarLaplacian g (χ e) (hχsmooth e) q = 0 := by
      simp [originalRealScalarLaplacian,h0]
    exact (congrArg (fun z : ℝ => z • j q) hc).trans (zero_smul ℝ (j q))
  let χ₀ : ℝ → ℝ := fun t => Real.smoothTransition (t-2)
  have hχ₀ : ContDiff ℝ ∞ χ₀ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  let η : ℝ → ℝ := fun t => -deriv (deriv χ₀) t
  have hη : ContDiff ℝ ∞ η := by
    have hFirst : ContDiff ℝ ∞ (deriv χ₀) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) χ₀ by simpa using hχ₀)).2.2
    have hSecond : ContDiff ℝ ∞ (deriv (deriv χ₀)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) (deriv χ₀) by simpa using hFirst)).2.2
    exact hSecond.neg
  have hη0 (t : ℝ) (ht : t ∉ Set.Icc (2:ℝ) 3) : η t = 0 := by
    have hc : ∃ c : ℝ, χ₀ =ᶠ[𝓝 t] (fun _ => c) := by
      by_cases hlow : t < 2
      · refine ⟨0,?_⟩
        filter_upwards [gt_mem_nhds hlow] with r hr
        exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr.le)
      · have ht' : 3 < t := lt_of_not_ge (fun hh => ht ⟨le_of_not_gt hlow,hh⟩)
        refine ⟨1,?_⟩
        filter_upwards [lt_mem_nhds ht'] with r hr
        exact Real.smoothTransition.one_of_one_le (by linarith only [hr] : 1 ≤ r - 2)
    obtain ⟨c,hc⟩ := hc
    dsimp only [η]
    rw [hc.deriv.deriv.eq_of_nhds]
    simp
  have htη : tsupport η ⊆ Set.Icc (2:ℝ) 3 := by
    apply closure_minimal _ isClosed_Icc
    exact fun t ht => by by_contra hn; exact ht (hη0 t hn)
  have hcη : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) htη
  have hopenη : tsupport η ⊆ Set.Ioi (1:ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by norm_num) (htη ht).1
  let W (e : Bool) : T := fun q => (φ q)⁻¹ • Δ (V e) q
  have hDcore (e : Bool) (k : ℕ) : ∃ d : CoreAll k, d.val.val = W e := by
    refine Exists.elim (profile e η hη hcη hopenη) ?_
    intro f hfAll
    have htt := hfAll.2.1
    have hfx := hfAll.2.2.1
    have hs := hfAll.2.2.2.2.1
    have hor := hfAll.2.2.2.2.2
    have heq : W e = (fun q => (φ q)⁻¹ • (f q • j q)) := by
      funext q
      by_cases hr : q ∈ R e
      · dsimp only [W,V]
        have htχ : ∀ z ∈ R e, χ e z = χ₀ (height z.val) := by
          intro z hz
          simp only [χ,if_pos hz,χ₀]
        rw [hTrace e χ₀ hχ₀ (χ e) (hχsmooth e) htχ q hr,hfx q hr,ht e q] <;> rfl
      · have hne : q ∉ tsupport f := fun h => hr (htt h)
        dsimp only [W]
        rw [hOff e q hr,image_eq_zero_of_notMem_tsupport hne]
        exact Eq.trans (smul_zero (A := TangentSpace (𝓡 4) q [×0]→L[ℝ] ASDAdjoint.Fiber E q) (φ q)⁻¹) (hsZ q (φ q)⁻¹).symm
    rw [heq]
    refine liftCompact _ hs hor ?_ k
    intro q hq
    have hz : f q = 0 := by
      by_cases hr : q ∈ R e
      · rw [hfx q hr]
        apply hη0
        intro ha
        linarith only [hheight4 q hq,ha.2]
      · exact image_eq_zero_of_notMem_tsupport (fun h => hr (htt h))
    change (φ q)⁻¹ • (f q • j q) = 0
    rw [hz]
    exact hsZ q (φ q)⁻¹
  have hBandZero (e : Bool) (q : P) (hq : q ∉ band e) : W e q = 0 := by
    dsimp only [W]
    by_cases hq' : q ∈ R e
    · have hp (z : P) (hz : z ∈ R e) : χ e z = χ₀ (height z.val) := by
        simp only [χ,if_pos hz,χ₀]
      have hzero : -deriv (deriv χ₀) (height q.val) = 0 :=
        hη0 _ (fun h => hq ⟨hq',h⟩)
      change (φ q)⁻¹ • Δ (fun p => χ e p • j p) q = 0
      rw [hTrace e χ₀ hχ₀ (χ e) (hχsmooth e) hp q hq',ht e q,hzero]
      exact hsZ q (φ q)⁻¹
    · rw [hOff e q hq']
      exact smul_zero (A := TangentSpace (𝓡 4) q [×0]→L[ℝ] ASDAdjoint.Fiber E q) (φ q)⁻¹
  let JT (n : ℕ) (W : T) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) W n
  have hmem (n : ℕ) (a : CoreAll n) : jetAll n a ∈ (Xs n : Set (Jet n)) := by
    rw [hXs]
    exact subset_closure (mem_range_self a)
  let liftJet (n : ℕ) (a : CoreAll n) : Xs n := ⟨jetAll n a,hmem n a⟩
  have hjet (n : ℕ) (a : CoreAll n) (i : Fin (n+1)) :
      (fun p : P => (liftJet n a).val.ofLp i p) =ᵐ[μ] JT i.val a.val.val :=
    (show MemLp (JT i.val a.val.val) 2 μ from a.val.property.2 i).coeFn_toLp
  refine Exists.elim (liftCompact c.val.val c.val.property.1 c.property hc4 k) ?_
  intro cₖ hcₖ
  let xₖ := liftJet k cₖ
  have hxₖ : loX xₖ = x₀ := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (loX xₖ).val.ofLp i = x₀.val.ofLp i
    rw [hXread,hx₀]
    apply Lp.ext
    have hz := hjet k cₖ (Fin.castLE (Nat.succ_le_succ hk) i)
    rw [hcₖ] at hz
    exact hz.trans (hjet 2 c i).symm
  choose dRaw hdRaw using fun e => hDcore e h
  let d (e : Bool) := liftJet h (dRaw e)
  have hd (e : Bool) : loY (d e) = col e 1 := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    change (loY (d e)).val.ofLp 0 = zeroY (col e 1)
    rw [hYread]
    apply Lp.ext
    have hz := hjet h (dRaw e) 0
    rw [hdRaw e] at hz
    refine hz.trans ?_
    filter_upwards [hcol e] with q hq
    rw [hq]
    have hread (w : T) : JT 0 w q = coef w q := by
      change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) w 0 q = _
      rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref w]
      apply PiLp.ext
      intro i
      exact one_mul _
    change JT 0 (W e) q = _
    rw [hread]
    let B := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
    change B ((φ q)⁻¹ • Δ (V e) q) = (φ q)⁻¹ • B (Δ (V e) q)
    exact B.map_smul _ _
  refine ⟨cₖ,dRaw,xₖ,d,hcₖ,rfl,hxₖ,?_,?_,?_⟩
  · rw [hcₖ]
    exact hc4
  · intro ε
    refine ⟨hdRaw ε,rfl,hd ε,?_⟩
    rw [hdRaw ε]
    exact hBandZero ε
  let Y₀ := (ℝ ∙ yJ)ᗮ
  intro f hf
  let f₀ : Y₀ := ⟨loY f,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hf⟩
  let z := e.symm f₀
  have hz : L z.1 + col true z.2 = loY f := hEsolve f₀
  have hc (ε : Bool) (r : ℝ) : loY (r • d ε) = col ε r := by
    rw [map_smul,hd,← map_smul,smul_eq_mul,mul_one]
  have hshift (a : ℝ) : L (a • x₀) + col false a + col true a = 0 :=
    (hiff (a • x₀) a a).2 ⟨rfl,rfl⟩
  have hcorrect (a : ℝ) :
      loY (f - a • d false - (z.2 + a) • d true) = L (z.1 + a • x₀) := by
    rw [map_sub,map_sub,hc,hc,← hz,map_add,map_add]
    have h0 := hshift a
    change L z.1 + col true z.2 - col false a - (col true z.2 + col true a) =
      L z.1 + L (a • x₀)
    have h1 : L (a • x₀) = 0 - (col false a + col true a) := by
      apply eq_sub_iff_add_eq.mpr
      rw [← add_assoc]; exact h0
    rw [h1]
    abel
  have hbase : loY (f - z.2 • d true) = L z.1 := by
    rw [map_sub,hc,← hz,add_sub_cancel_right]
  have hhigh (Z : Xs k) (hZ : loX Z = z.1) :
      let r := -(inner ℝ xₖ Z + z.2) / (‖xₖ‖^2 + 2)
      ∀ (v : Xs k) (s t : ℝ),
        (L (loX v) + col false s + col true t = loY f ∧ inner ℝ xₖ v + s + t = 0) ↔
        v = Z + r • xₖ ∧ s = r ∧ t = z.2 + r := by
    intro r v s t
    have hr (a : ℝ) :
        inner ℝ xₖ (Z + a • xₖ) + a + (z.2 + a) = 0 ↔ a = r := by
      dsimp only [r]
      rw [eq_div_iff (show ‖xₖ‖^2 + 2 ≠ 0 by positivity),
        inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
      constructor <;> intro h <;> linarith only [h]
    constructor
    · rintro ⟨h,hv⟩
      have hdiff : L (loX v - z.1) + col false s + col true (t - z.2) = 0 := by
        rw [map_sub,map_sub]
        calc
          _ = (L (loX v) + col false s + col true t) - (L z.1 + col true z.2) := by abel
          _ = 0 := by rw [h,hz,sub_self]
      obtain ⟨hst,hx⟩ := (hiff _ _ _).mp hdiff
      have ht : t = z.2 + s := sub_eq_iff_eq_add'.mp hst.symm
      have hv' : v = Z + s • xₖ := by
        apply hinj 2 k hk
        change loX v = loX _
        rw [map_add,map_smul,hZ,hxₖ]
        exact sub_eq_iff_eq_add'.mp hx
      rw [hv',ht] at hv
      have hs := (hr s).mp hv
      rw [hs] at hv' ht
      exact ⟨hv',hs,ht⟩
    · rintro ⟨rfl,rfl,rfl⟩
      refine ⟨?_,(hr r).mpr rfl⟩
      rw [map_add,map_smul,hZ,hxₖ,map_add,map_add]
      calc
        _ = (L z.1 + col true z.2) + (L (r • x₀) + col false r + col true r) := by abel
        _ = loY f := by rw [hz,hshift,add_zero]

  exact ⟨hbase,hcorrect,hhigh⟩

end KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarHasItsBothActualHighCartanColumns

end

attribute [local instance high] actualBothColumnsBorel135
