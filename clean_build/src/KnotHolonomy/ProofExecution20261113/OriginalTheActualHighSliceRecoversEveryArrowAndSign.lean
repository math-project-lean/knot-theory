import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSplitCircleAndTheVanishingFirstRowSupplyAllActualOrbitVelocities
import KnotHolonomy.ProofExecution20261113.OriginalActualSplitCircleForcesTheSamePhysicalRay

noncomputable section
open Set Filter TopologicalSpace Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

local instance (priority := high) b5855MOriginBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private pointTensorOfReadout readout_pointTensor from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private actual_rotations forward_ext from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameSplitCircleAndTheVanishingFirstRowSupplyAllActualOrbitVelocities

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualHighSliceRecoversEveryArrowAndSign

universe u

private theorem the_actual_signs_and_the_slice_arrows_are_equalities_of_whole_maps :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
  S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
  let P := ASDGeometry.Complement S.completion;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    ∀ (incl : X → S.Configuration) (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X)
      (j₀ : ∀ q : P, ASDAdjoint.Fiber S.bundle q),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    ∀ P₁ J₁ : X →L[ℝ] X,
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
    Function.Injective incl →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁
    let Ad := fun F : X → X => ∃ u, ∀ x, inter u (incl x) (incl (F x));
    (∀ r : ℝ, Ad (rot r)) ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, ρ w = rot r) ∧
    (∀ x : X, (∀ u, inter u (incl x) (incl x) → central u) →
      ∀ F, Ad F → F x = x → ∀ z, F z = z) ∧
    ∀ x y : X, (∀ u, inter u (incl x) (incl y) → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w) →
      ∀ F, Ad F → F x = y → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X) := by
  intro K disk ν omega S hGeom hDom inter central P
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  intro X _ _ incl δ ρ j₀ hδ P₁ J₁ hρ hinj rot Ad
  have hplus : (δ 1).val.1 = ASDWeightedGauge.ContinuousGauge.identity S.bundle := by
    apply forward_ext
    funext t
    apply ContinuousLinearEquiv.ext
    funext s
    change (δ 1).val.1.map t s = s
    rw [(hδ 1 (norm_one)).1 t s, Complex.one_re, Complex.one_im,
      one_smul, zero_smul, add_zero]
  have hminus : (δ (-1)).val.1 = ASDWeightedGauge.ContinuousGauge.minusIdentity S.bundle := by
    apply forward_ext
    funext t
    apply ContinuousLinearEquiv.ext
    funext s
    change (δ (-1)).val.1.map t s = -s
    rw [(hδ (-1) (by rw [norm_neg, norm_one])).1 t s,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      neg_zero, neg_one_smul, zero_smul, add_zero]
  have hsign : ∀ u : S.Gauge, central u → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w := by
    intro u hu
    rcases hu with hp | hm
    · refine ⟨1, norm_one, ?_⟩
      exact hDom.gauge_faithful (hp.trans hplus.symm)
    · refine ⟨-1, by rw [norm_neg, norm_one], ?_⟩
      exact hDom.gauge_faithful (hm.trans hminus.symm)
  have uniq (w : ℂ) (hw : ‖w‖ = 1) (F : X → X)
      (hF : ∀ z, inter (δ w) (incl z) (incl (F z))) : F = (ρ w : X → X) := by
    funext z
    apply hinj
    exact (hDom.gauge_action hGeom.order_admissible (δ w) (incl z)).unique
      (hF z) ((hδ w hw).2.2 z)
  have hrot := actual_rotations incl inter central δ ρ P₁ J₁
    (fun w hw => (hδ w hw).2.1) (fun w hw => (hδ w hw).2.2) hρ
  refine ⟨fun r => ⟨(hrot r).choose,(hrot r).choose_spec.1⟩,?_,?_,?_⟩
  · intro w hw
    have hh : ‖w*w‖ = 1 := by rw [norm_mul,hw,one_mul]
    have hn : w*w ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)
    let r := Complex.arg (w*w) / 2
    refine ⟨r,?_⟩
    apply ContinuousLinearMap.ext
    intro z
    rw [hρ w hw z]
    change _ = z + (Real.cos (2 * r) - 1) • P₁ z + Real.sin (2 * r) • J₁ z
    have hr : 2 * r = Complex.arg (w*w) := by unfold r; ring
    rw [hr,Complex.cos_arg hn,Complex.sin_arg,hh,div_one,div_one,sub_smul,one_smul]
    abel
  · rintro x hstab F ⟨u,hF⟩ hfx z
    have ha := hF x
    rw [hfx] at ha
    have hu := hstab u ha
    obtain ⟨w,hw,rfl⟩ := hsign u hu
    have hw2 : w*w = 1 := by
      rcases (hδ w hw).2.1.mp hu with rfl | rfl <;> simp
    exact (congrFun (uniq w hw F hF) z).trans ((hρ w hw z).trans (by simp [hw2]))
  · rintro x y hs F ⟨u,hF⟩ hxy
    have ha := hF x
    rw [hxy] at ha
    obtain ⟨w,hw,rfl⟩ := hs u ha
    exact ⟨w,hw,uniq w hw F hF⟩

/-- Apply the original full weak exhaustion to a specified high chart,
a specified actual linear realization, and precisely its measured first row. -/
theorem the_same_actual_high_projection_exhausts_all_small_weak_arrows :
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
  OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest.Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let _χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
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
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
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
  let Tensor := ASDAdjoint.CovariantTensor E 1
  ∀ A₀ : S.Configuration, ASDLinearization.RepresentsBackground
        E J S.atlas g μ S.reference Dref S.order A₀ β →
  ∀ (X₁ : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order))
    (hX₁ : (X₁ : Set (ASDDomains.JetSpace μ 1 S.order)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order),
  let enc : X₁ → ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    fun x => ⟨x.val, show x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order from by
      rw [← hX₁]
      exact x.property⟩
  let Phys := fun (x : X₁) (t : Tensor) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc x) t
  ∀ incl : X₁ → S.Configuration,
    (∀ (x : X₁) (t : Tensor), Phys x t →
      ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order
        (incl x) (β+t)) →
  ∀ δ : ℂ → S.Gauge,
    (∀ w : ℂ, ‖w‖ = 1 → ∀ (q : P) (v : E.Fiber q), (δ w).val.1.map q v =
      w.re • v + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) v) →
  let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ
      S.order J S.reference Dref S.nativeEnd (fun _ => 1)
  ∀ _q₀ : P, ∃ ε : ℝ, 0 < ε ∧
  ∀ (Y₁ : Submodule ℝ (ASDLinearization.TargetSpace μ S.order))
    (V : Submodule ℝ (ASDDomains.JetSpace μ 0 (S.order-1)))
    (T₁ : X₁ →L[ℝ] Y₁) (q : Y₁ →L[ℝ] V),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β X₁ Y₁ T₁ →
    (∀ y : Y₁, (q y).val = (WithLp.ofLp y.val).1) →
    ∀ x y : X₁, ‖x‖ + ‖y‖ ≤ ε → q (T₁ x) = 0 → q (T₁ y) = 0 →
    ∀ u : S.Gauge, inter u (incl x) (incl y) →
      ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he ho hu hflat hcollar
  refine Exists.elim (OriginalWeakGaugeArrowsExhaustTheActualSplitCircle.the_same_original_weak_arrows_on_small_coulomb_data_are_exactly_split_circle_elements
    S₀ ell z₀ hν he ho hu hflat hcollar) ?_
  intro C hC
  refine Exists.elim hC ?_
  intro M hM
  refine ⟨C,M,hM.1,hM.2.1,?_⟩
  intro S hs hgap hsmall G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan hm μ Z
  let _ : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
    c₀ hc₀ L hL Tensor A₀ hback X₁ hX₁ enc Phys incl hincl δ hδ inter q₀
  let One := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
  let sliced := fun (a : ASDAdjoint.CovariantTensor E 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref S.order φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q
  let encAh : X₁ ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    { toFun := enc
      invFun := fun y => ⟨y.val,by
        change y.val ∈ (X₁ : Set _)
        rw [hX₁]; exact y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x : X₁ => (enc x).property)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun y : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order =>
        show y.val ∈ (X₁ : Set _) from by
          rw [hX₁]; exact y.property) }
  let readAh (a : X₁) : Tensor := fun q => pointTensorOfReadout E J g q 1 (φ q • a.val.ofLp 0 q)
  have hRead (a : X₁) (q : P) : One q (readAh a q) = φ q • a.val.ofLp 0 q :=
    readout_pointTensor E J g q 1 _
  have hPhys (a : X₁) : Phys a (readAh a) := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (readAh a) =ᵐ[μ]
      (fun q => φ q • a.val.ofLp 0 q)
    refine ae_of_all _ fun q => Eq.trans ?_ (hRead a q)
    unfold One
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    apply PiLp.ext
    intro t
    simp only [CovariantWeakSobolev.weightedTensor,one_mul]; rfl
  refine Exists.elim (hM.2.2 S hs hgap hsmall hS hm hWeight X Y hX hY β DA aH hAWeighted
    j hj hOrb hj0 hCom c₀ hc₀ L hL A₀ hback X₁ hX₁ encAh readAh incl (fun _ => rfl)
    hPhys (fun x => hincl x (readAh x) (hPhys x)) δ hδ q₀) ?_
  intro ε hε
  refine ⟨ε,hε.1,?_⟩
  intro Y₁ V T₁ q hreal hq
  have hslice (x : X₁) (hx : q (T₁ x) = 0) : sliced (readAh x) := by
    refine ⟨(x.val,(T₁ x).val),?_,?_,ae_of_all _ (hRead x)⟩
    · rw [← hreal.2.2.2.2]
      exact ⟨x,rfl⟩
    · change (WithLp.ofLp (T₁ x).val).1.ofLp 0 = 0
      have hz : (WithLp.ofLp (T₁ x).val).1 = 0 := (hq _).symm.trans (congrArg Subtype.val hx)
      rw [hz]
      rfl
  exact fun x y hxy hx hy => hε.2 x y hxy (hslice x hx) (hslice y hy)

private theorem checkedExpected :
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
  OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest.Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let _χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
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
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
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
  let Tensor := ASDAdjoint.CovariantTensor E 1
  ∀ A₀ : S.Configuration, ASDLinearization.RepresentsBackground
        E J S.atlas g μ S.reference Dref S.order A₀ β →
  ∀ (X₁ : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order))
    (hX₁ : (X₁ : Set (ASDDomains.JetSpace μ 1 S.order)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order),
  let enc : X₁ → ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    fun x => ⟨x.val, show x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order from by
      rw [← hX₁]
      exact x.property⟩
  let Phys := fun (x : X₁) (t : Tensor) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc x) t
  ∀ incl : X₁ → S.Configuration,
    (∀ (x : X₁) (t : Tensor), Phys x t →
      ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order
        (incl x) (β+t)) →
  ∀ δ : ℂ → S.Gauge,
    (∀ w : ℂ, ‖w‖ = 1 → ∀ (q : P) (v : E.Fiber q), (δ w).val.1.map q v =
      w.re • v + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) v) →
  let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ
      S.order J S.reference Dref S.nativeEnd (fun _ => 1)
  ∀ _q₀ : P, ∃ ε : ℝ, 0 < ε ∧
  ∀ (Y₁ : Submodule ℝ (ASDLinearization.TargetSpace μ S.order))
    (V : Submodule ℝ (ASDDomains.JetSpace μ 0 (S.order-1)))
    (T₁ : X₁ →L[ℝ] Y₁) (q : Y₁ →L[ℝ] V),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β X₁ Y₁ T₁ →
    (∀ y : Y₁, (q y).val = (WithLp.ofLp y.val).1) →
    ∀ x y : X₁, ‖x‖ + ‖y‖ ≤ ε → q (T₁ x) = 0 → q (T₁ y) = 0 →
    ∀ u : S.Gauge, inter u (incl x) (incl y) →
      ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w := the_same_actual_high_projection_exhausts_all_small_weak_arrows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualHighSliceRecoversEveryArrowAndSign
