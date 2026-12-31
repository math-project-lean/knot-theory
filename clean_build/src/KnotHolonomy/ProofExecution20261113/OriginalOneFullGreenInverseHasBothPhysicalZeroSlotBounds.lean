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
import KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows
import KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
import KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower
import KnotHolonomy.ProofExecution20261113.OriginalBothEndsBoundOneScalarReadWithoutAProjectedTest
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket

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
open private bracketSlot from
  KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
open KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections

open KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows
open KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
open KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower
open KnotHolonomy.ProofExecution20261113.OriginalBothEndsBoundOneScalarReadWithoutAProjectedTest
open private dense_le extension_and_contraction from
  KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows
open private body_and_ends from
  KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFullGreenInverseHasBothPhysicalZeroSlotBounds

universe u

private theorem square_integral.{v,w} {P : Type v} {Y : Type w} [MeasurableSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {μ : Measure P}
    (x : Lp Y 2 μ) : (∫ p, ‖x p‖^2 ∂μ) = ‖x‖^2 := by
  calc
    _ = ∫ p, inner ℝ (x p) (x p) ∂μ :=
      integral_congr_ae (ae_of_all μ fun _ => (real_inner_self_eq_norm_sq _).symm)
    _ = inner ℝ x x := (L2.inner_def x x).symm
    _ = _ := real_inner_self_eq_norm_sq _

private theorem observed_cutoff.{v,w,y,z} {P : Type v} {Y : Type w} {Z : Type y} {F : Type z} [MeasurableSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure P) (V j : P → Z) (G : P → F) (φ : P → ℝ) (z : Lp Z 2 μ)
    (D : Lp Y 2 μ) (iso : Y ≃ₗᵢ[ℝ] F)
    (U : Bool → Set P) (hU : ∀ e, MeasurableSet (U e))
    (K B L H : ℝ) (hK : 0 ≤ K)
    (hB : ∀ p, p ∉ U false → p ∉ U true → 1 ≤ B * φ p)
    (hG : G =ᵐ[μ] fun p => iso (D p))
    (hz : ∀ᵐ p ∂μ, ∀ r : ℝ, ‖z p‖^2 ≤ K * ‖V p - r • j p‖^2)
    (hW : ∃ s : ℝ, Integrable (fun p => φ p^2 * ‖V p - s • j p‖^2) μ ∧
      (∫ p, φ p^2 * ‖V p - s • j p‖^2 ∂μ) ≤ H * ‖D‖^2)
    (ht : MemLp G 2 μ → ∀ e,
      (∫ p, (U e).indicator (fun q => ‖z q‖^2) p ∂μ) ≤ K * L * ∫ p, ‖G p‖^2 ∂μ) :
    ‖z‖^2 ≤ (K * B^2 * H + 2 * (K * L)) * ‖D‖^2 := by
  let A := iso.toContinuousLinearEquiv.toContinuousLinearMap
  have hm : MemLp G 2 μ :=
    (memLp_congr_ae ((A.coeFn_compLpL D).trans hG.symm)).mp (Lp.memLp _)
  have he : (∫ p, ‖G p‖^2 ∂μ) = ‖D‖^2 := by
    refine Eq.trans (integral_congr_ae ?_) (square_integral D)
    filter_upwards [hG] with p hp
    rw [hp,iso.norm_map]
  obtain ⟨s,hi,hs⟩ := hW
  rw [← square_integral z]
  refine body_and_ends μ U hU z (fun p => φ p^2 * ‖V p - s • j p‖^2) (K * L) H (K * B^2) (‖D‖^2) (by positivity) hi
    (fun _ => by positivity) hs ?_ (fun e => (ht hm e).trans_eq (congrArg (K * L * ·) he))
  filter_upwards [hz] with p hp
  intro hf ht
  have hb : 1 ≤ B^2 * φ p^2 := by
    rw [← mul_pow]
    exact (one_pow (2 : ℕ) : (1:ℝ)^2 = 1).symm.le.trans
      (pow_le_pow_left₀ zero_le_one (hB p hf ht) 2)
  refine (hp s).trans ?_
  calc
    _ ≤ K * ((B^2 * φ p^2) * ‖V p - s • j p‖^2) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hb) hK
    _ = _ := by ring

theorem both_low_bounds :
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let _coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (V q);
  let One := fun q : P =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b;
  ∀ (β : Tensor 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j cR : Tensor 0),
  let iso := originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension;
  let _grad := fun (V : Tensor 0) (q : P) =>
    iso (weightedJet ad g DA.val b (fun _ => 1) V 1 q);
  let firstA := fun (V : Tensor 0) (hV : SmoothTensor ad V) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val V hV q;
  let d := fun (V : Tensor 0) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i);
  let energy := fun (V : Tensor 0) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2;
  let Fit := fun (V : Tensor 0) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ;
  let row := fun (a : Tensor 1) (V : Tensor 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i);
  ∀ m : ℕ,
  let U := X 0 (m+1);
  let Ah := X 1 m;
  let F := X 1 (m-1);
  let sliced := fun (a : Tensor 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q;
  SmoothTensor ad cR → (∀ q : P, ‖cR q 0‖ ≤ 1) →
  ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
    (T : Ah →L[ℝ] Y) (q : Y →L[ℝ] X 0 (m-1))
    (ι : Ah →L[ℝ] F) (dA : (U × ℝ) →L[ℝ] Ah),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah Y T →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ x, ∀ᵐ p ∂μ, (ι x).val 0 p = φ p • x.val 0 p) →
    (∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ c : ℝ, let V := (fun p => φ p • a.val.val p) + c • cR;
        ∀ hV : SmoothTensor ad V, WPhys 1 m (dA (x,c)) (firstA V hV)) →
    ∀ H : ℝ, (∀ V : Tensor 0, Fit V →
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖V p 0 - s • j p 0‖^2) μ ∧
        (∫ p, φ p^2 * ‖V p 0 - s • j p 0‖^2 ∂μ) ≤ H * (∫ p, energy V p ∂μ)) ∧
      ∀ a : Tensor 1, sliced a → Integrable (row a V) μ ∧ (∫ p, row a V p ∂μ) = 0) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (ell : ℕ) (z₀ : Circle),
    0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
    S.BoundaryIsFlat →
    (∀ e : Bool,
      ∃ (b : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => b z.proj z.2) ∧ 0 < r ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega b r) →
    SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  ∀ (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  0 < H →
  ∀ (AU : U →L[ℝ] U) (L : U →L[ℝ] X 0 m),
    (∀ x, ∀ᵐ p ∂μ, (L x).val 0 p = φ p • x.val 0 p) →
    (∀ x, ∀ᵐ p ∂μ, (AU x).val 0 p =
      bracketSlot 0 0
        (CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b (j p 0)) (x.val 0 p)) →
    (∀ x : Ah, q (T x) = 0 → ∀ w,
      inner ℝ ((ι x).val 0) ((ι (dA w)).val 0) = 0) ∧
    (∀ (x : Ah) w, q (T (dA w)) = q (T x) →
      ‖(ι (dA w)).val 0‖ ≤ ‖(ι x).val 0‖) ∧
    let PU := (-1/4:ℝ) • (AU.comp AU);
    let d₀ := dA.comp (ContinuousLinearMap.inl ℝ U ℝ);
    let Γ := -(q.comp T);
    ∃ H₁ : ℝ, 0 < H₁ ∧
      (∀ u : U, ‖(L (PU u)).val 0‖^2 ≤ H₁ * ‖(ι (d₀ u)).val 0‖^2) ∧
      ∀ (projOne : Ah →L[ℝ] Ah) (Ginv : Ah →L[ℝ] U),
        (∀ x, PU (Ginv x) = Ginv x) →
        (∀ x, Γ (d₀ (Ginv x)) = Γ (projOne x)) →
        (∀ x, ‖(ι (d₀ (Ginv x))).val 0‖ ≤ ‖(ι (projOne x)).val 0‖) ∧
        (∀ x, ‖(L (Ginv x)).val 0‖^2 ≤ H₁ * ‖(ι (d₀ (Ginv x))).val 0‖^2) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    φ b Adj coef One β A DA j cR iso grad firstA d energy Fit row m U Ah F sliced
    hcR hb Y T q ι dA hT hq hι hdA H hGreen hReg TanMap AdjMap hTan hAdj
    ell z₀ hν he ho hu hflat hcollar hj hjo hunit hcom aH hAW hH AU L hL hA
  have hgreen := smooth_green S hGeom β DA j cR m hReg.1.1 hReg.1.2.1
    hcR hb Y T q ι dA hT hq hι hdA H hGreen
  obtain ⟨hdense,hphys,htwice⟩ := (compact_scalar_inputs S hGeom hReg).1 hTan hAdj
  let good : Set U := {x | ∃ (a : Core 0 (m+1)) (R : ℝ), x.val = jet 0 (m+1) a ∧
    ∀ p : P, p.val ∉ originalCompletionCompactBody disk R → a.val.val p = 0}
  have hgood : Dense good := hdense (m+1)
  let Z (p i : ℕ) := JetValue (n := 4) (r := ASDDomains.coefficientDimension) p i
  let M : Ah →L[ℝ] Lp (Z 1 0) 2 μ :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun i : Fin ((m-1)+1) => Lp (Z 1 i.val) 2 μ) 0).domRestrict F).comp ι
  have hz : ∀ x ∈ good, ∀ c : ℝ, ∀ z : Ah, (q.comp T) z = 0 →
      inner ℝ (M z) (M (dA (x,c))) = 0 := by
    rintro x ⟨a,R,hx,ha⟩ c
    exact (hgreen a x hx R ha c).2.2
  obtain ⟨h1,h2⟩ := extension_and_contraction good hgood M dA (q.comp T) hz
  obtain ⟨B,L₀,W,hB,hL₀,hW,hbody,htail⟩ :=
    both_ends S hGeom hReg β aH hAW ell z₀ hν he ho hu hflat hcollar DA j hj hjo hunit hcom
  obtain ⟨κ,hκ,hπ⟩ := observed_scalar S hGeom (m+1) m j AU L hunit hA hL
  let H₁ := κ * B^2 * H + 2 * (κ * L₀)
  let P₀ : U →L[ℝ] Lp (Z 0 0) 2 μ :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun i : Fin (m+1) => Lp (Z 0 i.val) 2 μ) 0).domRestrict
      (X 0 m)).comp (L.comp (((-1/4:ℝ) • (AU.comp AU))))
  let D₀ := M.comp (dA.comp (ContinuousLinearMap.inl ℝ U ℝ))
  refine ⟨h1,h2,?_⟩
  intro PU d₀ Γ
  have hpu : ∀ u : U, ‖(L (PU u)).val 0‖^2 ≤ H₁ * ‖(ι (d₀ u)).val 0‖^2 := by
    refine dense_le good hgood (fun x => ‖P₀ x‖^2) (fun x => H₁ * ‖D₀ x‖^2)
      (P₀.continuous.norm.pow 2) (continuous_const.mul (D₀.continuous.norm.pow 2)) ?_
    rintro x ⟨a,R,hx,ha⟩
    let V : Tensor 0 := fun p => φ p • a.val.val p
    have hg := hgreen a x hx R ha 0
    have hred : (fun p => φ p • a.val.val p) + (0:ℝ) • cR = V := by
      funext p
      exact (congrArg (fun y => V p + y) (zero_smul ℝ (cR p))).trans (add_zero (V p))
    rw [hred] at hg
    have hw : WPhys 0 (m+1) x V := hphys (m+1) a x hx
    have hπx := hπ x V hw
    obtain ⟨u,hu',hu''⟩ := htwice (m+1) a R ha
    exact observed_cutoff μ (coef V) (coef j) (grad V) φ (P₀ x) (D₀ x) iso
      W hW κ B L₀ H hκ.le hbody hg.1 hπx hg.2.1
      (fun hM => htail V u R hu' hu'' hM (P₀ x) κ hκ.le hπx)
  refine ⟨H₁,by dsimp only [H₁]; positivity,hpu,?_⟩
  intro projOne Ginv hFix hΓ
  constructor
  · intro x
    have h : -q (T (d₀ (Ginv x))) = -q (T (projOne x)) := hΓ x
    exact h2 (projOne x) (Ginv x,0) (neg_injective h)
  · intro x
    have h := hpu (Ginv x)
    rw [hFix] at h
    exact h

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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let _coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (V q);
  let One := fun q : P =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b;
  ∀ (β : Tensor 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j cR : Tensor 0),
  let iso := originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension;
  let _grad := fun (V : Tensor 0) (q : P) =>
    iso (weightedJet ad g DA.val b (fun _ => 1) V 1 q);
  let firstA := fun (V : Tensor 0) (hV : SmoothTensor ad V) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val V hV q;
  let d := fun (V : Tensor 0) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i);
  let energy := fun (V : Tensor 0) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2;
  let Fit := fun (V : Tensor 0) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ;
  let row := fun (a : Tensor 1) (V : Tensor 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i);
  ∀ m : ℕ,
  let U := X 0 (m+1);
  let Ah := X 1 m;
  let F := X 1 (m-1);
  let sliced := fun (a : Tensor 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q;
  SmoothTensor ad cR → (∀ q : P, ‖cR q 0‖ ≤ 1) →
  ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
    (T : Ah →L[ℝ] Y) (q : Y →L[ℝ] X 0 (m-1))
    (ι : Ah →L[ℝ] F) (dA : (U × ℝ) →L[ℝ] Ah),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah Y T →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ x, ∀ᵐ p ∂μ, (ι x).val 0 p = φ p • x.val 0 p) →
    (∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ c : ℝ, let V := (fun p => φ p • a.val.val p) + c • cR;
        ∀ hV : SmoothTensor ad V, WPhys 1 m (dA (x,c)) (firstA V hV)) →
    ∀ H : ℝ, (∀ V : Tensor 0, Fit V →
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖V p 0 - s • j p 0‖^2) μ ∧
        (∫ p, φ p^2 * ‖V p 0 - s • j p 0‖^2 ∂μ) ≤ H * (∫ p, energy V p ∂μ)) ∧
      ∀ a : Tensor 1, sliced a → Integrable (row a V) μ ∧ (∫ p, row a V p ∂μ) = 0) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (ell : ℕ) (z₀ : Circle),
    0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
    S.BoundaryIsFlat →
    (∀ e : Bool,
      ∃ (b : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => b z.proj z.2) ∧ 0 < r ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega b r) →
    SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  ∀ (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  0 < H →
  ∀ (AU : U →L[ℝ] U) (L : U →L[ℝ] X 0 m),
    (∀ x, ∀ᵐ p ∂μ, (L x).val 0 p = φ p • x.val 0 p) →
    (∀ x, ∀ᵐ p ∂μ, (AU x).val 0 p =
      bracketSlot 0 0
        (CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b (j p 0)) (x.val 0 p)) →
    (∀ x : Ah, q (T x) = 0 → ∀ w,
      inner ℝ ((ι x).val 0) ((ι (dA w)).val 0) = 0) ∧
    (∀ (x : Ah) w, q (T (dA w)) = q (T x) →
      ‖(ι (dA w)).val 0‖ ≤ ‖(ι x).val 0‖) ∧
    let PU := (-1/4:ℝ) • (AU.comp AU);
    let d₀ := dA.comp (ContinuousLinearMap.inl ℝ U ℝ);
    let Γ := -(q.comp T);
    ∃ H₁ : ℝ, 0 < H₁ ∧
      (∀ u : U, ‖(L (PU u)).val 0‖^2 ≤ H₁ * ‖(ι (d₀ u)).val 0‖^2) ∧
      ∀ (projOne : Ah →L[ℝ] Ah) (Ginv : Ah →L[ℝ] U),
        (∀ x, PU (Ginv x) = Ginv x) →
        (∀ x, Γ (d₀ (Ginv x)) = Γ (projOne x)) →
        (∀ x, ‖(ι (d₀ (Ginv x))).val 0‖ ≤ ‖(ι (projOne x)).val 0‖) ∧
        (∀ x, ‖(L (Ginv x)).val 0‖^2 ≤ H₁ * ‖(ι (d₀ (Ginv x))).val 0‖^2) := both_low_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFullGreenInverseHasBothPhysicalZeroSlotBounds
