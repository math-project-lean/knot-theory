import KnotHolonomy.ProofExecution20261113.OriginalLowScalarCokernelTestsEveryActualFullAxisField
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDScalarLaplacianPerturbationInActualCFCJets
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) originalNegativeNormComplementOpenBorel49
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private oneFormProductLowerFamily boundedField_memLp nativeOneFormJetProduct from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator

namespace KnotHolonomy.ProofExecution20261113.OriginalActualDualHasItsGlobalReferenceNegativeNormBound

universe u
local instance fourLpNormedFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

theorem the_same_actual_scalar_dual_has_a_bounded_reference_functional_on_the_original_first_jet_space :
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
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let dual := fun (y : Y) (p : P) => (φ p)⁻¹ • zeroY y p;
  let M := Completion.Ambient disk;
  let Δ₀ := scalarNativeDeltaCore E J g Aref Dref;
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let diff := fun (W : T) (p : P) => (φ p)⁻¹ • coef (Δ W - Δ₀ W) p;
  let test := fun (y : Y) (W : T) (p : P) => inner ℝ (dual y p) (coef (Δ₀ W) p);
  ∃ D : H →L[ℝ] Lp Z 2 μ,
    (∀ (w : Core₁) (x : H), x.val = jet₁ w →
      (fun p : P => D x p) =ᵐ[μ] diff w.val.val ∧ ‖D x‖ ≤ ‖D‖ * ‖jet₁ w‖) ∧
    ∀ y : Y, y ∈ L.rangeᗮ →
      ∃ F : H →L[ℝ] ℝ, (∀ x : H, F x = -inner ℝ (zeroY y) (D x)) ∧
        ∀ (W : T) (Kc : Set M), IsCompact Kc → (∀ p : P, p.val ∉ Kc → W p = 0) →
          CovariantSobolev.SmoothTensor ad W → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 W →
          ∃ (w : Core₁) (x : H), w.val.val = W ∧ x.val = jet₁ w ∧
            Integrable (test y W) μ ∧ (∫ p : P, test y W p ∂μ) = F x ∧
            |∫ p : P, test y W p ∂μ| ≤ ‖zeroY y‖ * (‖D‖ * ‖jet₁ w‖) := by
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ L hL dual M Δ₀ H Core₁ jet₁ diff test
  letI : BorelSpace P := ⟨rfl⟩
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref degree k
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  let r := ASDDomains.coefficientDimension
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  let Jt (p k : ℕ) (T : Tensor p) : P → JVal r p k :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T k
  let normalize (p : ℕ) (T : Tensor p) : Tensor p := fun q => (φ q)⁻¹ • T q
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφBound (q : P) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPos q)]
    exact (hW.1.2.1 q).2
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
  have hRecover (p : ℕ) (T : Tensor p) : (fun q => φ q • normalize p T q) = T := by
    funext q
    change φ q • ((φ q)⁻¹ • T q) = T q
    rw [smul_smul, mul_inv_cancel₀ (hNe q), one_smul]
  have hNormalizeSmooth (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) :
      CovariantSobolev.SmoothTensor ad (normalize p T) :=
    original_smooth_scalar_mul_tensor E J _ hφInv p T hT
  let dφ (q : P) (i : Fin 4) := mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)
  let dlog (q : P) (i : Fin 4) := (φ q)⁻¹ * dφ q i
  let zeroth (q : P) := (φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q
  obtain ⟨region,_,_,_,_,hopen,hread,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hS
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound g φ Set.univ B := by
    obtain ⟨B,hB,hBody⟩ := same_original_positive_full_axis_scalar_has_native_body_coefficients S hS
      φ hφ hPos (fun s => by
        obtain ⟨F,hFs,hf,_,hp,_⟩ := hReg.2.2.2 s
        exact ⟨F,hFs,hf,hp⟩) 3
    let δ := S.delta
    have htail (e : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)) :
        S.weight (ASDGeometry.endPoint S.completion e z hz) = Real.exp (-δ e*z.2.val) := by
      have hh := hW.1.2.2.2 e z ht hz
      rw [if_pos trivial] at hh
      exact hh
    let M := max |δ false| |δ true|
    have hδ (e : Bool) : |δ e| ≤ M := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hM : 0 ≤ M := (abs_nonneg (δ false)).trans (hδ false)
    refine ⟨B+M,add_pos_of_pos_of_nonneg hB hM,?_⟩
    intro q hq
    by_cases hqBody : q.val ∈ originalCompletionCompactBody disk 3
    · have hb := hBody q hqBody
      exact ⟨fun v hv => (hb.1 v hv).trans (le_add_of_nonneg_right hM),
        fun X Y hX hY hXX hYY => (hb.2 X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hM)⟩
    · obtain ⟨e,z,htz,he⟩ := original_completion_outside_compact_body_on_original_open_end S.completion 3 (by norm_num) q hqBody
      have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [he]
        exact q.property
      have hpoint : ASDGeometry.endPoint S.completion e z hz = q := Subtype.ext he
      have ht1 : 1 < z.2.val := lt_trans (by norm_num) htz
      have hfirst := original_actual_exponential_end_has_unit_native_differential_bound S.completion ν S.metricData hS.metric
        S.weight hW.1.1 e (δ e) (htail e) z ht1 hz
      have hsecond := original_actual_exponential_end_native_hessian_bound_from_body S.completion ν S.metricData hS.metric
        e (region e) (hopen e) (hread e) S.weight hW.1.1 (δ e) (htail e) B hBody z ht1 hz
      rw [hpoint] at hfirst hsecond
      constructor
      · intro v hv
        exact (hfirst v hv).trans ((hδ e).trans (le_add_of_nonneg_left hB.le))
      · intro X Y hX hY hXX hYY
        exact (hsecond X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hM)
  obtain ⟨hdφ, hdlog, hzeroth, hdφBound, hdlogBound, hzerothBound⟩ :=
    original_actual_normalized_weight_coefficients_measurable_bounded g hTan φ hφ hW.1.2.1 B hB.le hbound
  have hSmoothA : CovariantSobolev.SmoothTensor ad aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
  let aNorm := normalize 1 aRef
  have hSmoothANorm := hNormalizeSmooth 1 aRef hSmoothA
  let a0 := Jt 1 0 aRef
  let a1 := Jt 1 1 aRef
  let aN0 := Jt 1 0 aNorm
  let aN1 := Jt 1 1 aNorm
  let dA0 q := (φ q)⁻¹ • a0 q
  let dA1 q := (φ q)⁻¹ • a1 q
  obtain ⟨hA0Bound, hDA0⟩ : MemLp a0 ∞ μ ∧ MemLp dA0 ∞ μ := by
    let readA (q : P) : JVal r 1 0 :=
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (aRef q)
    have he0 : a0 = readA := by
      funext q
      apply PiLp.ext
      intro idx
      simp only [a0, Jt, readA, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self, PiLp.toLp_apply, one_mul] <;> rfl
    obtain ⟨C,hC,hCb⟩ :=
      same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound S hS 1 S.order hS.order_admissible
    have hz : MemLp (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) ∞ μ := by
      rw [memLp_iff]
      exact (hCb aH).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
    have hw : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall hφBound)
    have he : readA =ᵐ[μ] fun q => φ q •
        (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) q := by
      filter_upwards [hAWeighted] with q hq
      have hRead : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aRef q = readA q := by
        simp [CovariantWeakSobolev.weightedTensor,readA,CFCMetricReadout.originalTensorReadout] <;> rfl
      exact hRead.symm.trans hq
    constructor
    · rw [he0]
      exact (memLp_congr_ae he).2 (hw.smul hz)
    · refine (memLp_congr_ae ?_).mpr hz
      filter_upwards [he] with q hq
      change (φ q)⁻¹ • a0 q = _
      rw [he0, hq, inv_smul_smul₀ (hNe q)]
  have hA0N : MemLp aN0 4 μ := by
    have ho : 0+1 ≤ S.order := by have := hS.order_admissible; omega
    have hLp := same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 0 S.order ho aH
    exact (memLp_congr_ae
      (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 1 S.order
        φ hφ hPos aH aRef hSmoothA hAWeighted ⟨0, by omega⟩).1).mp hLp
  have hA1N : MemLp aN1 4 μ := by
    have ho : 1+1 ≤ S.order := by have := hS.order_admissible; omega
    have hLp := same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 1 S.order ho aH
    exact (memLp_congr_ae
      (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 1 S.order
        φ hφ hPos aH aRef hSmoothA hAWeighted ⟨1, by omega⟩).1).mp hLp
  have hJetProduct (q : P) : a1 q =
      φ q • aN1 q + oneFormProductLowerFamily r (dφ q) (aN0 q) := by
    apply PiLp.ext
    intro idx
    let v := CovariantSobolev.metricFrame g q (idx.1 (0 : Fin 2))
    let w := CovariantSobolev.metricFrame g q (idx.1 (1 : Fin 2))
    have hargs : (fun j : Fin 2 => CovariantSobolev.metricFrame g q (idx.1 j)) = ![v,w] := by
      funext j
      fin_cases j <;> rfl
    let R := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
    have hj := nativeOneFormJetProduct E J g Aref Dref φ hφ aNorm hSmoothANorm q v w
    have hEqT : (fun q => φ q • aNorm q) = aRef := hRecover 1 aRef
    rw [hEqT] at hj
    have hq := congrArg (fun a : Adj q => R a idx.2) hj
    simp only [R.map_add, R.map_smul, PiLp.add_apply, PiLp.smul_apply] at hq
    have hLo : aN0 q (![idx.1 (1 : Fin 2)],idx.2) = R (aNorm q (fun _ => w)) idx.2 := by
      have hu : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (![idx.1 (1 : Fin 2)] j)) =
          fun _ => w := by
        funext j
        fin_cases j
        rfl
      simp only [aN0, Jt, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul,
        CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self, hu]
      rfl
    have hRd (t : Tensor 1) : Jt 1 1 t q idx =
        R (CovariantSobolev.jetAt ad g Dref.val t 1 q ![v,w]) idx.2 := by
      change 1 * (R (CovariantSobolev.jetAt ad g Dref.val t 1 q
        (fun j : Fin 2 => CovariantSobolev.metricFrame g q (idx.1 j)))) idx.2 = _
      rw [one_mul, hargs]
    change Jt 1 1 aRef q idx =
      φ q * Jt 1 1 aNorm q idx + dφ q (idx.1 (0 : Fin 2)) * aN0 q (![idx.1 (1 : Fin 2)],idx.2)
    rw [hRd, hRd, hLo]
    exact hq
  have hDA1 : MemLp dA1 4 μ := by
    let D := oneFormProductLowerFamily r
    have hMul : MemLp (fun q => D (dlog q) (aN0 q)) 4 μ :=
      boundedField_memLp (fun q => D (dlog q))
        (D.continuous.comp_aestronglyMeasurable hdlog.aestronglyMeasurable)
        (‖D‖ * B)
        (fun q => (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdlogBound q) (norm_nonneg _)))
        aN0 hA0N
    refine (memLp_congr_ae ?_).mpr (hA1N.add hMul)
    filter_upwards with q
    change (φ q)⁻¹ • a1 q = aN1 q + D (dlog q) (aN0 q)
    rw [hJetProduct,smul_add,inv_smul_smul₀ (hNe q)]
    have hd : dlog q = (φ q)⁻¹ • dφ q := by funext i; rfl
    rw [hd,map_smul,ContinuousLinearMap.smul_apply] <;> rfl
  let a1Lp := hDA1.toLp dA1
  obtain ⟨Kmix, Kdiv, _, _, hPerturbation⟩ :=
    same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value S
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  let encH : H ≃ₜ W 0 1 := Homeomorph.setCongr hH
  let F : H →L[ℝ] Jet 1 := H.subtypeL
  let Z0 : H →L[ℝ] Lp (JVal r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 2)
  let Z1 : H →L[ℝ] Lp (JVal r 0 1) 2 μ := originalJetComponent μ F (1 : Fin 2)
  obtain ⟨C₀,hC₀,hC₀bound⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS 0 0
  have hFour (x : H) : eLpNorm (Z0 x) 4 μ ≤ C₀ * ENNReal.ofReal ‖x‖ :=
    hC₀bound 1 (by norm_num) (encH x)
  obtain ⟨Z04,hZ04,_⟩ :=
    original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ Z0 C₀ hC₀ hFour
  have hJet (x : H) (a : Core₁) (hx : x.val = jet₁ a) (i : Fin 2) :
      (fun q : P => originalJetComponent μ F i x q) =ᵐ[μ] Jt 0 i.val a.val.val := by
    rw [originalJetComponent_value]
    change (fun q : P => x.val.ofLp i q) =ᵐ[μ] _
    rw [hx]
    exact (show MemLp (Jt 0 i.val a.val.val) 2 μ from a.val.property.2 i).coeFn_toLp
  obtain ⟨Mix, hMix⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    μ Kmix dA0 hDA0
  let C₁ := originalCFCOneFormCommutatorBilinear r b
  obtain ⟨QuadInner, hQuadInner⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    μ C₁ a0 hA0Bound
  let Div := originalL4L4BilinearToL2 μ Kdiv a1Lp
  let pertD := Div.comp Z04
  let pertM := Mix.comp Z1
  let pertQ := Mix.comp (QuadInner.comp Z0)
  let D := pertD + (2 : ℝ) • pertM + pertQ
  have hPoint (a : Core₁) (q : P) :
      coef (Δ a.val.val - Δ₀ a.val.val) q =
        Kdiv (a1 q) (Jt 0 0 a.val.val q) + (2 : ℝ) • Kmix (a0 q) (Jt 0 1 a.val.val q) +
          Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 a.val.val q)) := by
    have he := (hPerturbation model aRef DA a.val.val a.val.property.1
      (fun _ : P => (1 : ℝ)) contMDiff_const (fun _ => one_ne_zero) q).2
    simp only [inv_one, one_smul] at he
    refine Eq.trans ?_ he
    change coef (Δ a.val.val - Δ₀ a.val.val) q =
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (Δ a.val.val - Δ₀ a.val.val) q
    simp [coef,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout] <;> rfl
  have hD (w : Core₁) (x : H) (hx : x.val = jet₁ w) :
      (fun p : P => D x p) =ᵐ[μ] diff w.val.val := by
    have h0 := hJet x w hx (0 : Fin 2)
    have h04 : (fun p : P => Z04 x p) =ᵐ[μ] Jt 0 0 w.val.val := (hZ04 x).trans h0
    filter_upwards [h0, hJet x w hx (1 : Fin 2), h04,
      originalL4L4BilinearToL2_has_actual_ae_value μ Kdiv a1Lp (Z04 x), hDA1.coeFn_toLp,
      hMix (Z1 x), hMix (QuadInner (Z0 x)), hQuadInner (Z0 x),
      Lp.coeFn_smul (2 : ℝ) (pertM x), Lp.coeFn_add (pertD x) ((2 : ℝ) • pertM x),
      Lp.coeFn_add (pertD x + (2 : ℝ) • pertM x) (pertQ x)]
      with q hz0 hz1 hz04 hd ha1 hm hq hi hsm hs1 hs2
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q = _
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q =
      (pertD x + (2 : ℝ) • pertM x) q + pertQ x q at hs2
    change (pertD x + (2 : ℝ) • pertM x) q = pertD x q + ((2 : ℝ) • pertM x) q at hs1
    change ((2 : ℝ) • pertM x) q = (2 : ℝ) • pertM x q at hsm
    change Z0 x q = Jt 0 0 w.val.val q at hz0
    change Z1 x q = Jt 0 1 w.val.val q at hz1
    change pertD x q = Kdiv (a1Lp q) (Z04 x q) at hd
    change pertM x q = Kmix (dA0 q) (Z1 x q) at hm
    change pertQ x q = Kmix (dA0 q) (QuadInner (Z0 x) q) at hq
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q =
      (φ q)⁻¹ • coef (Δ w.val.val - Δ₀ w.val.val) q
    rw [hs2, hs1, hsm, hd, ha1, hz04, hm, hq, hi, hz0, hz1, hPoint]
    dsimp only [dA1, dA0]
    rw [map_smul,ContinuousLinearMap.smul_apply, map_smul,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, smul_add, smul_add,
      smul_comm (2 : ℝ) ((φ q)⁻¹)]
  refine ⟨D,?_,?_⟩
  · intro w x hx
    refine ⟨hD w x hx,?_⟩
    rw [← hx]
    exact D.le_opNorm x
  intro y hy
  let Fy : H →L[ℝ] ℝ := -((innerSL ℝ (zeroY y)).comp D)
  have hFy (x : H) : Fy x = -inner ℝ (zeroY y) (D x) := rfl
  refine ⟨Fy,hFy,?_⟩
  intro V Kc hK hs hm ho
  have hDual :=
    KnotHolonomy.ProofExecution20261113.OriginalLowScalarCokernelTestsEveryActualFullAxisField.the_original_scalar_annihilator_is_weakly_harmonic_through_the_full_axis
      S hS hAdj hTan hWeight X Y hX hY β DA L hL y
  obtain ⟨_,_,_,_,hi,_,hz⟩ := hDual.2 V Kc hK hs hm ho
  have hCore :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  obtain ⟨c,hc⟩ := hCore V Kc hK hs hm ho
  let w : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
  let x : H := ⟨jet₁ w,by
    change jet₁ w ∈ (H : Set (Jet 1))
    rw [hH]
    exact subset_closure ⟨w,rfl⟩⟩
  have hw : w.val.val = V := hc
  have hd := hD w x rfl
  rw [hw] at hd
  let f (p : P) := inner ℝ (dual y p) (coef (Δ V) p)
  let e (p : P) := inner ℝ (zeroY y p) (D x p)
  have hf : Integrable f μ := hi
  have he : Integrable e μ := L2.integrable_inner (𝕜 := ℝ) (zeroY y) (D x)
  have hsub (p : P) : coef (Δ V - Δ₀ V) p = coef (Δ V) p - coef (Δ₀ V) p := by
    apply PiLp.ext
    intro i
    simp only [coef,Pi.sub_apply, CFCMetricReadout.originalTensorReadout_full_value,
      ContinuousMultilinearMap.sub_apply, PiLp.sub_apply]
    let R := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b
    let v := Δ V p (fun j => CovariantSobolev.metricFrame g p (i.1 j))
    let w := Δ₀ V p (fun j => CovariantSobolev.metricFrame g p (i.1 j))
    change (R (v - w)) i.2 = R v i.2 - R w i.2
    rw [R.map_sub] <;> rfl
  have hPair : test y V =ᵐ[μ] f - e := by
    filter_upwards [hd] with p hp
    change inner ℝ ((φ p)⁻¹ • zeroY y p) (coef (Δ₀ V) p) =
      inner ℝ ((φ p)⁻¹ • zeroY y p) (coef (Δ V) p) - inner ℝ (zeroY y p) (D x p)
    change D x p = (φ p)⁻¹ • coef (Δ V - Δ₀ V) p at hp
    rw [hp,hsub,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,inner_sub_right]
    ring
  have hId : (∫ p : P, test y V p ∂μ) = Fy x := by
    rw [integral_congr_ae hPair]
    change (∫ p : P, f p - e p ∂μ) = _
    rw [integral_sub hf he,show (∫ p : P, f p ∂μ) = 0 from hz hy,zero_sub,hFy,L2.inner_def]
  refine ⟨w,x,hw,rfl,(hf.sub he).congr hPair.symm,hId,?_⟩
  rw [hId,hFy,abs_neg]
  exact (abs_real_inner_le_norm (zeroY y) (D x)).trans
    (mul_le_mul_of_nonneg_left (D.le_opNorm x) (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalActualDualHasItsGlobalReferenceNegativeNormBound
