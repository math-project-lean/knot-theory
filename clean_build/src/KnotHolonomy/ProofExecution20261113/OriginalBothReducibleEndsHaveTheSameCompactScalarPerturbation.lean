import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarConnectionPerturbationIsCompactOnTheSameGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualBodyBorel105Main
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
namespace KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation
universe u
open OriginalASDScalarLaplacianPerturbationInActualCFCJets
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
open OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets
open private oneFormProductLowerFamily boundedField_memLp weight_memLp nativeOneFormJetProduct from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
open private ae_bound_of_memLp_top memLp_comp_bounded_right compact_readout_product from KnotHolonomy.ProofExecution20261113.OriginalASDScalarConnectionPerturbationIsCompactOnTheSameGraph
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

-- Original B3043 scalar core and actual both-end weight, not the one-ended specialization.
def ExpectedCompactDifferenceFromTheSameNormalizedReference : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} disk ν omega),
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
  let TanMap := Model 4 →L[ℝ] Model 4;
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
  let Δref := scalarNativeDeltaCore E J g Aref Dref;
  let JY : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1);
  ∃ R Kc : X →L[ℝ] Lp Z 2 μ, JY.comp L = R + Kc ∧ IsCompactOperator Kc ∧
    ∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      R x q = (φ q)⁻¹ • coef (Δref (fun p => φ p • a.val.val p)) q

theorem the_actual_two_reducible_end_operator_differs_compactly_from_the_same_reference :
    ExpectedCompactDifferenceFromTheSameNormalizedReference.{u} := by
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
  intro E J g Aref Dref b ad hS Adj Tan TanMap hTan μ Z
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ L hL Δref JY
  letI : BorelSpace P := ⟨rfl⟩
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref degree k
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  -- B3043:169-329, same S, A and both actual true ends; use its normalized jet calculation.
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
  have hA0Bound : MemLp a0 ∞ μ := by
    let readA (q : P) : JVal r 1 0 :=
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (aRef q)
    have h : MemLp readA ∞ μ := by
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
      exact (memLp_congr_ae he).2 (hw.smul hz)
    have he : a0 = readA := by
      funext q
      apply PiLp.ext
      intro idx
      simp only [a0, Jt, readA, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self, PiLp.toLp_apply, one_mul] <;> rfl
    exact he.symm ▸ h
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
  have hA1Bound : MemLp a1 4 μ := by
    let D := oneFormProductLowerFamily r
    have hMul : MemLp (fun q => D (dφ q) (aN0 q)) 4 μ :=
      boundedField_memLp (fun q => D (dφ q))
        (D.continuous.comp_aestronglyMeasurable hdφ.aestronglyMeasurable)
        (‖D‖ * B)
        (fun q => (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdφBound q) (norm_nonneg _)))
        aN0 hA0N
    have hMain : MemLp (fun q => φ q • aN1 q) 4 μ :=
      weight_memLp φ hφ.continuous.measurable.aestronglyMeasurable hφBound aN1 hA1N
    exact (memLp_congr_ae (Eventually.of_forall hJetProduct)).mpr (hMain.add hMul)
  have hA04 : MemLp a0 4 μ := by
    let readA (q : P) : JVal r 1 0 :=
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (aRef q)
    have h : MemLp readA 4 μ := by
      have ho : 0+1 ≤ S.order := by have := hS.order_admissible; omega
      have hz : MemLp (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) 4 μ :=
        same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 0 S.order ho aH
      have hw : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
        (Eventually.of_forall hφBound)
      have he : readA =ᵐ[μ] fun q => φ q •
          (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) q := by
        filter_upwards [hAWeighted] with q hq
        have hRead : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aRef q = readA q := by
          simp [CovariantWeakSobolev.weightedTensor,readA,CFCMetricReadout.originalTensorReadout] <;> rfl
        exact hRead.symm.trans hq
      exact (memLp_congr_ae he).2 (hw.smul hz)
    have he : a0 = readA := by
      funext q
      apply PiLp.ext
      intro idx
      simp only [a0, Jt, readA, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self, PiLp.toLp_apply, one_mul] <;> rfl
    exact he.symm ▸ h
  obtain ⟨Kmix, Kdiv, _, _, hPerturbation⟩ :=
    same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value S
  let encX : X ≃ₜ W 0 2 := Homeomorph.setCongr hX
  let F : X →L[ℝ] Jet 2 := X.subtypeL
  have hF (x : X) : F x = (encX x).val := rfl
  let Z0 : X →L[ℝ] Lp (JVal r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 3)
  let Z1 : X →L[ℝ] Lp (JVal r 0 1) 2 μ := originalJetComponent μ F (1 : Fin 3)
  obtain ⟨C₀,hC₀,hC₀bound⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS 0 0
  have hFour (x : X) : eLpNorm (Z0 x) 4 μ ≤ C₀ * ENNReal.ofReal ‖x‖ :=
    hC₀bound 2 (by norm_num) (encX x)
  obtain ⟨Z04,hZ04,_⟩ :=
    original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ Z0 C₀ hC₀ hFour
  obtain ⟨C₁',hC₁',hC₁bound⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS 0 1
  have hFour1 (x : X) : eLpNorm (Z1 x) 4 μ ≤ C₁' * ENNReal.ofReal ‖x‖ :=
    hC₁bound 2 (by norm_num) (encX x)
  obtain ⟨Z14,hZ14,_⟩ :=
    original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ Z1 C₁' hC₁' hFour1
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  let D := CompactExhaustion.choice P
  have hD (n : ℕ) : MeasurableSet (D n) := (D.isCompact n).isClosed.measurableSet
  have hl (j : Fin 2) (n : ℕ) : ∃ T : X →L[ℝ] Lp (JVal r 0 j.val) 2 μ,
      IsCompactOperator T ∧ ∀ x : X, (fun p => T x p) =ᵐ[μ]
        (D n).indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ p) := by
    obtain ⟨Jc,hc,hread⟩ :=
      OriginalScalarLowGraphHasBothActualCompactBodySlots.both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact
        S hS X hX ((fun p : P => p.val) '' D n) ((D.isCompact n).image continuous_subtype_val)
    have he : (fun p : P => p.val) ⁻¹' ((fun p : P => p.val) '' D n) = D n :=
      Set.preimage_image_eq _ Subtype.val_injective
    rw [he] at hread
    exact ⟨Jc j,hc j,hread j⟩
  let C₁ := originalCFCOneFormCommutatorBilinear r b
  let Gd := scalarFirstJetProductLowerFamily r
  let Aₘ (q : P) := Kmix (a0 q)
  let Aδ (q : P) := Kdiv (a1 q)
  have hm : MemLp Aₘ 4 μ :=
    hA04.of_le_mul (c := ‖Kmix‖)
      (Kmix.continuous.comp_aestronglyMeasurable hA04.aestronglyMeasurable)
      (Eventually.of_forall fun q => Kmix.le_opNorm (a0 q))
  have hδ : MemLp Aδ 4 μ :=
    hA1Bound.of_le_mul (c := ‖Kdiv‖)
      (Kdiv.continuous.comp_aestronglyMeasurable hA1Bound.aestronglyMeasurable)
      (Eventually.of_forall fun q => Kdiv.le_opNorm (a1 q))
  have hg := memLp_comp_bounded_right Aₘ (fun q => Gd (dlog q)) hm
    (Gd.continuous.comp_aestronglyMeasurable hdlog.aestronglyMeasurable)
    (‖Gd‖ * B) (Eventually.of_forall fun q =>
      (Gd.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdlogBound q) (norm_nonneg _)))
  obtain ⟨B₀,_,hB₀⟩ := ae_bound_of_memLp_top hA0Bound
  have hq := memLp_comp_bounded_right Aₘ (fun q => C₁ (a0 q)) hm
    (C₁.continuous.comp_aestronglyMeasurable hA04.aestronglyMeasurable)
    (‖C₁‖ * B₀) (by
      filter_upwards [hB₀] with q hq
      exact (C₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))
  have compactPair (H I : Type)
      [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup I] [NormedSpace ℝ I]
      (u v w : P → H →L[ℝ] H) (m : P → I →L[ℝ] H)
      (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) (hw : MemLp w 4 μ) (hm : MemLp m 4 μ)
      (j : X →L[ℝ] Lp H 2 μ) (j' : X →L[ℝ] Lp H 4 μ)
      (k : X →L[ℝ] Lp I 2 μ) (k' : X →L[ℝ] Lp I 4 μ)
      (hj : ∀ x, (fun q => j' x q) =ᵐ[μ] fun q => j x q)
      (hk : ∀ x, (fun q => k' x q) =ᵐ[μ] fun q => k x q)
      (lj : ∀ n, ∃ T : X →L[ℝ] Lp H 2 μ, IsCompactOperator T ∧
        ∀ x, (fun p => T x p) =ᵐ[μ] (D n).indicator (fun p => j x p))
      (lk : ∀ n, ∃ T : X →L[ℝ] Lp I 2 μ, IsCompactOperator T ∧
        ∀ x, (fun p => T x p) =ᵐ[μ] (D n).indicator (fun p => k x p)) :
      ∃ K : X →L[ℝ] Lp H 2 μ, IsCompactOperator K ∧
        ∀ x, ∀ᵐ q ∂μ, K x q =
          u q (j x q) + (2 : ℝ) • (m q (k x q) + v q (j x q)) + w q (j x q) := by
    let ev := ContinuousLinearMap.id ℝ (H →L[ℝ] H)
    let u₄ := hu.toLp u
    let U := ((originalL4L4BilinearToL2 μ ev) u₄).comp j'
    have hp :=
      the_original_fixed_L4_coefficient_compacts_the_same_localized_L2_and_L4_jet
        P μ X (H →L[ℝ] H) H H (fun n => D n) hD
        (fun _ _ hmn => D.subset hmn) D.exists_mem j j' (fun x => (hj x).symm) lj ev u₄
    have hcU : IsCompactOperator U := hp.1
    obtain ⟨V,hcV,hV⟩ := compact_readout_product μ (fun n => D n) hD
      (fun _ _ hmn => D.subset hmn) D.exists_mem j j' (fun x => (hj x).symm) lj v hv
    obtain ⟨W,hcW,hW⟩ := compact_readout_product μ (fun n => D n) hD
      (fun _ _ hmn => D.subset hmn) D.exists_mem j j' (fun x => (hj x).symm) lj w hw
    obtain ⟨M,hcM,hM⟩ := compact_readout_product μ (fun n => D n) hD
      (fun _ _ hmn => D.subset hmn) D.exists_mem k k' (fun x => (hk x).symm) lk m hm
    let B := M + V
    have hB : IsCompactOperator B := hcM.add hcV
    refine ⟨U + (B + B) + W,(hcU.add (hB.add hB)).add hcW,fun x => ?_⟩
    filter_upwards [hp.2.1 x,hu.coeFn_toLp,hV x,hW x,hM x,
      Lp.coeFn_add (M x) (V x),Lp.coeFn_add (B x) (B x),
      Lp.coeFn_add (U x) (B x + B x),Lp.coeFn_add (U x + (B x + B x)) (W x)]
      with q h0 hfield hv' hw' hm' hmv hbb hbu hbw
    change U x q = u₄ q (j x q) at h0
    change u₄ q = u q at hfield
    change V x q = v q (j x q) at hv'
    change W x q = w q (j x q) at hw'
    change M x q = m q (k x q) at hm'
    change B x q = M x q + V x q at hmv
    change (B x + B x) q = B x q + B x q at hbb
    change (U x + (B x + B x)) q = U x q + (B x + B x) q at hbu
    change (U x + (B x + B x) + W x) q = (U x + (B x + B x)) q + W x q at hbw
    change (U x + (B x + B x) + W x) q = _
    rw [hbw,hbu,hbb,hmv,h0,hfield,hv',hw',hm',show (2 : ℝ) = 1 + 1 by norm_num,add_smul,one_smul]
  obtain ⟨Kc,hc,hval⟩ := compactPair Z (JVal r 0 1) Aδ
    (fun q => (Aₘ q).comp (Gd (dlog q))) (fun q => (Aₘ q).comp (C₁ (a0 q))) Aₘ
    hδ hg hq hm Z0 Z04 Z1 Z14 hZ04 hZ14 (hl 0) (hl 1)
  refine ⟨JY.comp L - Kc,Kc,(sub_add_cancel _ _).symm,hc,?_⟩
  have hZeroValue (w : P → ℝ) (T : Tensor 0) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b w T q =
        WithLp.toLp 2 (fun idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0 =>
          w q * (CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b (T q 0)) idx.2) := by
    apply PiLp.ext
    intro idx
    have h := show (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) from Subsingleton.elim _ _
    change w q * CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
    rw [h]
    rfl
  have hRead (T : Tensor 0) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun p => (φ p)⁻¹) T q = (φ q)⁻¹ • coef T q := by
    rw [hZeroValue]
    apply PiLp.ext
    intro idx
    have he := show (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) from Subsingleton.elim _ _
    simp only [coef, PiLp.smul_apply, CFCMetricReadout.originalTensorReadout_full_value,
      PiLp.toLp_apply, he] <;> rfl
  intro c x hx
  let U := c.val.val
  let gradNative := CovariantSobolev.weightedJet ad g Dref.val b (fun q => (φ q)⁻¹)
    (fun q => φ q • U q) 1
  have hBox := hPerturbation model aRef DA U c.val.property.1 φ hφ hNe
  have hGradNative (q : P) : Jt 0 1 U q + scalarFirstJetProductLower r (dlog q) (Jt 0 0 U q) =
      gradNative q := by
    have hg := (hBox q).1
    change gradNative q = _ at hg
    rw [hg]
    apply PiLp.ext
    intro idx
    have hz : (Fin.elim0 : Fin 0 → Fin 4) = 0 := Subsingleton.elim _ _
    change Jt 0 1 U q idx + dlog q (idx.1 (0 : Fin 1)) * Jt 0 0 U q (Fin.elim0,idx.2) = _
    rw [hz]
  have hz0 : (fun q => Z0 x q) =ᵐ[μ] Jt 0 0 U := by
    change (fun q => x.val.ofLp 0 q) =ᵐ[μ] _
    rw [hx]
    exact (c.val.property.2 (0 : Fin 3)).coeFn_toLp
  have hz1 : (fun q => Z1 x q) =ᵐ[μ] Jt 0 1 U := by
    change (fun q => x.val.ofLp 1 q) =ᵐ[μ] _
    rw [hx]
    exact (c.val.property.2 (1 : Fin 3)).coeFn_toLp
  let Wc : Tensor 0 := fun q => φ q • U q
  have hv (q : P) : Aδ q (Jt 0 0 U q) +
      (2 : ℝ) • (Aₘ q (Jt 0 1 U q) + (Aₘ q).comp (Gd (dlog q)) (Jt 0 0 U q)) +
      (Aₘ q).comp (C₁ (a0 q)) (Jt 0 0 U q) =
      (φ q)⁻¹ • coef (Δ Wc) q - (φ q)⁻¹ • coef (Δref Wc) q := by
    have he := (hBox q).2
    change CovariantWeakSobolev.weightedTensor ad g b (fun p => (φ p)⁻¹)
      (Δ Wc - Δref Wc) q =
      Kdiv (a1 q) (Jt 0 0 U q) + (2 : ℝ) • Kmix (a0 q) (gradNative q) +
        Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 U q)) at he
    have hadd : (φ q)⁻¹ • coef (Δ Wc - Δref Wc) q =
        (φ q)⁻¹ • coef (Δ Wc) q - (φ q)⁻¹ • coef (Δref Wc) q := by
      rw [← hRead, ← hRead, ← hRead,hZeroValue,hZeroValue,hZeroValue]
      apply PiLp.ext
      intro i
      let R := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
      change (φ q)⁻¹ * (R (Δ Wc q 0 - Δref Wc q 0)) i.2 =
        (φ q)⁻¹ * (R (Δ Wc q 0)) i.2 - (φ q)⁻¹ * (R (Δref Wc q 0)) i.2
      rw [R.map_sub,PiLp.sub_apply,mul_sub]
    rw [← hadd, ← hRead,he,← hGradNative]
    rw [map_add] <;> rfl
  filter_upwards [hL c x hx,hz0,hz1,hval x,Lp.coeFn_sub (JY (L x)) (Kc x)]
    with q hactual h0 h1 hsum hsub
  change Z0 x q = Jt 0 0 U q at h0
  change Z1 x q = Jt 0 1 U q at h1
  change JY (L x) q = (φ q)⁻¹ • coef (Δ Wc) q at hactual
  change (JY (L x) - Kc x) q = JY (L x) q - Kc x q at hsub
  change (JY (L x) - Kc x) q = (φ q)⁻¹ • coef (Δref Wc) q
  rw [hsub,hactual,hsum,h0,h1,hv]
  exact sub_sub_cancel _ _

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``the_actual_two_reducible_end_operator_differs_compactly_from_the_same_reference, [(``KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots.both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact, 10),
      (``ae_bound_of_memLp_top, 7),
      (``memLp_comp_bounded_right, 18),
      (``compact_readout_product, 23),
      (``boundedField_memLp, 6),
      (``weight_memLp, 5),
      (``nativeOneFormJetProduct, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_positive_full_axis_scalar_has_native_body_coefficients, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_actual_normalized_weight_coefficients_measurable_bounded, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_raw_actual_Sobolev_higher_jet_memLp_four, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_raw_actual_Sobolev_higher_jet_L4_bound, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_L2_clm_with_global_L4_bound_has_same_value_L4_clm, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound, 9),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets.same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets.same_smooth_normalized_physical_value_has_all_its_actual_closure_jets, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets.the_original_fixed_L4_coefficient_compacts_the_same_localized_L2_and_L4_jet, 26),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.scalarFirstJetProductLowerFamily, 1)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3105 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3105 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3105_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3105 unexpected axioms {decl} {axs}"
    logInfo m!"B3105_STD3 {decl} {axs}"

#print axioms the_actual_two_reducible_end_operator_differs_compactly_from_the_same_reference
end KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation
