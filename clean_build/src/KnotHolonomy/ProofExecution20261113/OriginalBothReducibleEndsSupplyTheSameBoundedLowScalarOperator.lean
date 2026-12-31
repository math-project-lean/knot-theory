import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDScalarLaplacianPerturbationInActualCFCJets
open OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) originalLowComplementOpenBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private oneFormProductLowerFamily boundedField_memLp weight_memLp nativeOneFormJetProduct from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator

namespace KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsSupplyTheSameBoundedLowScalarOperator

universe u
local instance fourLpNormedFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

private def oneCoordinate {β : Fin 1 → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)] :
    β 0 →L[ℝ] PiLp 2 β :=
  let f : β 0 →ₗ[ℝ] PiLp 2 β :=
    { toFun := fun w => PiLp.single 2 (0 : Fin 1) (β := β) w
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        obtain rfl := Fin.eq_zero i
        simp only [PiLp.add_apply,PiLp.single_eq_same]
      map_smul' := by
        intro a x
        apply PiLp.ext
        intro i
        obtain rfl := Fin.eq_zero i
        simp only [PiLp.smul_apply,PiLp.single_eq_same,RingHom.id_apply] }
  f.mkContinuous 1 (by
    intro x
    change ‖PiLp.single 2 (0 : Fin 1) (β := β) x‖ ≤ 1 * ‖x‖
    rw [PiLp.norm_single,one_mul])

theorem the_same_two_reducible_ends_supply_the_actual_bounded_low_scalar_operator :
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
  ∃ L : X →L[ℝ] Y, ∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
    zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q
:= by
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
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ
  letI : BorelSpace P := ⟨rfl⟩
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref degree k
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  let Phys := fun (p k : ℕ) (w : P → ℝ) (x : W p k) (c : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k w x c
  let Δref := scalarNativeDeltaCore E J g Aref Dref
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
  let a1Lp := hA1Bound.toLp a1
  obtain ⟨Kmix, Kdiv, _, _, hPerturbation⟩ :=
    same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value S
  let encX : X ≃ₜ W 0 2 := Homeomorph.setCongr hX
  let F : X →L[ℝ] Jet 2 := X.subtypeL
  have hF (x : X) : F x = (encX x).val := rfl
  let Z0 : X →L[ℝ] Lp (JVal r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 3)
  let Z1 : X →L[ℝ] Lp (JVal r 0 1) 2 μ := originalJetComponent μ F (1 : Fin 3)
  let Z2 : X →L[ℝ] Lp (JVal r 0 2) 2 μ := originalJetComponent μ F (2 : Fin 3)
  obtain ⟨C₀,hC₀,hC₀bound⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS 0 0
  have hFour (x : X) : eLpNorm (Z0 x) 4 μ ≤ C₀ * ENNReal.ofReal ‖x‖ :=
    hC₀bound 2 (by norm_num) (encX x)
  obtain ⟨Z04,hZ04,_⟩ :=
    original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ Z0 C₀ hC₀ hFour
  have hJet (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T)
      (hXT : Phys 0 2 φ (encX x) T) (j : Fin 3) :
      (fun q : P => originalJetComponent μ F j x q) =ᵐ[μ] Jt 0 j.val (normalize 0 T) := by
    have hj := (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 0 2
      φ hφ hPos (encX x) T hT hXT j).1
    rw [originalJetComponent_value, hF]
    exact hj
  have hJ04 (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T)
      (hXT : Phys 0 2 φ (encX x) T) :
      (fun q : P => Z04 x q) =ᵐ[μ] Jt 0 0 (normalize 0 T) :=
    (hZ04 x).trans
      (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 0 2
        φ hφ hPos (encX x) T hT hXT (0 : Fin 3)).1
  obtain ⟨GradLow, _, hGradLow⟩ := actual_bounded_first_jet_lower_L2_operator μ r dlog hdlog B hB.le hdlogBound
  obtain ⟨RefFirst, _, hRefFirst⟩ :=
    actual_bounded_first_jet_metric_contraction_L2_operator μ r dlog hdlog B hB.le hdlogBound
  obtain ⟨RefZero, _, hRefZero⟩ := bounded_real_scalar_L2_multiplier μ (F := JVal r 0 0)
    zeroth hzeroth (4*B) (mul_nonneg (by norm_num) hB.le) hzerothBound
  let trace := scalarSecondJetTrace r
  let ref2 := (trace.compLpL 2 μ).comp Z2
  let ref1 := RefFirst.comp Z1
  let ref0 := RefZero.comp Z0
  let Nref := ref2 + ref1 + ref0
  obtain ⟨Mix, hMix⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    μ Kmix a0 hA0Bound
  let C₁ := originalCFCOneFormCommutatorBilinear r b
  obtain ⟨QuadInner, hQuadInner⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    μ C₁ a0 hA0Bound
  let Grad := Z1 + GradLow.comp Z0
  let Div := originalL4L4BilinearToL2 μ Kdiv a1Lp
  let pertD := Div.comp Z04
  let pertM := Mix.comp Grad
  let pertQ := Mix.comp (QuadInner.comp Z0)
  let Npert := pertD + (2 : ℝ) • pertM + pertQ
  let qnorm (T : Tensor 0) := Jt 0 0 (normalize 0 T)
  let Difference (T : Tensor 0) : Tensor 0 := Δ T - Δref T
  have hRefRead (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T)
      (hXT : Phys 0 2 φ (encX x) T) :
      (fun q : P => Nref x q) =ᵐ[μ] qnorm (Δref T) := by
    filter_upwards [trace.coeFn_compLpL (Z2 x), hRefFirst (Z1 x), hRefZero (Z0 x),
      hJet x T hT hXT (0 : Fin 3), hJet x T hT hXT (1 : Fin 3), hJet x T hT hXT (2 : Fin 3),
      Lp.coeFn_add (ref2 x) (ref1 x), Lp.coeFn_add (ref2 x + ref1 x) (ref0 x)]
      with q h2 h1 h0 hz0 hz1 hz2 hsum1 hsum2
    change (ref2 x + ref1 x + ref0 x) q = qnorm (Δref T) q
    change (ref2 x + ref1 x + ref0 x) q = (ref2 x + ref1 x) q + ref0 x q at hsum2
    change (ref2 x + ref1 x) q = ref2 x q + ref1 x q at hsum1
    rw [hsum2, hsum1]
    change (trace.compLpL 2 μ (Z2 x)) q + RefFirst (Z1 x) q + RefZero (Z0 x) q = _
    change Z0 x q = Jt 0 0 (normalize 0 T) q at hz0
    change Z1 x q = Jt 0 1 (normalize 0 T) q at hz1
    change Z2 x q = Jt 0 2 (normalize 0 T) q at hz2
    rw [h2, h1, h0, hz2, hz1, hz0]
    have h := original_weight_conjugated_delta_coefficient_identity E J g Aref Dref φ hφ hNe
      (normalize 0 T) (hNormalizeSmooth 0 T hT) q
    rw [hRecover 0 T] at h
    exact h.symm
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
  have hNormValue (T : Tensor 0) (q : P) :
      qnorm T q = CovariantWeakSobolev.weightedTensor ad g b (fun p => (φ p)⁻¹) T q := by
    have h := congrFun (original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref (normalize 0 T)) q
    change qnorm T q = _ at h
    rw [h, hZeroValue, hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
    change 1 * (R ((φ q)⁻¹ • T q 0)) idx.2 = (φ q)⁻¹ * (R (T q 0)) idx.2
    rw [one_mul, R.map_smul]
    rfl
  have hPertRead (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T)
      (hXT : Phys 0 2 φ (encX x) T) :
      (fun q : P => Npert x q) =ᵐ[μ] qnorm (Difference T) := by
    let U := normalize 0 T
    let gradNative := CovariantSobolev.weightedJet ad g Dref.val b (fun q => (φ q)⁻¹)
      (fun q => φ q • U q) 1
    have hBox := hPerturbation model aRef DA U (hNormalizeSmooth 0 T hT) φ hφ hNe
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
    have hGrad (x : X) :
        (fun q : P => Grad x q) =ᵐ[μ] (fun q => Z1 x q + scalarFirstJetProductLower r (dlog q) (Z0 x q)) := by
      filter_upwards [Lp.coeFn_add (Z1 x) (GradLow (Z0 x)), hGradLow (Z0 x)] with q hs hlow
      change (Z1 x + GradLow (Z0 x)) q = _
      change (Z1 x + GradLow (Z0 x)) q = Z1 x q + GradLow (Z0 x) q at hs
      rw [hs, hlow]
    filter_upwards [hJet x T hT hXT (0 : Fin 3), hJet x T hT hXT (1 : Fin 3), hJ04 x T hT hXT,
      originalL4L4BilinearToL2_has_actual_ae_value μ Kdiv a1Lp (Z04 x), hA1Bound.coeFn_toLp,
      hMix (Grad x), hMix (QuadInner (Z0 x)), hQuadInner (Z0 x), hGrad x,
      Lp.coeFn_smul (2 : ℝ) (pertM x), Lp.coeFn_add (pertD x) ((2 : ℝ) • pertM x),
      Lp.coeFn_add (pertD x + (2 : ℝ) • pertM x) (pertQ x)]
      with q hz0 hz1 hz04 hd ha1 hm hq hi hg hsm hs1 hs2
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q = _
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q =
      (pertD x + (2 : ℝ) • pertM x) q + pertQ x q at hs2
    change (pertD x + (2 : ℝ) • pertM x) q = pertD x q + ((2 : ℝ) • pertM x) q at hs1
    change ((2 : ℝ) • pertM x) q = (2 : ℝ) • pertM x q at hsm
    change Z0 x q = Jt 0 0 U q at hz0
    change Z1 x q = Jt 0 1 U q at hz1
    change pertD x q = Kdiv (a1Lp q) (Z04 x q) at hd
    change pertM x q = Kmix (a0 q) (Grad x q) at hm
    change pertQ x q = Kmix (a0 q) (QuadInner (Z0 x) q) at hq
    rw [hs2, hs1, hsm, hd, ha1, hz04, hm, hq, hg, hi, hz0, hz1, hGradNative, hNormValue]
    have he := (hBox q).2
    change CovariantWeakSobolev.weightedTensor ad g b (fun p => (φ p)⁻¹)
      (Difference (fun q => φ q • U q)) q =
      Kdiv (a1 q) (Jt 0 0 U q) + (2 : ℝ) • Kmix (a0 q) (gradNative q) +
        Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 U q)) at he
    exact he.symm.trans (congrArg (fun U₀ =>
      CovariantWeakSobolev.weightedTensor ad g b (fun p => (φ p)⁻¹) (Difference U₀) q)
      (hRecover 0 T))
  let read0 (T : Tensor 0) : P → JVal r 0 0 :=
    CovariantWeakSobolev.weightedTensor ad g b (fun _ : P => 1) T
  have hScalarMult (d : P → ℝ) (T : Tensor 0) (q : P) :
      read0 (fun p => d p • T p) q = d q • read0 T q := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ : P => 1) (fun p => d p • T p) q =
      d q • CovariantWeakSobolev.weightedTensor ad g b (fun _ : P => 1) T q
    rw [hZeroValue, hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
    change 1 * (R (d q • T q 0)) idx.2 = d q * (1 * (R (T q 0)) idx.2)
    simp only [one_mul, R.map_smul, PiLp.smul_apply]
    rfl
  have hJetRead0 (T : Tensor 0) : Jt 0 0 T = read0 T :=
    original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref T
  let InCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let core (c : InCore) := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)
  let corePhys (c : InCore) : Tensor 0 := fun q => φ q • c.val.val q
  have hCoreSmooth (c : InCore) : CovariantSobolev.SmoothTensor ad (corePhys c) :=
    original_smooth_scalar_mul_tensor E J φ hφ 0 c.val.val c.val.property.1
  have hCoreReal (c : InCore) : Phys 0 2 φ (encX (core c)) (corePhys c) := by
    have he : encX (core c) = ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c :=
      encX.apply_symm_apply _
    change read0 (corePhys c) =ᵐ[μ] (fun q => φ q •
      (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 2 (encX (core c))) q)
    rw [he]
    filter_upwards [(c.val.property.2 (0 : Fin 3)).coeFn_toLp] with q hq
    change ((ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 2
      (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)) q) = Jt 0 0 c.val.val q at hq
    change read0 (fun p => φ p • c.val.val p) q = _
    rw [hScalarMult, hq, hJetRead0]
  have hDense : DenseRange core := original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  let N := Nref + Npert
  have hTotal (c : InCore) : (fun q => N (core c) q) =ᵐ[μ] qnorm (Δ (corePhys c)) := by
    filter_upwards [Lp.coeFn_add (Nref (core c)) (Npert (core c)),
        hRefRead _ _ (hCoreSmooth c) (hCoreReal c),
        hPertRead _ _ (hCoreSmooth c) (hCoreReal c)] with q hs hr hp
    change (Nref (core c) + Npert (core c)) q = _
    change (Nref (core c) + Npert (core c)) q = Nref (core c) q + Npert (core c) q at hs
    rw [hs,hr,hp,hNormValue,hNormValue,hNormValue,hZeroValue,hZeroValue,hZeroValue]
    apply PiLp.ext
    intro i
    let R := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
    change (φ q)⁻¹ * (R (Δref (corePhys c) q 0)) i.2 +
      (φ q)⁻¹ * (R (Δ (corePhys c) q 0 - Δref (corePhys c) q 0)) i.2 =
      (φ q)⁻¹ * (R (Δ (corePhys c) q 0)) i.2
    rw [R.map_sub,PiLp.sub_apply,mul_sub]
    abel
  let pack : Lp Z 2 μ →L[ℝ] Jet 0 := oneCoordinate (β := fun k : Fin 1 => Lp (JVal r 0 k.val) 2 μ)
  have hcoreY (c : InCore) : pack (N (core c)) ∈ Y := by
    have hL : MemLp (qnorm (Δ (corePhys c))) 2 μ :=
      (memLp_congr_ae (hTotal c)).mp (Lp.memLp (N (core c)))
    have hNormalized :=
      hNormalizeSmooth 0 _ (original_scalar_native_delta_core_smooth E J g A DA _ (hCoreSmooth c))
    obtain ⟨w,_,_,_,hw,_,_,_⟩ :=
      the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure S
        (normalize 0 (Δ (corePhys c))) hNormalized hL
    have h0 : pack (N (core c)) = w.val := by
      apply PiLp.ext
      intro i
      obtain rfl := Fin.eq_zero i
      change PiLp.single 2 (0 : Fin 1) (β := fun k => Lp (JVal r 0 k.val) 2 μ)
          (N (core c)) 0 = ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 w
      rw [PiLp.single_eq_same,hw]
      exact Lp.ext ((hTotal c).trans hL.coeFn_toLp.symm)
    rw [h0]
    exact show w.val ∈ (Y : Set (Jet 0)) from hY.symm ▸ w.property
  have hclosed : IsClosed (Y : Set (Jet 0)) := by
    rw [hY]
    exact isClosed_closure
  have hall (x : X) : (pack.comp N) x ∈ Y := by
    apply closure_minimal (s := Set.range core) ?_ (hclosed.preimage (pack.comp N).continuous) (hDense x)
    rintro z ⟨c,rfl⟩
    exact hcoreY c
  refine ⟨(pack.comp N).codRestrict Y hall,?_⟩
  intro c x hx
  have hx' : x = core c := Subtype.ext hx
  subst x
  have hread : zeroY ((pack.comp N).codRestrict Y hall (core c)) = N (core c) :=
    PiLp.single_eq_same (β := fun k : Fin 1 => Lp (JVal r 0 k.val) 2 μ) 2 0 _
  rw [hread]
  filter_upwards [hTotal c] with q hq
  change N (core c) q = _
  rw [hq,hNormValue]
  change CovariantWeakSobolev.weightedTensor ad g b (fun p => (φ p)⁻¹) (Δ (corePhys c)) q =
    (φ q)⁻¹ • (CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (Δ (corePhys c) q))
  apply PiLp.ext
  intro idx
  simp only [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value,
    PiLp.toLp_apply, PiLp.smul_apply] <;> rfl

end KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsSupplyTheSameBoundedLowScalarOperator
