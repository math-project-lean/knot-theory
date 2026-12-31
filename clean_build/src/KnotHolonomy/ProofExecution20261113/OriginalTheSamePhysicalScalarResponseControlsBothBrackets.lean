import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJetsIndependent
import KnotHolonomy.ProofExecution20261113.OriginalBothBilinearOrdersUseTheSamePhysicalScalarRead
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDActualNativeReferenceGradientAndCodifferential
open OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private both_weight_oneform from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalScalarResponseControlsBothBrackets

universe u

private theorem scalar_tower
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  let X := originalNativeSobolevSubmodule S
  let DSpace := ∀ k : ℕ, X 0 (k+1) →L[ℝ] X 1 k
  ∀ D : DSpace,
    (∀ k, ‖D k‖ ≤ 1) →
    (∀ k (x : X 0 (k+1)), ‖x‖ ≤ ‖x.val 0‖ + ‖D k x‖) →
    (∀ k (x : X 0 (k+1)), ∀ᵐ q ∂S.measure,
      (D k x).val 0 q = x.val (⟨1,by omega⟩ : Fin (k+1+1)) q) →
  ∀ (j : X 0 5 →L[ℝ] X 0 4) (Y g : X 0 5 →L[ℝ] X 1 3),
    (∀ x, D 3 (j x) = Y x + g x) →
    (∀ k : ℕ, k ≤ 3 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X 0 5) (w : X 0 k) (z : X 1 k),
        w.val 0 = (j x).val 0 → z.val 0 = (g x).val 0 → ‖z‖ ≤ C * ‖w‖) →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (∀ x, ‖j x‖ ≤ A * (‖(j x).val 0‖ + ‖Y x‖)) ∧
      (∀ x, ‖Y x‖ ≤ B * ‖j x‖) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro X DSpace D hD hNorm hRead j Y g hFirst hg
  let drop (p k l : ℕ) (h : k ≤ l) : X p l →L[ℝ] X p k :=
    ((actualOriginalJetRestriction S p k l h).comp (X p l).subtypeL).codRestrict
      (X p k) (fun v => actual_original_jet_restriction_maps_sobolev_set S p k l h v.val v.property)
  have hd (p k l : ℕ) (h : k ≤ l) (v : X p l) : (drop p k l h v).val 0 = v.val 0 := by
    change actualOriginalJetRestriction S p k l h v.val 0 = _
    rw [actual_original_jet_restriction_value]
    rfl
  have h0 (k : ℕ) (hk : k ≤ 3) (x : X 0 5) :
      (D k (drop 0 (k+1) 4 (Nat.succ_le_succ hk) (j x))).val 0 = (D 3 (j x)).val 0 := by
    have e :
        (drop 0 (k+1) 4 (Nat.succ_le_succ hk) (j x)).val (⟨1,by omega⟩ : Fin (k+1+1)) =
        (j x).val 1 := by
      change actualOriginalJetRestriction S 0 (k+1) 4 (Nat.succ_le_succ hk) (j x).val
        (⟨1,by omega⟩ : Fin (k+1+1)) = _
      rw [actual_original_jet_restriction_value]
      rfl
    apply Lp.ext
    filter_upwards [hRead k (drop 0 (k+1) 4 (Nat.succ_le_succ hk) (j x)),hRead 3 (j x)]
      with q hq hq'
    exact hq.trans ((congrArg (fun t : Lp (OriginalASDRegularSourcePRO002RealizationDifferentialRows.NativeCoordinate 1) 2 S.measure => t q) e).trans hq'.symm)
  let base := fun x : X 0 5 => ‖(j x).val 0‖ + ‖Y x‖
  have rise (k : ℕ) (hk : k ≤ 4) :
      ∃ c : ℝ, 0 < c ∧ ∀ x, ‖drop 0 k 4 hk (j x)‖ ≤ c * base x := by
    induction k with
    | zero =>
      refine ⟨1,one_pos,?_⟩
      intro x
      let v := drop 0 0 4 hk (j x)
      have he : ‖v‖ = ‖v.val 0‖ := by
        have hi : ⟪v,v⟫_ℝ = ⟪v.val 0,v.val 0⟫_ℝ := by
          change ⟪v.val,v.val⟫_ℝ = _
          rw [PiLp.inner_apply,Fin.sum_univ_one]
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
        exact le_antisymm (le_of_sq_le_sq hi.le (norm_nonneg _))
          (le_of_sq_le_sq hi.ge (norm_nonneg _))
      change ‖v‖ ≤ _
      rw [he,show v.val 0 = (j x).val 0 from hd 0 0 4 hk _,one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    | succ k ih =>
      have h3 : k ≤ 3 := by omega
      obtain ⟨c,hc,hc'⟩ := ih (by omega)
      obtain ⟨C,hC,hBound⟩ := hg k h3
      let R := drop 1 k 3 h3
      refine ⟨1 + C*c + ‖R‖,by positivity,?_⟩
      intro x
      let v := drop 0 (k+1) 4 hk (j x)
      let z := D k v - R (Y x)
      have ez : z.val 0 = (g x).val 0 := by
        change (D k (drop 0 (k+1) 4 hk (j x))).val 0 - (drop 1 k 3 h3 (Y x)).val 0 = _
        rw [h0 k h3,hd,hFirst]
        change ((Y x).val 0 + (g x).val 0) - (Y x).val 0 = _
        exact add_sub_cancel_left _ _
      have hz := (hBound x (drop 0 k 4 (by omega) (j x)) z (hd 0 k 4 (by omega) (j x)) ez).trans
        (mul_le_mul_of_nonneg_left (hc' x) hC)
      have hr := (R.le_opNorm (Y x)).trans
        (mul_le_mul_of_nonneg_left
          (show ‖Y x‖ ≤ base x from le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
      have hf : ‖v.val 0‖ ≤ base x := by
        rw [show v.val 0 = (j x).val 0 from hd 0 (k+1) 4 hk (j x)]
        exact le_add_of_nonneg_right (norm_nonneg _)
      have htriangle : ‖D k v‖ ≤ ‖z‖ + ‖R (Y x)‖ := by
        simpa only [z,sub_add_cancel] using norm_add_le z (R (Y x))
      exact (hNorm k v).trans (by linarith only [hf,htriangle,hz,hr])
  obtain ⟨A,hA,ha⟩ := rise 4 le_rfl
  obtain ⟨C,hC,hc⟩ := hg 3 le_rfl
  let R := drop 0 3 4 (by decide)
  refine ⟨A,1+C*‖R‖,hA,by positivity,?_,?_⟩
  · intro x
    have h : drop 0 4 4 le_rfl (j x) = j x := by
      let enc (u : X 0 4) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 4 := ⟨u.val,u.property⟩
      have hh : enc (drop 0 4 4 le_rfl (j x)) = enc (j x) :=
        AdjointZeroJetFaithfulness.zeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 4 hGeom.volume (hd 0 4 4 le_rfl (j x))
      exact Subtype.ext (congrArg Subtype.val hh)
    exact (congrArg norm h.symm).le.trans (ha x)
  · intro x
    have hg' := (hc x (R (j x)) (g x) (hd 0 3 4 (by decide) _) rfl).trans
      (mul_le_mul_of_nonneg_left (R.le_opNorm (j x)) hC)
    have hd' : ‖D 3 (j x)‖ ≤ ‖j x‖ := ((D 3).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hD 3) (norm_nonneg _)).trans_eq (one_mul _))
    have ht : ‖Y x‖ ≤ ‖D 3 (j x)‖ + ‖g x‖ := by
      have he : D 3 (j x) - g x = Y x := by rw [hFirst,add_sub_cancel_right]
      exact (congrArg norm he.symm).le.trans (norm_sub_le (D 3 (j x)) (g x))
    linarith only [hg',hd',ht]

private theorem fixed_high_background
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  let Tan := TangentSpace (𝓡 4) (M := P)
  let X := originalNativeSobolevSubmodule S
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ region : Bool → Set P, (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ a : X 1 4, ∃ b : X 1 4, ∀ᵐ q ∂S.measure, b.val 0 q = S.weight q • a.val 0 q := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro Tan X hReg hTan region hOpen hRegion a
  have hLift :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg
  obtain ⟨M,hc,hm⟩ :=
    both_weight_oneform S hGeom 4 4 le_rfl hLift.2.2.1 hTan region hOpen hRegion hReg
  let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 4
  have hX : (X 1 4 : Set (ASDDomains.JetSpace S.measure 1 4)) = closure (range jet) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 4
  have hb := maps_core_closure M jet jet hX hX
    (fun u => ⟨(hc u).choose,(hc u).choose_spec.1⟩) a
  exact ⟨⟨M a.val,hb⟩,hm _ hX a⟩

theorem scalar_response :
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
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (aH : X 1 4), WPhys 1 4 aH β →
  let FirstA := fun (t : Tensor 0) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3)
    (d : X 0 5 →L[ℝ] X 1 4) (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q ∂μ, (ι a).val 0 q = φ q • a.val 0 q) →
    (∀ (u : Core 0 5) (x : X 0 5), x.val = jet 0 5 u →
      let f := fun q => φ q • u.val.val q;
      ∀ hf : CovariantSobolev.SmoothTensor ad f, WPhys 1 4 (d x) (FirstA f hf)) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a) t ∧
        ∀ (q : P) (w : Tan q), t q ![w] = Br q (f q 0) (v q ![w])) →
  P →
  (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ region : Bool → Set P, (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∃ (j : X 0 5 →L[ℝ] X 0 4) (K₀ : X 0 5 →L[ℝ] X 1 3 →L[ℝ] X 1 3),
    (∀ x, ∀ᵐ q ∂μ, (j x).val 0 q = φ q • x.val 0 q) ∧
    (∀ x a, ι (K x a) = K₀ x (ι a)) ∧
    ∃ A Cd Ck Cl : ℝ, 0 < A ∧ 0 < Cd ∧ 0 < Ck ∧ 0 < Cl ∧
      (∀ x, ‖j x‖ ≤ A * (‖(j x).val 0‖ + ‖ι (d x)‖)) ∧
      (∀ x, ‖ι (d x)‖ ≤ Cd * ‖j x‖) ∧
      (∀ x, ‖K x‖ ≤ Ck * ‖j x‖) ∧
      (∀ x, ‖K₀ x‖ ≤ Cl * ‖j x‖) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    Br φ hReg β DA aH hβ FirstA ι d K hι hd hK q₀
    hTan region hOpen hRegion
  obtain ⟨D,hD,hNorm,hRead,j,hj,hjD⟩ :=
    OriginalThePhysicalScalarPairLiftsToFourJetsIndependent.scalar_rows_and_weight
      S hGeom hReg β DA aH hβ ι d K hι hd hK
  obtain ⟨b,hb'⟩ := fixed_high_background S hGeom hReg hTan region hOpen hRegion aH
  obtain ⟨⟨⟨H,hH⟩,hProfile⟩,C,hC,hHigh⟩ :=
    OriginalBothBilinearOrdersUseTheSamePhysicalScalarRead.both_bilinear_orders
      S hGeom hReg ι j K hι hj hK q₀
  have hlow := hProfile aH b hb'
  let Y := ι.comp d
  let g₁ := ι.comp (K.flip aH)
  have he (x : X 0 5) : D 3 (j x) = Y x + g₁ x := by
    exact (hjD x).trans (map_add ι (d x) (K x aH))
  obtain ⟨A,B,hA,hB,hup,hdown⟩ :=
    scalar_tower S hGeom D hD hNorm hRead j Y g₁ he hlow
  have bound_low (U V : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V) :
      ∃ Cl : ℝ, 0 < Cl ∧ ∀ z : U, ‖L z‖ ≤ Cl * ‖z‖ := by
    refine ⟨‖L‖ + 1, by positivity, ?_⟩
    intro z
    exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  obtain ⟨Cl,hCl,hLow⟩ := bound_low (X 0 4) (X 1 3 →L[ℝ] X 1 3) H
  refine ⟨j,H.comp j,hj,hH,A,B,C+1,Cl,hA,hB,by positivity,hCl,hup,hdown,?_,?_⟩
  · intro x
    exact (hHigh x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  · intro x
    exact hLow (j x)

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
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (aH : X 1 4), WPhys 1 4 aH β →
  let FirstA := fun (t : Tensor 0) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3)
    (d : X 0 5 →L[ℝ] X 1 4) (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q ∂μ, (ι a).val 0 q = φ q • a.val 0 q) →
    (∀ (u : Core 0 5) (x : X 0 5), x.val = jet 0 5 u →
      let f := fun q => φ q • u.val.val q;
      ∀ hf : CovariantSobolev.SmoothTensor ad f, WPhys 1 4 (d x) (FirstA f hf)) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a) t ∧
        ∀ (q : P) (w : Tan q), t q ![w] = Br q (f q 0) (v q ![w])) →
  P →
  (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ region : Bool → Set P, (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∃ (j : X 0 5 →L[ℝ] X 0 4) (K₀ : X 0 5 →L[ℝ] X 1 3 →L[ℝ] X 1 3),
    (∀ x, ∀ᵐ q ∂μ, (j x).val 0 q = φ q • x.val 0 q) ∧
    (∀ x a, ι (K x a) = K₀ x (ι a)) ∧
    ∃ A Cd Ck Cl : ℝ, 0 < A ∧ 0 < Cd ∧ 0 < Ck ∧ 0 < Cl ∧
      (∀ x, ‖j x‖ ≤ A * (‖(j x).val 0‖ + ‖ι (d x)‖)) ∧
      (∀ x, ‖ι (d x)‖ ≤ Cd * ‖j x‖) ∧
      (∀ x, ‖K x‖ ≤ Ck * ‖j x‖) ∧
      (∀ x, ‖K₀ x‖ ≤ Cl * ‖j x‖) := scalar_response.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalScalarResponseControlsBothBrackets
