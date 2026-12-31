import KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

/- The codomain of the measure map also reduces to the exact underlying
   open subtype. Keep its measurable structure literally borel P there. -/
local instance (priority := high) originalProfileComplementOpenBorel35
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private compact_support_subset_Ioo from KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
open private incoming_off_axis_point closed_original_ambient_tail from KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
open private positiveEndPair openEndMap_eq_endPair compact_actual_end_band from KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
open private profile_smoothOn_cover from KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
open private ambient_cutoff_tensor_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
open private originalNativeAdjoint_difference_on_smoothSection from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
universe u

/- Use the actual open-end inverse, not a global height presumed smooth.
   The closed tail keeps every extension away from the core seam. -/
theorem extendEndProfile {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (a b : ℝ) (ha : 1 < a)
    (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hz : ∀ t ∉ Ioo a b, ψ t = 0) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    let em := ASDGeometry.openEndMap (d := disk) e;
    let Ω := em '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
    ∃ w : Completion.Ambient disk → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w ∧ tsupport w ⊆ Ω ∧
      (∀ z, w (em z) = ψ z.2.val) ∧
      ∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ x ∉ Kc, w x = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro em Ω
  classical
  obtain ⟨p₀,_⟩ := incoming_off_axis_point G
  let z₀ : UnitS3 × Completion.PositiveTime := (p₀,⟨2,by change (0 : ℝ) < 2; norm_num⟩)
  obtain ⟨E,hValue,hSource,_,hSmooth⟩ :=
    original_actual_open_end_has_smooth_inverse_coordinates G e z₀
  let w := E.target.indicator (fun x => ψ (E.symm x).2.val)
  have hSrc (z : UnitS3 × Completion.PositiveTime) : z ∈ E.source := by
    rw [hSource]
    exact mem_univ z
  have hRead (z : UnitS3 × Completion.PositiveTime) : w (em z) = ψ z.2.val := by
    change w (ASDGeometry.openEndMap (d := disk) e z) = _
    rw [← hValue z]
    simp only [w,indicator_of_mem (E.map_source (hSrc z)),E.left_inv (hSrc z)]
  let tail := em '' {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val}
  have hClosed : IsClosed tail := closed_original_ambient_tail e a (zero_lt_one.trans ha)
  have hZero (x : Completion.Ambient disk) (hx : x ∉ tail) : w x = 0 := by
    by_cases ht : x ∈ E.target
    · simp only [w, indicator_of_mem ht]
      apply hz
      intro hh
      exact hx ⟨E.symm x,hh.1.le,(hValue _).symm.trans (E.right_inv ht)⟩
    · exact indicator_of_notMem ht _
  have hSupport : tsupport w ⊆ tail := by
    apply closure_minimal _ hClosed
    intro x hx
    by_contra hn
    exact (mem_support.mp hx) (hZero x hn)
  refine ⟨w,?_,?_,hRead,_,compact_actual_end_band disk b,?_⟩
  · intro x
    by_cases ht : x ∈ E.target
    · have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
          (fun z : UnitS3 × Completion.PositiveTime => z.2.val) :=
        (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
      have hstep := hd.contMDiff.contMDiffAt.comp x (htime.contMDiffAt.comp x (hSmooth x ht))
      apply hstep.congr_of_eventuallyEq
      have hnear : ∀ᶠ y in 𝓝 x, y ∈ E.target := E.open_target.mem_nhds ht
      exact hnear.mono fun y hy => indicator_of_mem hy _
    · have hxt : x ∉ tail := by
        rintro ⟨z,_,rfl⟩
        have hh := E.map_source (hSrc z)
        rw [hValue z] at hh
        exact ht hh
      have hnear : ∀ᶠ y in 𝓝 x, y ∉ tail := hClosed.isOpen_compl.mem_nhds hxt
      exact contMDiffAt_const.congr_of_eventuallyEq (hnear.mono hZero)
  · intro x hx
    obtain ⟨z,hz',he⟩ := hSupport hx
    exact ⟨z,ha.trans_le hz',he⟩
  · intro x hx
    by_cases hs : x ∈ tail
    · obtain ⟨z,_,rfl⟩ := hs
      rw [hRead]
      apply hz
      intro ht
      exact hx (Or.inr ⟨positiveEndPair disk e z,ht.2.le,(openEndMap_eq_endPair disk e z).symm⟩)
    · exact hZero x hs

theorem the_same_original_axis_supplies_every_dual_cartan_time_profile :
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
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
    (∀ q : P, ‖coef j q‖ = 1) ∧ (∀ q : P, DA.val (fun z => j z 0) q = 0) ∧
    (∀ (e : Bool) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ timeSet →
      ∃ f : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ tsupport f ⊆ R e ∧
        (∀ q ∈ R e, f q = η (height q.val)) ∧
        let v : T := fun p => (φ p)⁻¹ • (f p • j p);
        (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → v q = 0) ∧
        CovariantSobolev.SmoothTensor ad v ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v) ∧
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ (L : X →L[ℝ] Y) (col : Bool → ℝ →L[ℝ] Y),
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
  let dual := fun (y : Y) (p : P) => (φ p)⁻¹ • zeroY y p;
  ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P),
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), height (cyl e p).val.val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    let raw := fun (y : Y) (e : Bool) (t : Time) =>
      ∫ x : Base e, inner ℝ (dual y (cyl e (x,t)).val) (coef j (cyl e (x,t)).val) ∂baseVol e;
    ∀ y : Y, y ∈ L.rangeᗮ →
      ∃ a : Bool → ℝ,
        (∀ e, ∀ᵐ t ∂timeVol, raw y e t = a e + inner ℝ y (col e 1) * (t.val - 1)) ∧
        ((∀ e, inner ℝ y (col e 1) = 0) → ∀ e, ∀ᵐ t ∂timeVol, raw y e t = a e) := by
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
  intro E J g Aref Dref b ad hG Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro timeSet Time Base Cyl baseVol timeVol cylVol endMap height domain R χ T coef φ Core coreJet Native Jet
  intro hWeight X Y hX hY zeroY β A DA j hj hOrb hj0 hCom
  letI : BorelSpace P := ⟨rfl⟩
  have hcoef (q : P) : ‖coef j q‖ = 1 := by
    rw [← hj0 q]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e (j q)).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖j q v‖ ^ 2) (Subsingleton.elim _ _)
  have hpar (q : P) : DA.val (fun p => j p 0) q = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.zero_apply]
    apply Subtype.ext
    let U := ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
    let B := ASDAdjoint.AdjointFiber.toEnd _ (β q (fun _ => v))
    let ξ : ASDAdjoint.Section E := fun p => j p 0
    have hd : ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ q v) -
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val ξ q v) = B.comp U - U.comp B :=
      originalNativeAdjoint_difference_on_smoothSection S β DA ξ
        (original_smooth_scalar_tensor_has_smooth_native_section E J j hj) q v
    have hr : ASDAdjoint.AdjointFiber.toEnd _ (Dref.val ξ q v) = U.comp B - B.comp U := by
      apply ContinuousLinearMap.ext
      intro s
      have hv : (![v] : Fin 1 → Tan q) = fun _ => v := by
        funext i
        fin_cases i
        rfl
      have hh := hCom q v s
      rw [hv] at hh
      exact hh
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ q v) = (0 : E.Fiber q →L[ℂ] E.Fiber q)
    rw [sub_eq_iff_eq_add.mp hd, hr]
    abel

  have hReg :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hG (fun _ => True) hWeight
  have htest : (∀ (e : Bool) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ timeSet →
      ∃ f : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ tsupport f ⊆ R e ∧
        (∀ q ∈ R e, f q = η (height q.val)) ∧
        let v : T := fun p => (φ p)⁻¹ • (f p • j p);
        (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → v q = 0) ∧
        CovariantSobolev.SmoothTensor ad v ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v) := by
    intro e η hη hc hs
    obtain ⟨a,b',ha,_,hab⟩ := compact_support_subset_Ioo hc hs
    have hz : ∀ t ∉ Ioo a b', η t = 0 := fun _ ht =>
      image_eq_zero_of_notMem_tsupport (fun ht' => ht (hab ht'))
    obtain ⟨f₀,hf,hsf,hfr,_⟩ := extendEndProfile G e a b' ha η hη hz
    let f : P → ℝ := fun q => f₀ q.val
    have hs' : tsupport f ⊆ R e := fun _ hq =>
      hsf (tsupport_comp_subset_preimage (f := (Subtype.val : P → Completion.Ambient disk))
        f₀ continuous_subtype_val hq)
    refine ⟨f,hf.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)),hs',?_,?_⟩
    · intro q hq
      obtain ⟨z,_,he⟩ := hq
      change f₀ q.val = η (actualCompletedHeight disk q.val)
      rw [← he,hfr,actualCompletedHeight_openEnd]
    let ψ := fun t : ℝ => Real.exp (S.delta e * t) * η t
    have hdψ : ContDiff ℝ ∞ ψ :=
      ((contDiff_const.mul contDiff_id).exp).mul hη
    have hzψ : ∀ t ∉ Ioo a b', ψ t = 0 := by
      intro t ht
      simp only [ψ,hz t ht,mul_zero]
    obtain ⟨w,hw,hsw,hwr,Kc,hK,hK'⟩ := extendEndProfile G e a b' ha ψ hdψ hzψ
    have hLift : ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧
          ∀ k : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν k) lift U := by
      intro s C U lift
      let F := ASDGeometry.uniformizingMap G ν C
      let O := U ∩ F ⁻¹' (endMap e '' domain)
      let time := actualCompletedHeight disk ∘ F
      have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
      have hF : ContinuousOn F U :=
        C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
          (fun _ hx => hx)
      obtain ⟨_,_,_,_,_,_,he⟩ := hReg.2.2.2 s
      have ho : IsOpen O := (he e).1
      have ht : ContDiffOn ℝ ∞ time O := (he e).2.1
      constructor
      · apply profile_smoothOn_cover hU hF ho ht hdψ
        · intro x hx
          obtain ⟨p,_,hp⟩ := hx.2
          change w (F x) = ψ (actualCompletedHeight disk (F x))
          rw [← hp,hwr,actualCompletedHeight_openEnd]
        · exact fun _ hx hw' => ⟨hx,hsw hw'⟩
      · intro k x hx
        exact congrArg w ((S.atlas.charts s).deck_base k x hx)
    have heq (q : P) : (φ q)⁻¹ * f q = w q.val := by
      by_cases hq : q ∈ R e
      · obtain ⟨z,hz',hzq⟩ := hq
        have hoff : endMap e z ∉ range (Completion.surfaceMap disk) := by
          rw [hzq]
          exact q.property
        have ht := hReg.1.1.2.2.2 e z hz' hoff
        have hh : ASDGeometry.endPoint G e z hoff = q := Subtype.ext hzq
        rw [hh,if_pos trivial] at ht
        change (S.weight q)⁻¹ * f₀ q.val = w q.val
        rw [ht,← hzq,hfr,hwr,← Real.exp_neg]
        simp only [ψ,neg_mul,neg_neg]
      · have hf0 : f q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hs' h))
        have hw0 : w q.val = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hsw h))
        rw [hf0,mul_zero,hw0]
    have hEq : (fun p : P => (φ p)⁻¹ • (f p • j p)) = (fun p : P => w p.val • j p) := by
      funext p
      rw [smul_smul,heq]
    obtain ⟨hS,hO,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 0 j hj hOrb
    intro v
    have ev : v = (fun p : P => w p.val • j p) := hEq
    rw [ev]
    refine ⟨⟨Kc,hK,?_⟩,hS,hO⟩
    intro q hq
    exact (congrArg (fun r : ℝ => r • j q) (hK' q.val hq)).trans (zero_smul ℝ (j q))
  refine ⟨hcoef,hpar,htest,?_⟩
  intro Δ L col hL hcol
  exact KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes.the_original_dual_scalar_reads_both_actual_cartan_slopes
    S hG hAdj hTan hWeight X Y hX hY A DA j hj hcoef hpar htest L col hL hcol

end KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
