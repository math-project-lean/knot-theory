import KnotHolonomy.ProofExecution20261113.OriginalOneRetainedReferenceEquationRaisesAnArbitraryNativeJet
import Pro002V004.OriginalActualBodyLowAssembly

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

noncomputable section

open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002ActualBodyHigherFamily
open Pro002V004.OriginalEndHigherNativeGain
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 65536
set_option maxHeartbeats 470000000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 3000000

open OriginalOneRetainedReferenceEquationRaisesAnArbitraryNativeJet
open OriginalASDMeasuredPRO002ActualOrdinaryRetainedBallCells
open OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometryWithEndProfile

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReferenceEquationBoundsTheNextActualNativeJet

universe u

private theorem bounded_step.{a,b,c,d,e}
    {X : Type a} {Y : Type b} {V : Type c} {D : Type d} {L : Type e}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (readX : X →L[ℝ] L) (readY : Y →L[ℝ] L)
    (T : Y →L[ℝ] D) (I : V →L[ℝ] D) (hinj : Function.Injective readX)
    (hlift : ∀ y v, T y = I v → ∃ x, readX x = readY y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y v, T y = I v → readX x = readY y →
      ‖x‖ ≤ C * (‖y‖ + ‖v‖) := by
  let A : Y × V →L[ℝ] D :=
    T.comp (ContinuousLinearMap.fst ℝ Y V) - I.comp (ContinuousLinearMap.snd ℝ Y V)
  let _ : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  let old : A.ker →L[ℝ] L :=
    (readY.comp (ContinuousLinearMap.fst ℝ Y V)).comp A.ker.subtypeL
  let B : X × A.ker →L[ℝ] L :=
    readX.comp (ContinuousLinearMap.fst ℝ X A.ker) -
      old.comp (ContinuousLinearMap.snd ℝ X A.ker)
  let _ : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  let projectLow : B.ker →L[ℝ] A.ker :=
    (ContinuousLinearMap.snd ℝ X A.ker).comp B.ker.subtypeL
  have hs : Function.Surjective projectLow := by
    intro p
    have h : T p.val.1 = I p.val.2 := by
      apply sub_eq_zero.mp
      exact p.property
    obtain ⟨x,hx⟩ := hlift _ _ h
    refine ⟨⟨(x,p),?_⟩,rfl⟩
    exact sub_eq_zero.mpr hx
  obtain ⟨C,hC,hb⟩ := ContinuousLinearMap.exists_preimage_norm_le
    (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ)
    (E := ↥(B.ker)) (F := ↥(A.ker)) (f := projectLow) hs
  refine ⟨C,hC,?_⟩
  intro x y v h hread
  let p : A.ker := ⟨(y,v),sub_eq_zero.mpr h⟩
  obtain ⟨q,hq,hbq⟩ := hb p
  have h' : readX q.val.1 = readY y := by
    have ht : readX q.val.1 = old (projectLow q) := by
      apply sub_eq_zero.mp
      exact q.property
    rw [hq] at ht
    exact ht
  have he : x = q.val.1 := hinj (hread.trans h'.symm)
  calc
    _ = ‖q.val.1‖ := congrArg norm he
    _ ≤ ‖q‖ := norm_fst_le q.val
    _ ≤ C * ‖p‖ := hbq
    _ ≤ C * (‖y‖ + ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      change max ‖y‖ ‖v‖ ≤ _
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))

private theorem one_step_without_a_prescribed_atlas :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      (Pref x).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      high.val 0 = old.val 0 := by
  classical
  intro K disk nu omega S hFrame hNu hGeom G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion r hOpen hRegion hR SX TY hSX hTY Pref hPref k hk old x hLow f0 f2 hForcing
  obtain ⟨axis, hAxis, _, hSmall, hSetup⟩ :=
    one_retained_reference_equation_raises_an_arbitrary_native_jet.{u} (1/32) (by norm_num)
  obtain ⟨ordinary, hOrdinary, _, hGain⟩ :=
    hSetup S hFrame hNu hGeom isR hRegular endRegion r hOpen hRegion hR
  let delta := min axis ordinary
  have hDelta : 0 < delta := lt_min hAxis hOrdinary
  have hAxisBound : delta ≤ axis := min_le_left _ _
  have hOrdinaryBound : delta ≤ ordinary := min_le_right _ _
  have h16 : delta < 1/16 := lt_of_le_of_lt hAxisBound hSmall
  have hCellsExist := fun anchor : P =>
    same_original_ordinary_point_supplies_its_retained_inverse_small_ball
      S hGeom anchor delta hDelta
  choose L _hCenter _hGramZero radius hRadius hCellOpen hCellZero hCellCompact
    hCellChart hCellBox _hCellSmooth hCellTarget hCellMetric using hCellsExist
  let Uhat := fun a : P => Metric.ball (0 : Model 4) (radius a)
  obtain ⟨q, _V, chi, _, _, hChi, hSquare, _, hEndSupport, _, _, hKinds, _, hEndProfile⟩ :=
    same_retained_axis_and_given_ordinary_cells_preserve_the_same_original_end_profile
      S hGeom delta hDelta h16 L Uhat
      (fun a => ⟨hCellOpen a, hCellZero a, hCellTarget a⟩) endRegion r hRegion hR
  refine hGain delta hDelta hAxisBound hOrdinaryBound L radius ?_ q chi
    (fun i => (hChi i).1) hKinds hSquare hEndSupport hEndProfile
    k hk SX TY hSX hTY Pref hPref old x hLow f0 f2 hForcing
  · intro a
    refine ⟨hRadius a, hCellCompact a, hCellChart a, hCellBox a, ?_⟩
    intro z hz
    have h := hCellMetric a z (Metric.closure_ball_subset_closedBall hz)
    exact ⟨h.1, (fun i j => (h.2.2.1 i j).le), h.2.2.2⟩

theorem actual_one_step_bound :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let X := originalNativeSobolevSubmodule S
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k : ℕ) (hk : 1 ≤ k), ∃ C : ℝ, 0 < C ∧
    ∀ (y : X 1 k) (z : SX) (f0 : X 0 k) (f2 : X 2 k),
      z.val = actualOriginalJetRestriction S 1 1 k hk y.val →
      (Pref z).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      (∃ x : X 1 (k+1), x.val 0 = y.val 0 ∧
        ‖x‖ ≤ C * (‖y‖ + ‖f0‖ + ‖f2‖)) ∧
      (∀ x : X 1 (k+1), x.val 0 = y.val 0 →
        ‖x‖ ≤ C * (‖y‖ + ‖f0‖ + ‖f2‖)) := by
  classical
  intro K disk nu omega S hFrame hNu hGeom G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion r hOpen hRegion hR X SX TY hSX hTY Pref hPref k hk
  have hX (p n : ℕ) : (X p n : Set (ASDDomains.JetSpace S.measure p n)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p n
  have hclosed (p n : ℕ) : IsClosed (X p n : Set (ASDDomains.JetSpace S.measure p n)) := by
    rw [hX p n]
    exact isClosed_closure
  let _ : CompleteSpace (X 1 (k+1)) := (hclosed 1 (k+1)).completeSpace_coe
  let _ : CompleteSpace (X 1 k) := (hclosed 1 k).completeSpace_coe
  let _ : CompleteSpace (X 0 k) := (hclosed 0 k).completeSpace_coe
  let _ : CompleteSpace (X 2 k) := (hclosed 2 k).completeSpace_coe
  let enc (p n : ℕ) (x : X p n) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p n :=
    ⟨x.val, x.property⟩
  let low : X 1 k →L[ℝ] SX :=
    ((actualOriginalJetRestriction S 1 1 k hk).comp (X 1 k).subtypeL).codRestrict SX
      (fun z => by
        change actualOriginalJetRestriction S 1 1 k hk z.val ∈ (SX : Set (ASDLinearization.SourceSpace S.measure 1))
        rw [hSX]
        exact actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk z.val
          (enc 1 k z).property)
  let J0 := ASDDomains.JetSpace S.measure 0 0
  let J2 := ASDDomains.JetSpace S.measure 2 0
  let splitRows : WithLp 2 (J0 × J2) →L[ℝ] J0 × J2 := (WithLp.fstL 2 ℝ J0 J2).prod (WithLp.sndL 2 ℝ J0 J2)
  let T : X 1 k →L[ℝ] J0 × J2 := splitRows.comp (TY.subtypeL.comp (Pref.comp low))
  let I0 := (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k)).comp (X 0 k).subtypeL
  let I2 := (actualOriginalJetRestriction S 2 0 k (Nat.zero_le k)).comp (X 2 k).subtypeL
  let I : X 0 k × X 2 k →L[ℝ] J0 × J2 :=
    (I0.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (I2.comp (ContinuousLinearMap.snd ℝ _ _))
  let U0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let read (n : ℕ) : X 1 n →L[ℝ] Lp U0 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
       (β := fun j : Fin (n+1) => Lp (CovariantSobolev.JetValue (n := 4)
         (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp (X 1 n).subtypeL
  have hi : Function.Injective (read (k+1)) := by
    intro x y h
    have he : enc 1 (k+1) x = enc 1 (k+1) y :=
      AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (k+1)
        hGeom.volume h
    exact Subtype.ext (congrArg Subtype.val he)
  have hlift (y : X 1 k) (f : X 0 k × X 2 k) (hf : T y = I f) :
      ∃ x : X 1 (k+1), read (k+1) x = read k y := by
    have hf' : (Pref (low y)).val = WithLp.toLp 2 (I f) :=
      congrArg (WithLp.toLp 2) hf
    obtain ⟨a,ha⟩ := one_step_without_a_prescribed_atlas S hFrame hNu hGeom
      isR hRegular endRegion r hOpen hRegion hR SX TY hSX hTY Pref hPref k hk
      (enc 1 k y) (low y) rfl (enc 0 k f.1) (enc 2 k f.2) hf'
    exact ⟨⟨a.val, a.property⟩, ha⟩
  obtain ⟨C,hC,hb⟩ := bounded_step
    (read (k+1)) (read k) T I hi hlift
  refine ⟨C,hC,?_⟩
  intro y z f0 f2 hzy hf
  have hz : z = low y := Subtype.ext hzy
  subst z
  have hforce : T y = I (f0,f2) := congrArg splitRows hf
  have hbound (x : X 1 (k+1)) (hr : x.val 0 = y.val 0) :
      ‖x‖ ≤ C * (‖y‖ + ‖f0‖ + ‖f2‖) := by
    refine (hb x y (f0,f2) hforce hr).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [add_assoc ‖y‖]
    change ‖y‖ + max ‖f0‖ ‖f2‖ ≤ _
    exact add_le_add le_rfl (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨x,hx⟩ := hlift y (f0,f2) hforce
  exact ⟨⟨x,hx,hbound x hx⟩,hbound⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let X := originalNativeSobolevSubmodule S
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k : ℕ) (hk : 1 ≤ k), ∃ C : ℝ, 0 < C ∧
    ∀ (y : X 1 k) (z : SX) (f0 : X 0 k) (f2 : X 2 k),
      z.val = actualOriginalJetRestriction S 1 1 k hk y.val →
      (Pref z).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      (∃ x : X 1 (k+1), x.val 0 = y.val 0 ∧
        ‖x‖ ≤ C * (‖y‖ + ‖f0‖ + ‖f2‖)) ∧
      (∀ x : X 1 (k+1), x.val 0 = y.val 0 →
        ‖x‖ ≤ C * (‖y‖ + ‖f0‖ + ‖f2‖)) := actual_one_step_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneReferenceEquationBoundsTheNextActualNativeJet
