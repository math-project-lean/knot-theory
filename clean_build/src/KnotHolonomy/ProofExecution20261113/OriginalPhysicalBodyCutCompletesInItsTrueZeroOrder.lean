import KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedCurlDivSlicesRecoverTheirActualFullJet
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

noncomputable section
open Set Filter Function MeasureTheory Topology Bundle Manifold
open scoped _root_.Topology Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis DiagonalCutoff
open KnotHolonomy.Dots.Development.HolonomyPerturbation (affineTangentForm affineTangentForm_apply)
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts FloerCriticalContracts BoundaryOrbifoldSobolev
open OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter
open OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts (actualCompactTestsSupplyTheirCoreReadouts)
open private zeroJet_on_core from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter
open private nativeCoordinates_affine physicalZeroJet_injective from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
open private cutoffAt cutoff_smooth inner_cutoff_radius_le cutoff_smul_memLp cutoff_smul_toLp_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalEndBoundedCurlDivSlicesRecoverTheirActualFullJet
open private strongTailBound from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- Forget just the positive spatial jets of an actually admitted native core. -/
def forgetPositiveCoreJets {K : Representative} {n ell k : ℕ} {hn : (n : ℝ) ≠ 0}
    {A : SmoothConnection K} (x : Core K n ell hn A k) : Core K n ell hn A 0 :=
  ⟨x.val, x.property.1, fun i => Fin.elim0 i⟩

theorem orderZeroRead_isometry (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) :
    Isometry (@nativeStrongBoundaryZeroJet K n ell 0 hn A) := by
  rw [isometry_iff_dist_eq]
  intro x y
  let U := completionToBanach K n ell hn A 0 x
  let V := completionToBanach K n ell hn A 0 y
  rw [← (completionToBanach_isometry K n ell hn A 0).dist_eq x y]
  change dist (physicalZeroJet K n ell hn A 0 U) (physicalZeroJet K n ell hn A 0 V) = dist U V
  simp only [dist_eq_norm]
  change ‖U.val.fst - V.val.fst‖ = ‖U.val - V.val‖
  let w : OneJetL2 K n 0 := U.val - V.val
  have h0 : w.snd = 0 := Subsingleton.elim _ _
  have hs : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, h0]
    simp
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs.ge)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs.le)

private theorem orderZeroRead_on_same_core {K : Representative} {n ell k : ℕ}
    {hn : (n : ℝ) ≠ 0} {A : SmoothConnection K} (c : Core K n ell hn A k) :
    nativeStrongBoundaryZeroJet (forgetPositiveCoreJets c : Configuration K n ell hn A 0) =
    nativeStrongBoundaryZeroJet (c : Configuration K n ell hn A k) := by
  apply Lp.ext
  exact (zeroJet_on_core (forgetPositiveCoreJets c)).trans (zeroJet_on_core c).symm

/-- The order-zero image contains the physical value at every higher-order
completed configuration, by the exact core restriction and closedness. -/
theorem nativeHigherValuesHaveTheirUniqueZeroOrderRead
    (K : Representative) (n ell k : ℕ) (hn : (n : ℝ) ≠ 0) (A : SmoothConnection K) :
    ∃ f : Configuration K n ell hn A k → Configuration K n ell hn A 0,
      Continuous f ∧
      (∀ x, nativeStrongBoundaryZeroJet (f x) = nativeStrongBoundaryZeroJet x) ∧
      (∀ x : Core K n ell hn A k, f x = (forgetPositiveCoreJets x : Configuration K n ell hn A 0)) ∧
      (∀ _B : BoundaryRealizationData K n ell hn A k, Injective f) := by
  let J := @nativeStrongBoundaryZeroJet K n ell k hn A
  let J₀ := @nativeStrongBoundaryZeroJet K n ell 0 hn A
  have hIso := orderZeroRead_isometry K n ell hn A
  have hClosed : IsClosed (range J₀) := hIso.isClosedEmbedding.isClosed_range
  have hJ : Continuous J :=
    (physicalZeroJet K n ell hn A k).continuous.comp (completionToBanach_isometry K n ell hn A k).continuous
  have hFind : ∀ x, ∃ z, J₀ z = J x := by
    intro x
    apply UniformSpace.Completion.induction_on (p := fun x => J x ∈ range J₀) x
    · exact hClosed.preimage hJ
    · intro c
      exact ⟨forgetPositiveCoreJets c, orderZeroRead_on_same_core c⟩
  choose f hf using hFind
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · apply hIso.isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun x => J₀ (f x))
    simpa only [hf] using hJ
  · intro c
    exact hIso.injective ((hf c).trans (orderZeroRead_on_same_core c).symm)
  · intro B x y h
    have hh : J x = J y := (hf x).symm.trans ((congrArg J₀ h).trans (hf y))
    exact (completionToBanach_isometry K n ell hn A k).injective (physicalZeroJet_injective B hh)

/-- The actual native cutoff of the difference of the two fixed smooth slice
connections, not a replacement scalar section. -/
def cutRelativeNativeConnection {K : Representative} (B A : SmoothConnection K) (j : ℕ) :
    SmoothConnection K :=
  ⟨fun y => cutoffAt K j y • (B.val y - A.val y),
    fun y v => su2.smul_mem (cutoffAt K j y) (su2.sub_mem (B.property.1 y v) (A.property.1 y v)),
    ((cutoff_smooth K j).comp (contMDiff_proj _)).smul (B.property.2.sub A.property.2)⟩

private theorem cutRelativeNativeConnection_compact {K : Representative} (n : ℕ)
    (B A : SmoothConnection K) (j : ℕ) :
    HasCompactSupport (CobordismPerturbations.testNormSquare n (cutRelativeNativeConnection B A j)) := by
  have hc : HasCompactSupport (cutoffAt K j) :=
    nativeCutoff_hasCompactSupport K (nativeCutoffWidth_pos K j) (inner_cutoff_radius_le K j)
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra h
  have hzero := image_eq_zero_of_notMem_tsupport h
  exact hy (by simp [CobordismPerturbations.testNormSquare, cutRelativeNativeConnection, hzero])

private theorem cutoffSamePhysicalSlots
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (Rbody : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (r : Completion.PositiveTime) (hr : 1 < r.val)
    {ell : ℕ} {hn : (ν : ℝ) ≠ 0} {A : SmoothConnection (ASDGeometry.endKnot (K := K) true)}
    (j : ℕ) (b : Core _ ν ell hn A 0)
    (hb : ∀ y v, matrixOneForm b.val y v =
      (cutRelativeNativeConnection (Rbody.connection true r hr) (S.boundary true) j).val y v)
    (y : Complement (ASDGeometry.endKnot (K := K) true)) :
    FixedCone.fieldCoordinates _ (ν : ℝ) 1 (nativePerturbationField _ b.val) y =
      cutoffAt _ j y • putInSpatialSlots (normalizedNativeBodySlice S a Rbody r hr y) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [FixedCone.fieldCoordinates, FixedCone.fiberCoordinates, nativePerturbationField, putInSpatialSlots]
  · let w := patchedConeFrame (ASDGeometry.endKnot (K := K) true) (ν : ℝ) 1 y l
    let q := (Rbody.connection true r hr).val y w - (S.boundary true).val y w
    have hq : q ∈ su2 := su2.sub_mem ((Rbody.connection true r hr).property.1 y w) ((S.boundary true).property.1 y w)
    have hnVal : b.val y w = cutoffAt _ j y • SU2HilbertTrace.toActual.symm ⟨q,hq⟩ := by
      apply SU2HilbertTrace.toActual.injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      apply Subtype.ext
      change matrixOneForm b.val y w = cutoffAt _ j y • q
      exact hb y w
    change (FixedCone.fieldCoordinates _ (ν : ℝ) 1 (nativePerturbationField _ b.val) y) l.succ =
      cutoffAt _ j y • normalizedNativeBodySlice S a Rbody r hr y l
    fin_cases l <;> simpa [FixedCone.fieldCoordinates, FixedCone.fiberCoordinates, nativePerturbationField,
      normalizedNativeBodySlice, w, q] using hnVal

def ExpectedWholeB2755 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let Y := ASDGeometry.endKnot (K := K) true
    let μ := patchedConeMeasure Y (ν : ℝ)
    let H := Lp NativeBodySliceFiber 2 μ
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y) (c : Core Y ν ell hn A k),
      coreConnection A c.val = S.boundary true →
      ∀ a : CobordismPerturbations.ConnectionCore S,
        ∃ Rbody : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a),
          ∀ (entry : ℝ), 1 ≤ entry →
          let X₀ := Configuration Y ν ell hn A 0
          let J₀ := @nativeStrongBoundaryZeroJet Y ν ell 0 hn A
          let c₀ : X₀ := forgetPositiveCoreJets c
          let L := liftNativeSpatialTape Y (ν : ℝ)
          let σ := (volume : Measure ℝ).restrict (Ioi entry)
          ∀ (P DP : ℝ → H) (U : Bool → Lp H 2 σ),
            (∀ (r : Completion.PositiveTime) (hr : 1 < r.val), entry < r.val →
              (fun y => P r.val y) =ᵐ[μ] normalizedNativeBodySlice S a Rbody r hr) →
            Continuous P → Continuous DP →
            (∀ t, entry < t → HasDerivAt P (DP t) t) →
            (fun t => U false t) =ᵐ[σ] P → (fun t => U true t) =ᵐ[σ] DP →
            ∃ out : ℝ → X₀,
              ContinuousOn out (Ioi entry) ∧ Tendsto out atTop (𝓝 c₀) ∧
              (∀ t, entry < t →
                J₀ (out t) - J₀ c₀ = L (P t) ∧
                dist (out t) c₀ ^ 2 ≤ ∫ s in Ioi t, (‖P s‖ ^ 2 + ‖DP s‖ ^ 2)) ∧
              ∀ (r : Completion.PositiveTime) (hr : 1 < r.val), entry < r.val →
                ∃ q : ℕ → Core Y ν ell hn A 0,
                  (∀ j y v, (coreConnection A (q j).val).val y v =
                    (S.boundary true).val y v + cutoffAt Y j y •
                      ((Rbody.connection true r hr).val y v - (S.boundary true).val y v)) ∧
                  Tendsto (fun j => (q j : X₀)) atTop (𝓝 (out r.val))

set_option maxHeartbeats 7000000 in
theorem the_same_physical_body_cuts_complete_in_their_actual_zero_order_trace :
    ExpectedWholeB2755.{u} := by
  classical
  unfold ExpectedWholeB2755
  intro K d ν omega S hGeom Y μ H ell k hn A c hCenter a
  obtain ⟨Rbody, _⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions S hGeom a
  refine ⟨Rbody, ?_⟩
  intro entry hEntry X₀ J₀ c₀ L σ P DP U hP hPC hDPC hD hU hDU
  let cc := forgetPositiveCoreJets c
  have hIso : Isometry J₀ := orderZeroRead_isometry Y ν ell hn A
  have hClosed : IsClosed (range J₀) := hIso.isClosedEmbedding.isClosed_range
  have hMake (r : Completion.PositiveTime) (hr : 1 < r.val) (ht : entry < r.val) :
      ∃ z : X₀, J₀ z = L (P r.val) + J₀ c₀ ∧
        ∃ q : ℕ → Core Y ν ell hn A 0,
          (∀ j y v, (coreConnection A (q j).val).val y v =
            (S.boundary true).val y v + cutoffAt Y j y •
              ((Rbody.connection true r hr).val y v - (S.boundary true).val y v)) ∧
          Tendsto (fun j => (q j : X₀)) atTop (𝓝 z) := by
    let v : FixedCone.H Y (ν : ℝ) := L (P r.val)
    let Ccut := fun j => cutRelativeNativeConnection (Rbody.connection true r hr) (S.boundary true) j
    have hc (j : ℕ) := actualCompactTestsSupplyTheirCoreReadouts Y ν ell hn A (Ccut j)
      (cutRelativeNativeConnection_compact ν (Rbody.connection true r hr) (S.boundary true) j)
    have hEach (j : ℕ) : ∃ b b₁ : Core Y ν ell hn A 0,
        (∀ y w, matrixOneForm b.val y w = (Ccut j).val y w) ∧
        b₁.val = cc.val + (1 : ℝ) • b.val ∧
        coreConnection A b₁.val = affineLine (coreConnection A cc.val) (Ccut j) 1 := by
      obtain ⟨b, hb, hline⟩ := (hc j).2.2.2.2
      obtain ⟨line, hl⟩ := hline cc
      refine ⟨b, line 1, ?_, (hl 1).1, (hl 1).2⟩
      rw [hb]
      exact (hc j).1
    choose b q hb hq hLiteral using hEach
    let vv (j : ℕ) := (cutoff_smul_memLp Y (ν : ℝ) (Lp.memLp v) j).toLp
      (fun y => cutoffAt Y j y • v y)

    have hvSelf : (Lp.memLp v).toLp (fun y => v y) = v := by
      apply Lp.ext
      exact (Lp.memLp v).coeFn_toLp
    have hV : Tendsto vv atTop (𝓝 v) := by
      have hV₀ := cutoff_smul_toLp_tendsto Y (ν : ℝ) (Lp.memLp v)
      change Tendsto vv atTop (𝓝 ((Lp.memLp v).toLp (fun y => v y))) at hV₀
      rw [hvSelf] at hV₀
      exact hV₀
    have heq (j : ℕ) : J₀ (q j : X₀) = vv j + J₀ c₀ := by
      apply Lp.ext
      have hP' : (fun y => v y) =ᵐ[μ]
          fun y => putInSpatialSlots (normalizedNativeBodySlice S a Rbody r hr y) := by
        filter_upwards [spatialSlotsMap.coeFn_compLpL (P r.val), hP r hr ht] with y hL hPoint
        exact (show v y = spatialSlotsMap (P r.val y) from hL).trans (congrArg putInSpatialSlots hPoint)
      filter_upwards [zeroJet_on_core (q j), zeroJet_on_core cc,
        (cutoff_smul_memLp Y (ν : ℝ) (Lp.memLp v) j).coeFn_toLp,
        Lp.coeFn_add (vv j) (J₀ c₀), hP'] with y hq0 hc0 hv hadd hv0
      rw [hadd]
      change J₀ (q j : X₀) y = vv j y + J₀ c₀ y
      rw [hq0, hc0, hv, hv0, hq, nativeCoordinates_affine, one_smul]
      rw [cutoffSamePhysicalSlots S a Rbody r hr j (b j) (hb j) y]
      exact add_comm _ _
    have hlim : Tendsto (fun j => J₀ (q j : X₀)) atTop (𝓝 (v + J₀ c₀)) :=
      (hV.add_const (J₀ c₀)).congr fun j => (heq j).symm
    obtain ⟨z, hz⟩ : v + J₀ c₀ ∈ range J₀ :=
      hClosed.mem_of_tendsto hlim (Eventually.of_forall fun j => mem_range_self (q j : X₀))
    refine ⟨z, hz, q, ?_, ?_⟩
    · intro j y w
      rw [hLiteral]
      change affineTangentForm (𝓡 3) (coreConnection A cc.val).val
        (fun _ : Fin 1 => (Ccut j).val) (fun _ => (1 : ℝ)) y w = _
      rw [show coreConnection A cc.val = S.boundary true from hCenter,
        affineTangentForm_apply, Fin.sum_univ_one, one_smul]
      rfl
    · apply hIso.isEmbedding.isInducing.tendsto_nhds_iff.mpr
      rw [hz]
      exact hlim
  have hExist (t : ℝ) (ht : entry < t) : ∃ z : X₀, J₀ z = L (P t) + J₀ c₀ := by
    let r : Completion.PositiveTime := ⟨t, lt_trans (by norm_num : (0 : ℝ) < 1) (hEntry.trans_lt ht)⟩
    obtain ⟨z,hz,_⟩ := hMake r (hEntry.trans_lt ht) ht
    exact ⟨z,hz⟩
  let out (t : ℝ) : X₀ := if ht : entry < t then Classical.choose (hExist t ht) else c₀
  have hRead (t : ℝ) (ht : entry < t) : J₀ (out t) = L (P t) + J₀ c₀ := by
    simp only [out, dite_eq_left ht]
    exact Classical.choose_spec (hExist t ht)
  have hMP : MemLp P 2 σ := (Lp.memLp (U false)).ae_eq hU
  have hMDP : MemLp DP 2 σ := (Lp.memLp (U true)).ae_eq hDU
  obtain ⟨hP0,hBound⟩ := strongTailBound entry P DP hPC hDPC hD
    ((memLp_two_iff_integrable_sq_norm hPC.aestronglyMeasurable).mp hMP)
    ((memLp_two_iff_integrable_sq_norm hDPC.aestronglyMeasurable).mp hMDP)
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply hIso.isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun t : Ioi entry => J₀ (out t.val))
    convert ((L.continuous.comp hPC).add_const (J₀ c₀)).comp continuous_subtype_val using 1
    funext t
    exact hRead t.val t.property
  · apply hIso.isEmbedding.isInducing.tendsto_nhds_iff.mpr
    have hLift := (L.continuous.tendsto (0 : H)).comp hP0
    change Tendsto (fun t : ℝ => L (P t)) atTop (𝓝 (L 0)) at hLift
    rw [map_zero] at hLift
    have hS := hLift.add_const (J₀ c₀)
    rw [zero_add] at hS
    exact hS.congr' ((eventually_gt_atTop entry).mono fun t ht => (hRead t ht).symm)
  · intro t ht
    have hdiff : J₀ (out t) - J₀ c₀ = L (P t) := by rw [hRead t ht, add_sub_cancel_right]
    refine ⟨hdiff, ?_⟩
    rw [← hIso.dist_eq, dist_eq_norm, hdiff, liftNativeSpatialTape_norm]
    exact hBound t ht
  · intro r hr ht
    obtain ⟨z,hz,q,hLit,hLim⟩ := hMake r hr ht
    have hzout : z = out r.val := hIso.injective (hz.trans (hRead r.val ht).symm)
    exact ⟨q,hLit,hzout ▸ hLim⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
