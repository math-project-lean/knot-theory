import KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
import KnotHolonomy.ProofExecution20261113.OriginalVaryingOutgoingStartDescendsContinuously
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

noncomputable section
open Set Filter MeasureTheory Topology Bundle Manifold
open scoped _root_.Topology InnerProductSpace ENNReal Manifold Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open FloerGeometricContracts FloerCriticalContracts FloerPerturbations BoundaryFloerGauge
open OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open OriginalVaryingOutgoingStartDescendsContinuously

open private strongTailBound from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open private coreField_memL2 physicalZeroJet_core physicalZeroJet_injective from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- The actual cylinder zero-form slot is zero; the remaining three slots
are exactly the ordered spatial evaluations in FixedCone.fiberCoordinates. -/
def putInSpatialSlots (x : NativeBodySliceFiber) : SU2OneForm.RealForm :=
  WithLp.toLp 2 (Fin.cases 0 fun i => x i)

theorem putInSpatialSlots_norm (x : NativeBodySliceFiber) :
    ‖putInSpatialSlots x‖ = ‖x‖ := by
  have h : ‖putInSpatialSlots x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [putInSpatialSlots]
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

def spatialSlotsMap : NativeBodySliceFiber →L[ℝ] SU2OneForm.RealForm :=
  ({ toFun := putInSpatialSlots
     map_add' := fun x y => by
       apply PiLp.ext
       intro i
       refine Fin.cases ?_ (fun j => ?_) i
       · simp [putInSpatialSlots]
       · simp [putInSpatialSlots]
     map_smul' := fun c x => by
       apply PiLp.ext
       intro i
       refine Fin.cases ?_ (fun j => ?_) i
       · simp [putInSpatialSlots]
       · simp [putInSpatialSlots] } : NativeBodySliceFiber →ₗ[ℝ] SU2OneForm.RealForm).mkContinuous 1
    (fun x => by
      change ‖putInSpatialSlots x‖ ≤ 1 * ‖x‖
      rw [putInSpatialSlots_norm, one_mul])

def liftNativeSpatialTape (K : Representative) (n : ℝ) :
    Lp NativeBodySliceFiber 2 (patchedConeMeasure K n) →L[ℝ] FixedCone.H K n :=
  spatialSlotsMap.compLpL 2 (patchedConeMeasure K n)

theorem liftNativeSpatialTape_norm (K : Representative) (n : ℝ)
    (x : Lp NativeBodySliceFiber 2 (patchedConeMeasure K n)) :
    ‖liftNativeSpatialTape K n x‖ = ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [spatialSlotsMap.coeFn_compLpL x] with y hy
  change ‖liftNativeSpatialTape K n x y‖ = ‖x y‖
  rw [show liftNativeSpatialTape K n x y = spatialSlotsMap (x y) from hy]
  exact putInSpatialSlots_norm (x y)

def nativeStrongBoundaryZeroJet {K : Representative} {n ell k : ℕ} {hn : (n : ℝ) ≠ 0}
    {A : SmoothConnection K} (x : Configuration K n ell hn A k) : FixedCone.H K (n : ℝ) :=
  physicalZeroJet K n ell hn A k (completionToBanach K n ell hn A k x)

private theorem zeroJet_on_core {K : Representative} {n ell k : ℕ} {hn : (n : ℝ) ≠ 0}
    {A : SmoothConnection K} (c : Core K n ell hn A k) :
    (fun y => nativeStrongBoundaryZeroJet (↑c : Configuration K n ell hn A k) y) =ᵐ[patchedConeMeasure K (n : ℝ)]
      FixedCone.fieldCoordinates K (n : ℝ) 1 (nativePerturbationField K c.val) := by
  unfold nativeStrongBoundaryZeroJet
  rw [completionToBanach_core, physicalZeroJet_core]
  exact FixedCone.toH_ae K (n : ℝ) 1 (nativePerturbationField K c.val) (coreField_memL2 c)

private theorem coordinates_of_literal_cut
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (Rbody : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (r : Completion.PositiveTime) (hr : 1 < r.val)
    {ell k : ℕ} {hn : (ν : ℝ) ≠ 0}
    {A : SmoothConnection (ASDGeometry.endKnot (K := K) true)}
    (b c : Core _ ν ell hn A k)
    (hb : coreConnection A b.val = Rbody.connection true r hr)
    (hc : coreConnection A c.val = S.boundary true)
    (y : Complement (ASDGeometry.endKnot (K := K) true)) :
    putInSpatialSlots (normalizedNativeBodySlice S a Rbody r hr y) =
      FixedCone.fieldCoordinates _ (ν : ℝ) 1 (nativePerturbationField _ b.val) y -
        FixedCone.fieldCoordinates _ (ν : ℝ) 1 (nativePerturbationField _ c.val) y := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [putInSpatialSlots, FixedCone.fieldCoordinates, FixedCone.fiberCoordinates, nativePerturbationField]
  · let w := patchedConeFrame (ASDGeometry.endKnot (K := K) true) (ν : ℝ) 1 y j
    let q := (Rbody.connection true r hr).val y w - (S.boundary true).val y w
    have hq : q ∈ su2 := su2.sub_mem ((Rbody.connection true r hr).property.1 y w) ((S.boundary true).property.1 y w)
    have hMatrix : q = SU2HilbertTrace.toMatrix (b.val y w) - SU2HilbertTrace.toMatrix (c.val y w) := by
      dsimp only [q]
      rw [← hb, ← hc]
      change A.val y w + SU2HilbertTrace.toMatrix (b.val y w) -
        (A.val y w + SU2HilbertTrace.toMatrix (c.val y w)) = _
      abel
    have hv : SU2HilbertTrace.toActual.symm ⟨q,hq⟩ = b.val y w - c.val y w := by
      apply SU2HilbertTrace.toActual.injective
      rw [ContinuousLinearEquiv.apply_symm_apply, map_sub]
      apply Subtype.ext
      change q = SU2HilbertTrace.toMatrix (b.val y w) - SU2HilbertTrace.toMatrix (c.val y w)
      exact hMatrix
    change normalizedNativeBodySlice S a Rbody r hr y j = _
    fin_cases j <;> simpa [putInSpatialSlots, normalizedNativeBodySlice, FixedCone.fieldCoordinates,
      FixedCone.fiberCoordinates, nativePerturbationField, w, q] using hv

private theorem exact_measured_body_read
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (Rbody : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (r : Completion.PositiveTime) (hr : 1 < r.val)
    {ell k : ℕ} {hn : (ν : ℝ) ≠ 0}
    {A : SmoothConnection (ASDGeometry.endKnot (K := K) true)}
    (b c : Core _ ν ell hn A k)
    (hb : coreConnection A b.val = Rbody.connection true r hr)
    (hc : coreConnection A c.val = S.boundary true)
    (P : Lp NativeBodySliceFiber 2 (patchedConeMeasure (ASDGeometry.endKnot (K := K) true) (ν : ℝ)))
    (hP : (fun y => P y) =ᵐ[patchedConeMeasure (ASDGeometry.endKnot (K := K) true) (ν : ℝ)]
      normalizedNativeBodySlice S a Rbody r hr) :
    nativeStrongBoundaryZeroJet (↑b : Configuration _ ν ell hn A k) -
      nativeStrongBoundaryZeroJet (↑c : Configuration _ ν ell hn A k) =
      liftNativeSpatialTape _ (ν : ℝ) P := by
  apply Lp.ext
  filter_upwards [zeroJet_on_core b, zeroJet_on_core c, hP,
    Lp.coeFn_sub (nativeStrongBoundaryZeroJet (↑b : Configuration _ ν ell hn A k))
      (nativeStrongBoundaryZeroJet (↑c : Configuration _ ν ell hn A k)),
    spatialSlotsMap.coeFn_compLpL P] with y hB hC hPy hSub hLp
  rw [hSub]
  change nativeStrongBoundaryZeroJet (↑b : Configuration _ ν ell hn A k) y -
    nativeStrongBoundaryZeroJet (↑c : Configuration _ ν ell hn A k) y = _
  rw [hB, hC,
    show liftNativeSpatialTape _ (ν : ℝ) P y = spatialSlotsMap (P y) from hLp,
    hPy]
  exact (coordinates_of_literal_cut S a Rbody r hr b c hb hc y).symm

def ExpectedWholeB2751 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let Y := ASDGeometry.endKnot (K := K) true
    let μ := patchedConeMeasure Y (ν : ℝ)
    let H := Lp NativeBodySliceFiber 2 μ
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y)
      (B : BoundaryRealizationData Y ν ell hn A k) (V : TotalGradientOutput Y ν ell hn A k B)
      (pi : Perturbation) (C R : OriginalCriticalConfiguration Y ν ell hn A k B pi)
      (c : Core Y ν ell hn A k),
      (c : Configuration Y ν ell hn A k) = C.val →
      coreConnection A c.val = S.boundary true →
      ∀ a : CobordismPerturbations.ConnectionCore S,
        ∃ Rbody : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a),
          ∀ (entry : ℝ), 1 ≤ entry →
          let J := @nativeStrongBoundaryZeroJet Y ν ell k hn A
          let L := liftNativeSpatialTape Y (ν : ℝ)
          let σ := (volume : Measure ℝ).restrict (Ioi entry)
          ∀ (cut : ℝ → Core Y ν ell hn A k) (P DP : ℝ → H) (U : Bool → Lp H 2 σ),
            (∀ (t : Completion.PositiveTime) (ht : 1 < t.val), entry < t.val →
              coreConnection A (cut t.val).val = Rbody.connection true t ht) →
            (∀ (t : Completion.PositiveTime) (ht : 1 < t.val), entry < t.val →
              (fun y => P t.val y) =ᵐ[μ] normalizedNativeBodySlice S a Rbody t ht) →
            Continuous P → Continuous DP →
            (∀ t, entry < t → HasDerivAt P (DP t) t) →
            (fun t => U false t) =ᵐ[σ] P → (fun t => U true t) =ᵐ[σ] DP →
            (∀ t, entry < t → J (cut t : Configuration Y ν ell hn A k) - J c = L (P t)) ∧
            (∀ t, entry < t → HasDerivAt (fun s => J (cut s : Configuration Y ν ell hn A k)) (L (DP t)) t) ∧
            (∀ t, entry < t →
              ‖J (cut t : Configuration Y ν ell hn A k) - J c‖ ^ 2 ≤ ∫ s in Ioi t, (‖P s‖ ^ 2 + ‖DP s‖ ^ 2)) ∧
            Tendsto (fun t => J (cut t : Configuration Y ν ell hn A k)) atTop (𝓝 (J c)) ∧
            ∀ (τ : ℕ → ℝ) (C' : Configuration Y ν ell hn A k)
              (b : OriginalVaryingRight (V := V) R),
              Tendsto τ atTop atTop →
              Tendsto (fun n => (cut (τ n) : Configuration Y ν ell hn A k)) atTop (𝓝 C') →
              (rawStart R b).val = C' →
              C' = C.val ∧ startClass R (projectRight R b) = originalGaugeClass Y ν ell hn A k C.val

set_option maxHeartbeats 7000000 in
theorem the_same_measured_body_trace_reads_its_actual_strong_right_center :
    ExpectedWholeB2751.{u} := by
  unfold ExpectedWholeB2751
  intro K d ν omega S hGeom Y μ H ell k hn A B V pi C R c hC hRead a
  obtain ⟨Rbody, _⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions S hGeom a
  refine ⟨Rbody, ?_⟩
  intro entry hEntry J L σ cut P DP U hCut hP hPC hDPC hD hU hDU
  have hJ (t : ℝ) (ht : entry < t) : J (cut t : Configuration Y ν ell hn A k) - J c = L (P t) := by
    let r : Completion.PositiveTime := ⟨t, lt_trans (by norm_num : (0 : ℝ) < 1) (hEntry.trans_lt ht)⟩
    have hr : 1 < r.val := hEntry.trans_lt ht
    exact exact_measured_body_read S a Rbody r hr (cut t) c (hCut r hr ht) hRead (P t) (hP r hr ht)
  have hMP : MemLp P 2 σ := (Lp.memLp (U false)).ae_eq hU
  have hMDP : MemLp DP 2 σ := (Lp.memLp (U true)).ae_eq hDU
  obtain ⟨hP0,hBound⟩ := strongTailBound entry P DP hPC hDPC hD
    ((memLp_two_iff_integrable_sq_norm hPC.aestronglyMeasurable).mp hMP)
    ((memLp_two_iff_integrable_sq_norm hDPC.aestronglyMeasurable).mp hMDP)
  have hEq (t : ℝ) (ht : entry < t) : L (P t) + J c = J (cut t : Configuration Y ν ell hn A k) :=
    (sub_eq_iff_eq_add.mp (hJ t ht)).symm
  have hLimL : Tendsto (fun t => L (P t)) atTop (𝓝 (0 : FixedCone.H Y (ν : ℝ))) := by
    have hl := (L.continuous.tendsto (0 : H)).comp hP0
    change Tendsto (fun t : ℝ => L (P t)) atTop (𝓝 (L 0)) at hl
    rw [map_zero] at hl
    exact hl
  have hLim : Tendsto (fun t => J (cut t : Configuration Y ν ell hn A k)) atTop (𝓝 (J c)) := by
    have hSum := hLimL.add_const (J c)
    refine (by simpa only [zero_add] using hSum : Tendsto (fun t => L (P t) + J c) atTop (𝓝 (J c))).congr' ?_
    exact (eventually_gt_atTop entry).mono hEq
  refine ⟨hJ, ?_, ?_, hLim, ?_⟩
  · intro t ht
    have hL := L.hasFDerivAt.comp_hasDerivAt t (hD t ht)
    refine (hL.add_const (J c)).congr_of_eventuallyEq ?_
    have hnhood : Ioi entry ∈ 𝓝 t := Ioi_mem_nhds ht
    filter_upwards [hnhood] with s hs
    first | exact hEq s hs | exact (hEq s hs).symm
  · intro t ht
    rw [hJ t ht, liftNativeSpatialTape_norm]
    exact hBound t ht
  · intro τ C' b hτ hStrong hb
    have hJC : Continuous J :=
      (physicalZeroJet Y ν ell hn A k).continuous.comp (completionToBanach_isometry Y ν ell hn A k).continuous
    have h1 := (hJC.tendsto C').comp hStrong
    have h2 := hLim.comp hτ
    have hEqJ : J C' = J c := tendsto_nhds_unique h1 h2
    have hCenter : C' = (c : Configuration Y ν ell hn A k) :=
      (completionToBanach_isometry Y ν ell hn A k).injective (physicalZeroJet_injective B hEqJ)
    have hC' : C' = C.val := hCenter.trans hC
    have readRight := (the_actual_varying_outgoing_start_descends_continuously Y ν ell k hn A B V pi R).2.1 b
    refine ⟨hC', readRight.1.trans ?_⟩
    exact congrArg (originalGaugeClass Y ν ell hn A k) (hb.trans hC')

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter
