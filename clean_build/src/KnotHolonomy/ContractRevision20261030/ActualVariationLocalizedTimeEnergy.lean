import KnotHolonomy.ContractRevision20261030.ActualVariationWeakTime
import KnotHolonomy.ContractRevision20261030.ActualBoundarySmallShiftGap
import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import KnotHolonomy.ContractRevision20261030.WeakClosedGraphTimeEnergy
import KnotHolonomy.ContractRevision20261030.TimeCutoffShiftedGraph

/-! Compact-time coercivity of the SAME full original core variation.
The old cutoff module's private scalar integration helpers are reused
verbatim locally; its existing public cutoff/measure transport and the
verified closed-graph weak energy theorem are imported unchanged.
The full shifted graph includes the original scalar/time component.
SOURCE_ONLY until a matching kernel-on receipt exists. The global slab,
physical-adjoint, Fredholm and index conclusions remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualVariationLocalizedTimeEnergy
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorRealTime PositiveTimeWeakIntegration NativeL2SpatialTimeTests
open ActualWeakEndBandTime L2WeakPairingLimit
open KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime

private theorem positiveTimeTail_ae
    (P : ℝ → Prop) (hp : ∀ᵐ t ∂nativeEndTailTimeMeasure, P t.val)
    (hout : ∀ t, t ∉ Ioi (1 : ℝ) → P t) : ∀ᵐ t ∂(volume : Measure ℝ), P t := by
  have hr : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 1), P t := by
    rw [←nativeEndTailTimeMeasure_map]
    change (Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure)
      {t | ¬ P t} = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_apply]
    exact hp
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hr] with t ht
  by_cases hh : t ∈ Ioi (1 : ℝ)
  · exact ht hh
  · exact hout t hh

private theorem originalTime_pairing_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Completion.PositiveTime → V) (hf : MemLp f 2 nativeEndTailTimeMeasure)
    (xi : V) (a : ℝ → ℝ) (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun t => a t.val * inner ℝ (f t) xi) nativeEndTailTimeMeasure := by
  have htest : MemLp (fun t : Completion.PositiveTime => a t.val • xi)
      2 nativeEndTailTimeMeasure :=
    (originalTime_tail_memLp ha hc).smul (memLp_top_const xi)
  simpa only [real_inner_smul_right] using
    memLp_two_inner_integrable nativeEndTailTimeMeasure hf htest

private theorem realTime_pairing_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ℝ → V) (hf : MemLp f 2 volume)
    (xi : V) (a : ℝ → ℝ) (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun t => a t * inner ℝ (f t) xi) := by
  have htest : MemLp (fun t : ℝ => a t • xi) 2 volume :=
    (ha.memLp_of_hasCompactSupport hc (μ := volume) (p := 2)).smul (memLp_top_const xi)
  simpa only [real_inner_smul_right] using memLp_two_inner_integrable volume hf htest

private theorem originalTimeCutoff_weak_derivative
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f d : Completion.PositiveTime → V)
    (hf : MemLp f 2 nativeEndTailTimeMeasure) (hd : MemLp d 2 nativeEndTailTimeMeasure)
    (hweak : ∀ (xi : V) (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioi (1 : ℝ) →
      -(∫ t, deriv g t.val * inner ℝ (f t) xi ∂nativeEndTailTimeMeasure) =
        ∫ t, g t.val * inner ℝ (d t) xi ∂nativeEndTailTimeMeasure)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (xi : V) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    -(∫ t : ℝ, deriv h t * inner ℝ (originalTimeCutoff chi f t) xi) =
      ∫ t : ℝ, h t * inner ℝ
        (originalTimeCutoff chi d t + originalTimeCutoff (deriv chi) f t) xi := by
  have hdchi : ContDiff ℝ ∞ (deriv chi) := hchi.deriv'
  have hdTail : tsupport (deriv chi) ⊆ Ioi (1 : ℝ) := tsupport_deriv_subset.trans hTail
  let A := fun t : Completion.PositiveTime =>
    (chi t.val * deriv h t.val) * inner ℝ (f t) xi
  let B := fun t : Completion.PositiveTime =>
    (deriv chi t.val * h t.val) * inner ℝ (f t) xi
  let C := fun t : Completion.PositiveTime =>
    (chi t.val * h t.val) * inner ℝ (d t) xi
  have hA : Integrable A nativeEndTailTimeMeasure :=
    originalTime_pairing_integrable f hf xi _
      (hchi.continuous.mul (hh.continuous_deriv (by simp))) hc.mul_right
  have hB : Integrable B nativeEndTailTimeMeasure :=
    originalTime_pairing_integrable f hf xi _ (hdchi.continuous.mul hh.continuous) hc.deriv.mul_right
  have hC : Integrable C nativeEndTailTimeMeasure :=
    originalTime_pairing_integrable d hd xi _ (hchi.continuous.mul hh.continuous) hc.mul_right
  have hprod (t : ℝ) : deriv (fun s => chi s * h s) t =
      deriv chi t * h t + chi t * deriv h t :=
    deriv_mul (hchi.differentiable (by simp) t) (hh.differentiable (by simp) t)
  have hw := hweak xi (fun t => chi t * h t) (hchi.mul hh) hc.mul_right
    (tsupport_mul_subset_left.trans hTail)
  have he : (fun t : Completion.PositiveTime =>
      deriv (fun s => chi s * h s) t.val * inner ℝ (f t) xi) = fun t => B t + A t := by
    funext t
    rw [hprod]
    dsimp [A,B]
    ring
  rw [he,integral_add hB hA] at hw
  change -((∫ t, B t ∂nativeEndTailTimeMeasure) + ∫ t, A t ∂nativeEndTailTimeMeasure) =
    ∫ t, C t ∂nativeEndTailTimeMeasure at hw
  have hleft : (∫ t : ℝ, deriv h t * inner ℝ (originalTimeCutoff chi f t) xi) =
      ∫ t, A t ∂nativeEndTailTimeMeasure := by
    rw [←positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero chi f hTail t ht,inner_zero_left,mul_zero])]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,real_inner_smul_left]
    dsimp [A]
    ring
  have hright : (∫ t : ℝ, h t * inner ℝ
        (originalTimeCutoff chi d t + originalTimeCutoff (deriv chi) f t) xi) =
      (∫ t, C t ∂nativeEndTailTimeMeasure) + ∫ t, B t ∂nativeEndTailTimeMeasure := by
    rw [←positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero chi d hTail t ht,
        originalTimeCutoff_zero (deriv chi) f hdTail t ht,zero_add,inner_zero_left,mul_zero])]
    rw [←integral_add hC hB]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,originalTimeCutoff_atPositive,inner_add_left,
      real_inner_smul_left,real_inner_smul_left]
    dsimp [B,C]
    ring
  rw [hleft,hright]
  linarith

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualBoundarySmallShiftGap ClosedGraphSmallShift
open WeakClosedGraphTimeEnergy

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualCoreVariationShiftedHilbert (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (delta : Bool → ℝ) :
    Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  actualCoreVariationHessianHilbert S hS k b z0 side -
    ((if side then (1 : ℝ) else -1) * delta side) • actualCoreVariationHilbert S (k+1) b z0 side

/-- This forcing is the exact cutoff derivative plus sigma times the
SAME shifted graph output. ActualVariationRegularEndEquation identifies
its unlocalized part with the original physical output minus its actual
background bracket. -/
def actualCoreVariationCutoffForcing (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (delta : Bool → ℝ) (chi : ℝ → ℝ) :
    ℝ → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  originalTimeCutoff chi (actualCoreVariationTimeHilbert S hS k b z0 side) +
    originalTimeCutoff (deriv chi) (actualCoreVariationHilbert S (k+1) b z0 side) +
    (if side then (1 : ℝ) else -1) •
      originalTimeCutoff chi (actualCoreVariationShiftedHilbert S hS k b z0 side delta)

/-- The derivative of the SAME time-cutoff core field. -/
def actualCoreVariationCutoffDerivative (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ) :
    ℝ → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  originalTimeCutoff chi (actualCoreVariationTimeHilbert S hS k b z0 side) +
    originalTimeCutoff (deriv chi) (actualCoreVariationHilbert S (k+1) b z0 side)

/- The already identified physical readouts stay opaque during the
   following compositions. Their actual definitions are unchanged. -/
attribute [local irreducible] actualCoreVariationHilbert actualCoreVariationTimeHilbert
  actualCoreVariationHessianHilbert
set_option backward.isDefEq.respectTransparency true

include hS in
theorem actualCoreVariationCutoff_fields_memLp_compact (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (delta : Bool → ℝ) (chi : ℝ → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi)
    (htail : tsupport chi ⊆ Ioi (1 : ℝ)) :
    MemLp (originalTimeCutoff chi (actualCoreVariationHilbert S (k+1) b z0 side)) 2 volume ∧
    MemLp (originalTimeCutoff chi (actualCoreVariationShiftedHilbert S hS k b z0 side delta)) 2 volume ∧
    MemLp (actualCoreVariationCutoffDerivative S hS k b z0 side chi) 2 volume ∧
    MemLp (actualCoreVariationCutoffForcing S hS k b z0 side delta chi) 2 volume ∧
    HasCompactSupport (originalTimeCutoff chi (actualCoreVariationHilbert S (k+1) b z0 side)) ∧
    HasCompactSupport (originalTimeCutoff chi (actualCoreVariationShiftedHilbert S hS k b z0 side delta)) ∧
    HasCompactSupport (actualCoreVariationCutoffForcing S hS k b z0 side delta chi) := by
  let U := actualCoreVariationHilbert S (k+1) b z0 side
  let D := actualCoreVariationTimeHilbert S hS k b z0 side
  let Z := actualCoreVariationShiftedHilbert S hS k b z0 side delta
  let sigma : ℝ := if side then 1 else -1
  let shift : ℝ := sigma * delta side
  obtain ⟨hU,hD⟩ := actualCoreVariationHilbert_fields_memLp_two S hS k b z0 side
  have hV := actualCoreVariationHessianHilbert_memLp_two S hS k b z0 side
  have hZ : MemLp Z 2 nativeEndTailTimeMeasure := hV.sub (hU.const_smul shift)
  have hUC : MemLp (originalTimeCutoff chi U) 2 volume :=
    (originalTimeCutoff_memLp_norm chi hchi.continuous hcompact htail U hU).1
  have hZC : MemLp (originalTimeCutoff chi Z) 2 volume :=
    (originalTimeCutoff_memLp_norm chi hchi.continuous hcompact htail Z hZ).1
  have hDC : MemLp (actualCoreVariationCutoffDerivative S hS k b z0 side chi) 2 volume :=
    ((originalTimeCutoff_memLp_norm chi hchi.continuous hcompact htail D hD).1).add
      ((originalTimeCutoff_memLp_norm (deriv chi) (hchi.continuous_deriv (by simp)) hcompact.deriv
        (tsupport_deriv_subset.trans htail) U hU).1)
  have hFC : MemLp (actualCoreVariationCutoffForcing S hS k b z0 side delta chi) 2 volume :=
    hDC.add (hZC.const_smul sigma)
  have hcUC : HasCompactSupport (originalTimeCutoff chi U) :=
    originalTimeCutoff_hasCompactSupport chi U hcompact
  have hcZC : HasCompactSupport (originalTimeCutoff chi Z) :=
    originalTimeCutoff_hasCompactSupport chi Z hcompact
  have hcDC : HasCompactSupport (actualCoreVariationCutoffDerivative S hS k b z0 side chi) :=
    (originalTimeCutoff_hasCompactSupport chi D hcompact).add
      (originalTimeCutoff_hasCompactSupport (deriv chi) U hcompact.deriv)
  exact ⟨hUC,hZC,hDC,hFC,hcUC,hcZC,hcDC.add hcZC.smul_left⟩

include hS in
/-- The SAME cutoff pair remains in the shifted ORIGINAL minimal graph. -/
theorem actualCoreVariationCutoff_shifted_graph_ae (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (delta : Bool → ℝ)
    (anchor : physicalEndOpen S.completion side) (chi : ℝ → ℝ)
    (htail : tsupport chi ⊆ Ioi (1 : ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (originalTimeCutoff chi (actualCoreVariationHilbert S (k+1) b z0 side) t,
        originalTimeCutoff chi (actualCoreVariationShiftedHilbert S hS k b z0 side delta) t) ∈
      shiftedGraph (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).graph
        ((if side then (1 : ℝ) else -1) * delta side) := by
  exact TimeCutoffShiftedGraph.originalTimeCutoff_shifted_graph_ae
    (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph
    ((if side then (1 : ℝ) else -1) * delta side)
    (actualCoreVariationHilbert S (k+1) b z0 side)
    (actualCoreVariationHessianHilbert S hS k b z0 side)
    (actualCoreVariationHilbert_graph_ae S hS k b z0 side anchor) chi htail

include hS in
/-- The actual weak time equation retains chi-prime times the SAME full
field. This helper supplies every forcing input for the energy theorem. -/
theorem actualCoreVariationCutoff_weak_forced (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (delta : Bool → ℝ) (chi : ℝ → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi)
    (htail : tsupport chi ⊆ Ioi (1 : ℝ))
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    -(∫ t, deriv h t * inner ℝ
        (originalTimeCutoff chi (actualCoreVariationHilbert S (k+1) b z0 side) t) xi) +
      (if side then (1 : ℝ) else -1) *
        (∫ t, h t * inner ℝ (originalTimeCutoff chi
          (actualCoreVariationShiftedHilbert S hS k b z0 side delta) t) xi) =
      ∫ t, h t * inner ℝ (actualCoreVariationCutoffForcing S hS k b z0 side delta chi t) xi := by
  let U := actualCoreVariationHilbert S (k+1) b z0 side
  let D := actualCoreVariationTimeHilbert S hS k b z0 side
  let Z := actualCoreVariationShiftedHilbert S hS k b z0 side delta
  let UC := originalTimeCutoff chi U
  let ZC := originalTimeCutoff chi Z
  let DC := actualCoreVariationCutoffDerivative S hS k b z0 side chi
  let FC := actualCoreVariationCutoffForcing S hS k b z0 side delta chi
  let sigma : ℝ := if side then 1 else -1
  obtain ⟨hU,hD⟩ := actualCoreVariationHilbert_fields_memLp_two S hS k b z0 side
  obtain ⟨_,hZC,hDC,_,_,_,_⟩ := actualCoreVariationCutoff_fields_memLp_compact
    S hS k b z0 side delta chi hchi hcompact htail
  have hw := originalTimeCutoff_weak_derivative U D hU hD
    (fun xi g hg hgc hgt =>
      (actualCoreVariationHilbert_weak_time S hS k b z0 side xi g hg hgc hgt).2.2)
    chi hchi hcompact htail xi h hh hhc
  have hID := realTime_pairing_integrable DC hDC xi h hh.continuous hhc
  have hIZ := realTime_pairing_integrable ZC hZC xi h hh.continuous hhc
  have he : (fun t => h t*inner ℝ (FC t) xi) =
      fun t => h t*inner ℝ (DC t) xi + sigma*(h t*inner ℝ (ZC t) xi) := by
    funext t
    change h t*inner ℝ (DC t+sigma • ZC t) xi = _
    rw [inner_add_left,real_inner_smul_left]
    ring
  change -(∫ t, deriv h t*inner ℝ (UC t) xi) + sigma*(∫ t, h t*inner ℝ (ZC t) xi) =
    ∫ t, h t*inner ℝ (FC t) xi
  rw [he,integral_add hID (hIZ.const_mul sigma),integral_const_mul]
  exact congrArg (fun r : ℝ => r+sigma*(∫ t, h t*inner ℝ (ZC t) xi)) hw

include hS in
/-- Geometry chooses epsilon BEFORE delta, profile, background, solution
or variation. Only the exact two-sign full-graph gap is used. The theorem
is unchanged; its actual input facts are proved separately above. -/
theorem exists_actualCoreVariationLocalizedTimeEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (k : ℕ)
            (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 (k+1))
            (side : Bool) (anchor : physicalEndOpen S.completion side)
            (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi →
            tsupport chi ⊆ Ioi (1 : ℝ) →
            c side * (eLpNorm
              (originalTimeCutoff chi (actualCoreVariationHilbert S (k+1) b z0 side)) 2 volume).toReal ≤
              (eLpNorm (actualCoreVariationCutoffForcing S hS k b z0 side delta chi) 2 volume).toReal := by
  obtain ⟨epsilon,hepsilon,hgap⟩ := exists_actualBoundarySmallShiftGap S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hcGap⟩ := hgap delta hdelta
  refine ⟨c,hc,?_⟩
  intro k b side anchor chi hchi hcompact htail
  let E : Type _ := H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let T : E →ₗ.[ℝ] E := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  let sigma : ℝ := if side then 1 else -1
  let shift := sigma * delta side
  let G := shiftedGraph T.graph shift
  have hclosed : IsClosed (T.graph : Set (E × E)) := nativeClosedConeHessian_isClosed _ _ _ _ _ _
  have hTsym : T.IsFormalAdjoint T := nativeClosedConeHessian_symmetric _ _ _ _ _ _
  have hsym : ∀ a b c d : E, (a,b) ∈ T.graph → (c,d) ∈ T.graph →
      inner ℝ b c = inner ℝ a d := by
    intro a b c d hab hcd
    obtain ⟨x,hx,hTx⟩ := T.mem_graph_iff.mp hab
    obtain ⟨y,hy,hTy⟩ := T.mem_graph_iff.mp hcd
    simpa only [hx,hy,hTx,hTy] using hTsym x y
  have hshift : |shift| = delta side := by
    cases side <;> simp [shift,sigma,abs_of_pos (hdelta _).1]
  have hGgap (x y : E) (hxy : (x,y) ∈ G) : c side * ‖x‖ ≤ ‖y‖ := by
    have h := hcGap side x (y+shift • x) hxy shift hshift
    simpa only [add_sub_cancel_right] using h
  obtain ⟨hU,hZ,_,hF,hcU,hcZ,hcF⟩ := actualCoreVariationCutoff_fields_memLp_compact
    S hS k b z0 side delta chi hchi hcompact htail
  exact weak_closedGraph_gap_energy G (shiftedGraph_isClosed T.graph hclosed shift)
    (shiftedGraph_symmetric T.graph hsym shift) (c side) sigma (hc side).le
    (by cases side <;> norm_num [sigma]) hGgap _ _ _
    (actualCoreVariationCutoff_shifted_graph_ae S hS k b z0 side delta anchor chi htail)
    hU hZ hF hcU hcZ hcF
    (actualCoreVariationCutoff_weak_forced S hS k b z0 side delta chi hchi hcompact htail)

#print axioms actualCoreVariationCutoff_fields_memLp_compact
#print axioms actualCoreVariationCutoff_shifted_graph_ae
#print axioms actualCoreVariationCutoff_weak_forced
#print axioms exists_actualCoreVariationLocalizedTimeEnergy
end KnotHolonomy.ContractRevision20261030.ActualVariationLocalizedTimeEnergy
end
