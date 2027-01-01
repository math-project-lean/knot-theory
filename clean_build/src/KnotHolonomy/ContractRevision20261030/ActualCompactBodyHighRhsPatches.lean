import KnotHolonomy.ContractRevision20261030.ActualReferenceHighRhsLocalBounds
import KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches

set_option synthInstance.maxHeartbeats 1000000

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY. Fixed compact-body patches for the SAME low pair Bx = Jy.

The already defined closed fiber product carries the original pair norm
and genuine high-target norm. Its ordinary/full-normal local high readout
is used directly, so no new localized forcing norm, higher jet of x, weak
equation, or integrability premise is needed here. The ambient time<=4
body is genuinely compact, including the removed surface. Only finitely
many fixed readouts are summed. This module supplies no all-shift bound.

Geometry and cutoffs precede D0. Readout operators and their finite
constant follow the fixed D0 and precede x,y. This is exactly the existing
supplier's quantifier order, not an asserted D0-uniform estimate. The
supplier ActualReferenceHighRhsLocalBounds remains SOURCE_ONLY until its
own matching kernel-on source/native/log/receipt gate passes.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualCompactBodyHighRhsPatches
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDDomains
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCovariantCalculus NativeAxisCurvatureUniqueness
open NativeOriginalComplementAnchor NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartCutoff ActualCanonicalCoverCutoff ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferenceHighRhsLocalBounds ActualBaselineFixedLocalPatches ActualAmbientEndTranslation

/-- The original cutoff producer is applied to a compact thickening of E.
Thus its literal pointwise-one output supplies the needed germ on E. -/
private theorem compactBodyCutoff (E U : Set (Model 4))
    (hE : IsCompact E) (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ psi : ActualNormalCompactTest U,
      ∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨B,hB,hEB,hBU⟩ := exists_compact_between hE hU hEU
  obtain ⟨psi,hpsi,hc,hsub,hOne,_⟩ := nativeCompactCutoff_exists B U hB hU hBU
  refine ⟨⟨psi,hpsi,hc,hsub⟩,?_⟩
  intro z hz
  filter_upwards [isOpen_interior.mem_nhds (hEB hz)] with w hw
  exact hOne w (interior_subset hw)

abbrev ActualCompactBodyHighReadout (ell : ℕ) :=
  (Fin 1 → Fin 4) → Fin coefficientDimension → H^{(ell : ℝ)+1}(Model 4,ℂ)

private theorem finiteSquareBound {ι : Type*} [Fintype ι]
    (r c : ι → ℝ) (M : ℝ) (hr : ∀ i, 0 ≤ r i)
    (hbound : ∀ i, r i ≤ c i*M) :
    (∑ i, (r i)^2) ≤ (∑ i, (c i)^2)*M^2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    (pow_le_pow_left₀ (hr i) (hbound i) 2).trans_eq (mul_pow _ _ _))

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

local instance actualHighRhs_normedAddCommGroup
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    NormedAddCommGroup (actualReferenceHighRhsSpace S D0) :=
  (actualReferenceHighRhsSubmodule S D0).normedAddCommGroup

local instance actualHighRhs_seminormedAddCommGroup
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    SeminormedAddCommGroup (actualReferenceHighRhsSpace S D0) :=
  (actualHighRhs_normedAddCommGroup S D0).toSeminormedAddCommGroup

structure ActualCompactOrdinaryHighPatch (ell : ℕ) where
  point : ASDGeometry.Complement S.completion
  domain : Set (Model 4)
  domain_open : IsOpen domain
  domain_subset : domain ⊆ chartDomain AdjointModel (V := Fiber S.bundle) point
  inner : Set (Model 4)
  inner_compact : IsCompact inner
  inner_subset : inner ⊆ domain
  center_inner : extChartAt (𝓡 4) point point ∈ interior inner
  cutoff : ActualNormalCompactTest domain
  cutoff_one_nhds : ∀ z ∈ inner, cutoff.fn =ᶠ[𝓝 z] (fun _ => 1)
  readout : ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
    actualGraphRealizes S (fun _ => 0) D0 →
      actualReferenceHighRhsSpace S D0 →L[ℝ] ActualCompactBodyHighReadout ell
  readout_same : ∀ D0 hD0 x index out, (readout D0 hD0 x index out).toDistr =
    (actualChartCutoffMap S hS point 1 0 0 index out cutoff.fn cutoff.smooth cutoff.compact
      (cutoff.subset.trans domain_subset) (actualReferencePairValue S D0 x.val.1) : 𝓢'(Model 4,ℂ))
  ambient : Set (Completion.Ambient d)
  ambient_open : IsOpen ambient
  center_ambient : point.val ∈ ambient
  ambient_subset : ambient ⊆ (fun z => ((extChartAt (𝓡 4) point).symm z).val) '' interior inner

structure ActualCompactNormalHighPatch (ell : ℕ) where
  anchor : ASDGeometry.Complement S.completion
  surface : Completion.Surface d
  center : Model 4
  center_source : center ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts surface).chart
  center_axis : ASDGeometry.normalProjection center = 0
  domain : Set (Model 4)
  domain_open : IsOpen domain
  domain_subset : domain ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts surface).chart
  inner : Set (Model 4)
  inner_compact : IsCompact inner
  inner_subset : inner ⊆ domain
  center_inner : center ∈ interior inner
  inner_saturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
    (ASDGeometry.normalUniformizingCoordinates nu '' inner) ⊆ inner
  cutoff : ActualNormalCompactTest domain
  cutoff_one_nhds : ∀ z ∈ inner, cutoff.fn =ᶠ[𝓝 z] (fun _ => 1)
  readout : ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
    actualGraphRealizes S (fun _ => 0) D0 →
      actualReferenceHighRhsSpace S D0 →L[ℝ] ActualCompactBodyHighReadout ell
  readout_same : ∀ D0 hD0 x index out, (readout D0 hD0 x index out).toDistr =
    (actualCoverCutoffMap S hS anchor surface 1 0 0 index out cutoff.fn cutoff.smooth cutoff.compact
      (cutoff.subset.trans domain_subset) (actualReferencePairValue S D0 x.val.1) : 𝓢'(Model 4,ℂ))
  ambient : Set (Completion.Ambient d)
  ambient_open : IsOpen ambient
  center_ambient : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts surface).chart center ∈ ambient
  ambient_subset : ambient ⊆ ASDGeometry.uniformizingMap S.completion nu
    (S.atlas.charts surface).chart '' interior inner

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hphi in
theorem exists_actualCompactOrdinaryHighPatch
    (ell : ℕ) (hell : ell ≤ S.order-1) (q : ASDGeometry.Complement S.completion) :
    ∃ a : ActualCompactOrdinaryHighPatch S hS ell,
      a.point = q ∧ q.val ∈ a.ambient := by
  classical
  let z0 := extChartAt (𝓡 4) q q
  have hz : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q :=
    nativeTensorChartBase_chart_mem AdjointModel q q
      (nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q)
  obtain ⟨Q,hQU,hQ,hzQ,hbounds⟩ := actualReferenceHighRhsOrdinary_local_bounded_map
    S hS hphi q z0 hz ell hell
  obtain ⟨E,hE,hzE,hEQ⟩ := exists_compact_subset hQ hzQ
  obtain ⟨psi,hpsi⟩ := compactBodyCutoff E Q hE hQ hEQ
  have hmaps : ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
      ∀ hD0 : actualGraphRealizes S (fun _ => 0) D0,
      ∃ R : actualReferenceHighRhsSpace S D0 →L[ℝ] ActualCompactBodyHighReadout ell,
        ∀ x index out, (R x index out).toDistr =
          (actualChartCutoffMap S hS q 1 0 0 index out psi.fn psi.smooth psi.compact
            (psi.subset.trans hQU) (actualReferencePairValue S D0 x.val.1) : 𝓢'(Model 4,ℂ)) := by
    intro D0 hD0
    choose R hR hRn using fun (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) =>
      hbounds D0 hD0 index out psi.fn psi.smooth psi.compact psi.subset
    refine ⟨ContinuousLinearMap.pi (fun index => ContinuousLinearMap.pi (R index)),?_⟩
    intro x index out
    exact hR index out x
  choose R hR using hmaps
  let V0 := (extChartAt (𝓡 4) q).source ∩ (extChartAt (𝓡 4) q) ⁻¹' interior E
  have hV0 : IsOpen V0 := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_interior
  have hqV0 : q ∈ V0 := ⟨mem_extChartAt_source q,hzE⟩
  let V := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) '' V0
  have hV : IsOpen V := S.completion.complementOpen.isOpen.isOpenMap_subtype_val V0 hV0
  have hVsub : V ⊆ (fun z => ((extChartAt (𝓡 4) q).symm z).val) '' interior E := by
    rintro p ⟨r,hr,rfl⟩
    exact ⟨extChartAt (𝓡 4) q r,hr.2,
      congrArg Subtype.val ((extChartAt (𝓡 4) q).left_inv hr.1)⟩
  exact ⟨{
    point := q, domain := Q, domain_open := hQ, domain_subset := hQU
    inner := E, inner_compact := hE, inner_subset := hEQ, center_inner := hzE
    cutoff := psi, cutoff_one_nhds := hpsi, readout := R, readout_same := hR
    ambient := V, ambient_open := hV, center_ambient := ⟨q,hqV0,rfl⟩,
    ambient_subset := hVsub },rfl,⟨q,hqV0,rfl⟩⟩

include hphi in
theorem exists_actualCompactNormalHighPatch
    (ell : ℕ) (hell : ell ≤ S.order-1) (s : Completion.Surface d) :
    ∃ a : ActualCompactNormalHighPatch S hS ell,
      a.surface = s ∧ Completion.surfaceMap d s ∈ a.ambient := by
  classical
  let C := (S.atlas.charts s).chart
  let z0 := C.chart.symm (Completion.surfaceMap d s)
  let q0 := nativeOriginalComplementAnchor S.completion
  have hp : Completion.surfaceMap d s ∈ C.chart.target := S.atlas.covers_surface s
  have hzC : z0 ∈ C.chart.source := C.chart.map_target hp
  have haxis : ASDGeometry.normalProjection z0 = 0 := by
    apply (normalProjection_eq_zero_iff z0).mpr
    exact (C.surface_iff z0 hzC).mp (by
      rw [C.chart.right_inv hp]
      exact mem_range_self s)
  have hzSource : z0 ∈ ASDGeometry.uniformizingSource S.completion nu C :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion nu C s hp
  have hbase : ASDGeometry.uniformizingMap S.completion nu C z0 = Completion.surfaceMap d s := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates nu z0) = _
    rw [normalUniformizingCoordinates_eq_self_of_axis nu z0 haxis]
    exact C.chart.right_inv hp
  obtain ⟨Q,hQU,hQ,hzQ,hbounds⟩ := actualReferenceHighRhsNormal_local_bounded_map
    S hS hphi q0 s z0 hzSource ell hell
  obtain ⟨E,hE,hzE,hEQ,hEsat⟩ := exists_actualAxisSaturatedCompact nu z0 haxis Q hQ hzQ
  obtain ⟨psi,hpsi⟩ := compactBodyCutoff E Q hE hQ hEQ
  have hmaps : ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
      ∀ hD0 : actualGraphRealizes S (fun _ => 0) D0,
      ∃ R : actualReferenceHighRhsSpace S D0 →L[ℝ] ActualCompactBodyHighReadout ell,
        ∀ x index out, (R x index out).toDistr =
          (actualCoverCutoffMap S hS q0 s 1 0 0 index out psi.fn psi.smooth psi.compact
            (psi.subset.trans hQU) (actualReferencePairValue S D0 x.val.1) : 𝓢'(Model 4,ℂ)) := by
    intro D0 hD0
    choose R hR hRn using fun (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) =>
      hbounds D0 hD0 index out psi.fn psi.smooth psi.compact psi.subset
    refine ⟨ContinuousLinearMap.pi (fun index => ContinuousLinearMap.pi (R index)),?_⟩
    intro x index out
    exact hR index out x
  choose R hR using hmaps
  have hn : ASDGeometry.uniformizingMap S.completion nu C '' interior E ∈
      𝓝 (Completion.surfaceMap d s) := by
    rw [← hbase]
    exact actualUniformizingMap_axis_image_mem_nhds S.completion nu hS.metric.1 C
      z0 hzSource haxis (isOpen_interior.mem_nhds hzE)
  obtain ⟨V,hVsub,hV,hpV⟩ := mem_nhds_iff.mp hn
  refine ⟨{
    anchor := q0, surface := s, center := z0, center_source := hzSource, center_axis := haxis
    domain := Q, domain_open := hQ, domain_subset := hQU
    inner := E, inner_compact := hE, inner_subset := hEQ, center_inner := hzE
    inner_saturated := hEsat, cutoff := psi, cutoff_one_nhds := hpsi
    readout := R, readout_same := hR, ambient := V, ambient_open := hV,
    center_ambient := ?_, ambient_subset := hVsub },rfl,hpV⟩
  rwa [hbase]

abbrev ActualCompactBodyHighPatch (ell : ℕ) :=
  ActualCompactNormalHighPatch S hS ell ⊕ ActualCompactOrdinaryHighPatch S hS ell

namespace ActualCompactBodyHighPatch
variable {S hS} {ell : ℕ}

def ambient (a : ActualCompactBodyHighPatch S hS ell) : Set (Completion.Ambient d) :=
  a.elim (fun p => p.ambient) (fun p => p.ambient)

theorem ambient_open (a : ActualCompactBodyHighPatch S hS ell) : IsOpen a.ambient := by
  cases a with
  | inl p => exact p.ambient_open
  | inr p => exact p.ambient_open

def readout (a : ActualCompactBodyHighPatch S hS ell)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) :
    actualReferenceHighRhsSpace S D0 →L[ℝ] ActualCompactBodyHighReadout ell :=
  a.elim (fun p => p.readout D0 hD0) (fun p => p.readout D0 hD0)

theorem readout_norm_le (a : ActualCompactBodyHighPatch S hS ell)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferenceHighRhsSpace S D0) :
    ‖a.readout D0 hD0 x‖ ≤ ‖a.readout D0 hD0‖*(‖x.val.1‖+‖x.val.2‖) := by
  have hx : ‖x‖ ≤ ‖x.val.1‖+‖x.val.2‖ := by
    change max ‖x.val.1‖ ‖x.val.2‖ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  exact (a.readout D0 hD0).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_left hx (a.readout D0 hD0).opNorm_nonneg)
end ActualCompactBodyHighPatch

include hphi in
theorem exists_actualCompactBodyHighPatch
    (ell : ℕ) (hell : ell ≤ S.order-1) (p : Completion.Ambient d) :
    ∃ a : ActualCompactBodyHighPatch S hS ell, p ∈ a.ambient := by
  classical
  by_cases hs : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨s,rfl⟩ := hs
    obtain ⟨a,_,ha⟩ := exists_actualCompactNormalHighPatch S hS hphi ell hell s
    exact ⟨Sum.inl a,ha⟩
  · let q : ASDGeometry.Complement S.completion := ⟨p,hs⟩
    obtain ⟨a,_,ha⟩ := exists_actualCompactOrdinaryHighPatch S hS hphi ell hell q
    exact ⟨Sum.inr a,ha⟩

/-- The SAME low pair and genuine high RHS enter the complete fiber
product by the actual equation, not by a new regularity assumption. -/
def actualHighRhsElement
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
    (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y) :
    actualReferenceHighRhsSpace S D0 :=
  ⟨(x,y),by
    change actualReferencePairOutput S D0 x - actualHighToBaseTarget S y = 0
    rw [hout,sub_self]⟩

include hphi in
/-- The actual compact ambient C4 body, including its axis, has a finite
family of canonical H^(ell+1) readouts. A global pair/target norm is used
only this finite number of times. There is no translated-end assertion. -/
theorem actualCompactBodyHighRhs_finite_patches
    (ell : ℕ) (hell : ell ≤ S.order-1) :
    ∃ t : Finset {p : Completion.Ambient d | actualAttachedTime d p ≤ (4 : ℝ)},
      ∃ a : t → ActualCompactBodyHighPatch S hS ell,
        (∀ p : Completion.Ambient d, actualAttachedTime d p ≤ 4 →
          ∃ i : t, p ∈ (a i).ambient) ∧
        ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
          (hD0 : actualGraphRealizes S (fun _ => 0) D0),
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
              (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y),
              (∑ i : t, ‖(a i).readout D0 hD0 (actualHighRhsElement S D0 x y hout)‖^2) ≤
                C*(‖x‖+‖y‖)^2 := by
  classical
  let A := {p : Completion.Ambient d | actualAttachedTime d p ≤ (4 : ℝ)}
  have hA : IsCompact A := nativeAttachedTime_sublevel_isCompact d 4
  have hlocal (p : A) : ∃ a : ActualCompactBodyHighPatch S hS ell, p.val ∈ a.ambient :=
    exists_actualCompactBodyHighPatch S hS hphi ell hell p.val
  choose a ha using hlocal
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover (fun p : A => (a p).ambient)
    (fun p => (a p).ambient_open) (by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,ha ⟨p,hp⟩⟩)
  let b : t → ActualCompactBodyHighPatch S hS ell := fun i => a i.val
  refine ⟨t,b,?_,?_⟩
  · intro p hp
    obtain ⟨i,hit,hpi⟩ := Set.mem_iUnion₂.mp (ht hp)
    exact ⟨⟨i,hit⟩,hpi⟩
  · intro D0 hD0
    let c0 : t → ℝ := fun i => ‖(b i).readout D0 hD0‖
    let C : ℝ := ∑ i : t, (c0 i)^2
    refine ⟨C,Finset.sum_nonneg (fun i _ => sq_nonneg _),?_⟩
    intro x y hout
    let v := actualHighRhsElement S D0 x y hout
    apply finiteSquareBound
      (fun i : t => ‖(b i).readout D0 hD0 v‖)
      c0 (‖x‖+‖y‖)
      (fun i => norm_nonneg _)
    intro i
    exact (b i).readout_norm_le D0 hD0 v

#print axioms exists_actualCompactOrdinaryHighPatch
#print axioms exists_actualCompactNormalHighPatch
#print axioms ActualCompactBodyHighPatch.readout_norm_le
#print axioms exists_actualCompactBodyHighPatch
#print axioms actualCompactBodyHighRhs_finite_patches
end KnotHolonomy.ContractRevision20261030.ActualCompactBodyHighRhsPatches
end
