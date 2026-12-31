import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDLowerNativeJetsHaveTheirActualFirstOrderCarrier
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactSetsRetainTheirNativeFirstSlotRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisWindowsKeepTheirActualCompactLowerNativeSlots

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly
universe u

def ExpectedWholeB2273 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ (k : ℕ) (X : Submodule ℝ (ASDLinearization.SourceSpace S.measure k)),
    (X : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k →
    ∀ (A : Set (Completion.Ambient disk)), IsCompact A →
    let V : Set P := (fun q : P => q.val) ⁻¹' A;
    ∀ (j : Fin k),
      let i : Fin (k+1) := ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩;
      let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val;
      let L := Lp F 2 S.measure;
      ∃ Jc : X →L[ℝ] L,
        ‖Jc‖ ≤ (1 : ℝ) ∧ IsCompactOperator (Jc : X → L) ∧
        ∀ x : X, (fun q : P => Jc x q) =ᵐ[S.measure]
          V.indicator (fun q : P => x.val.ofLp i q)


open Metric
open scoped MeasureTheory
open private cutLp cutLp_value cutLp_norm_le cutLp_of_subset compact_cutLp_finite_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLowerNativeJetsHaveTheirActualFirstOrderCarrier
open OriginalASDRegularCompactSetsRetainTheirNativeFirstSlotRellich
open OriginalASDAxisWindowsKeepTheirActualCompactLowerNativeSlots

section OriginalLowerCuts

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega) (k : ℕ)

local notation "P" => ASDGeometry.Complement S.completion
local notation "E4" => Model 4
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

variable (X : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hX : (X : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (j : Fin k)

local notation "I" => (Fin.mk j.val (Nat.lt_trans j.isLt (Nat.lt_succ_self k)) : Fin (k + 1))
local notation "F₀" =>
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
local notation "L₀" => Lp F₀ 2 S.measure

private def lowerSlot : X →L[ℝ] L₀ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun i : Fin (k+1) => Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val)
      2 S.measure) I).comp X.subtypeL

private theorem cut_eq_of_original_slot {V : Set P} (hV : MeasurableSet V)
    (R : X →L[ℝ] L₀)
    (hRead : ∀ x : X, (fun q : P => R x q) =ᵐ[S.measure]
      V.indicator (fun q : P => x.val.ofLp I q)) :
    (cutLp S.measure V hV).comp (lowerSlot S k X j) = R := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  exact (cutLp_value S.measure V hV (lowerSlot S k X j x)).trans (hRead x).symm

include hX in
private theorem regular_compact_cut
    (hGeom : S.GeometryConditions) (A : Set P) (hA : IsCompact A) (hM : MeasurableSet A) :
    IsCompactOperator ((cutLp S.measure A hM).comp (lowerSlot S k X j) : X → L₀) := by
  classical
  have hXeq : X = originalNativeSobolevSubmodule S 1 k :=
    SetLike.coe_injective (hX.trans
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k).symm)
  subst X
  obtain ⟨shift, _, hSlots, _⟩ := the_original_asd_lower_native_jets_have_their_actual_first_order_carrier S hGeom 1 k j.val j.isLt
  let p := CovariantSobolev.tensorRank 1 j.val
  let Y := originalNativeSobolevSubmodule S p 1
  obtain ⟨R, _, hR, hRval⟩ := the_same_original_regular_compact_sets_retain_their_native_first_slot_rellich S hGeom p Y
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p 1) A hA
  let J : originalNativeSobolevSubmodule S 1 k →L[ℝ] L₀ := R.comp shift
  have hJ : IsCompactOperator (J : originalNativeSobolevSubmodule S 1 k → L₀) :=
    hR.comp_clm shift
  have hJval (x : originalNativeSobolevSubmodule S 1 k) :
      (fun q : P => J x q) =ᵐ[S.measure] A.indicator (fun q : P => x.val.ofLp I q) := by
    filter_upwards [hRval (shift x), hSlots x (0 : Fin 2)] with q hq hSlot
    change R (shift x) q = A.indicator (fun q : P => x.val.ofLp I q) q
    rw [hq]
    by_cases hqA : q ∈ A
    · rw [Set.indicator_of_mem hqA, Set.indicator_of_mem hqA]
      ext a
      rcases a with ⟨w, c⟩
      -- The rank transport at order zero is the identity on the original tensor indices.
      exact hSlot w c
    · rw [Set.indicator_of_notMem hqA, Set.indicator_of_notMem hqA]
  rwa [cut_eq_of_original_slot S k _ j hM J hJval]

set_option linter.style.haveILetI false in
include hX in
private theorem every_point_has_open_compact_cut
    (hGeom : S.GeometryConditions) (q : Completion.Ambient disk) :
    ∃ O : Set (Completion.Ambient disk), IsOpen O ∧ q ∈ O ∧
      ∃ hV : MeasurableSet ((fun a : P => a.val) ⁻¹' O),
        IsCompactOperator ((cutLp S.measure ((fun a : P => a.val) ⁻¹' O) hV).comp
          (lowerSlot S k X j) : X → L₀) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let ι : P → Completion.Ambient disk := Subtype.val
  have hi : Continuous ι := continuous_subtype_val
  by_cases hq : q ∈ range (Completion.surfaceMap disk)
  · obtain ⟨s, rfl⟩ := hq
    let C := (S.atlas.charts s).chart.chart
    let b := Completion.surfaceMap disk s
    have hb : b ∈ C.target := by
      change b ∈ (S.atlas.charts s).chart.chart.target
      rw [hGeom.atlasReduction.1 s]
      exact hGeom.metric.2.1.1 s
    have hb' : C.symm b ∈ C.source := C.map_target hb
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.closedBall (C.symm b) ε ⊆ C.source :=
      Metric.nhds_basis_closedBall.mem_iff.mp (C.open_source.mem_nhds hb')
    let Q := Metric.closedBall (C.symm b) ε
    let O := C.target ∩ C.symm ⁻¹' Metric.ball (C.symm b) ε
    have hO : IsOpen O := C.isOpen_inter_preimage_symm Metric.isOpen_ball
    have hV : MeasurableSet (ι ⁻¹' O) := (hO.preimage hi).measurableSet
    obtain ⟨R, _, hR, hRead⟩ := the_original_asd_axis_windows_keep_their_actual_compact_lower_native_slots S hGeom k X hX s Q
      (isCompact_closedBall _ _) hball (ι ⁻¹' O) hV
      (fun a ha => ⟨ha.1, Metric.ball_subset_closedBall ha.2⟩) j
    refine ⟨O, hO, ⟨hb, Metric.mem_ball_self hε⟩, hV, ?_⟩
    change IsCompactOperator ((cutLp S.measure (ι ⁻¹' O) hV).comp (lowerSlot S k X j) : X → L₀)
    rwa [cut_eq_of_original_slot S k X j hV R hRead]
  · let a : P := ⟨q, hq⟩
    letI : LocallyCompactSpace P := Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
    obtain ⟨A, hA, haA⟩ := exists_compact_mem_nhds a
    let W := interior A
    let O := ι '' W
    have hO : IsOpen O :=
      S.completion.complementOpen.isOpen.isOpenMap_subtype_val W isOpen_interior
    have hV : MeasurableSet (ι ⁻¹' O) := (hO.preimage hi).measurableSet
    have hM : MeasurableSet A := hA.isClosed.measurableSet
    have hVA : ι ⁻¹' O ⊆ A := by
      rintro x ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.val_injective hyx
      exact hxy ▸ interior_subset hy
    have hC := regular_compact_cut S k X hX j hGeom A hA hM
    refine ⟨O, hO, ⟨a, mem_interior_iff_mem_nhds.mpr haA, rfl⟩, hV, ?_⟩
    change IsCompactOperator ((cutLp S.measure (ι ⁻¹' O) hV).comp (lowerSlot S k X j) : X → L₀)
    rw [cutLp_of_subset S.measure (ι ⁻¹' O) hV hM hVA, ContinuousLinearMap.comp_assoc]
    exact hC.clm_comp (cutLp S.measure (ι ⁻¹' O) hV)

end OriginalLowerCuts

set_option linter.style.haveILetI false in
/-- A compact ambient subset gives a compact read of every strictly lower physical native slot. -/
theorem the_original_asd_physical_compact_sets_read_every_lower_native_jet_compactly
    : ExpectedWholeB2273.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom k X hX A hA V j i F L
  have hi : Continuous (fun q : P => q.val) := continuous_subtype_val
  have hV : MeasurableSet V := (hA.isClosed.preimage hi).measurableSet
  let J := lowerSlot S k X j
  let JK := (cutLp S.measure V hV).comp J
  refine ⟨JK, ?_, ?_, fun x => cutLp_value S.measure V hV (J x)⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖cutLp S.measure V hV (J x)‖ ≤ ‖x‖
    calc
      _ ≤ ‖J x‖ :=
        ((cutLp S.measure V hV).le_opNorm (J x)).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (cutLp_norm_le S.measure V hV) (norm_nonneg (J x)))
      _ ≤ ‖x‖ := PiLp.norm_apply_le x.val i
  · choose O hO hmem hW hcompact using
      (every_point_has_open_compact_cut S k X hX j hGeom)
    obtain ⟨indices, hCover⟩ :=
      hA.elim_finite_subcover O hO (fun q _ => Set.mem_iUnion.mpr ⟨q, hmem q⟩)
    let W (q : Completion.Ambient disk) := (fun a : P => a.val) ⁻¹' O q
    apply compact_cutLp_finite_cover S.measure V hV J W hW hcompact indices
    intro q hq
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hCover hq)
    obtain ⟨hbI, hbO⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hbI, hbO⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly
