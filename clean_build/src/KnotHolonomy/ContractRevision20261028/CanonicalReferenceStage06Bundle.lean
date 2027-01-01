import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage04Bundle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage05Bundle

/-! E26 canonical reference exact-body qualification stage. Only import headers and anonymous scope boundaries differ. No claim of qualification or adoption before actual native gates. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryLocalComparison -/
section

/-!
The first actual primitive for comparing two ORIGINAL smooth structures H1
and H0 on the SAME prescribed reduced range/induced total topology.

At every original surface point x, use the genuine H0 and H1 atlas frames.
Their value at x determines one constant complex coefficient. The resulting
local fiber map equals the physical identity at x, has a constant expression
between those actual frames, and on an explicitly constructed open neighborhood
its coefficient relative to the physical identity has positive real part.
This supplies real nonvanishing/convexity data for later smooth PU assembly.

The physical identity is used only as a continuous comparison, never assumed
smooth or unitary between H0 and H1. No desired global isomorphism, reference
transport, collar equality, integral identity or integer is an input or output.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryLocalComparison

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local notation "L" => ReducedFiber E R

/-- A genuine chosen chart in the supplied original H, with no replacement
of the prescribed total-space topology. -/
def actualReducedGeometryChart (H : ReducedLineGeometry E R) (x : Surface d) :
    Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ L → Surface d) := by
  letI := H.fiberBundle
  exact trivializationAt ℂ L x

instance actualReducedGeometryChart_complexLinear (H : ReducedLineGeometry E R) (x : Surface d) :
    (actualReducedGeometryChart G E R H x).IsLinear ℂ := by
  letI := H.fiberBundle
  letI := H.complexBundle
  change (trivializationAt ℂ L x).IsLinear ℂ
  infer_instance

theorem actualReducedGeometryChart_mem (H : ReducedLineGeometry E R) (x : Surface d) :
    x ∈ (actualReducedGeometryChart G E R H x).baseSet := by
  letI := H.fiberBundle
  exact mem_baseSet_trivializationAt ℂ L x

theorem actualReducedGeometryChart_atlas (H : ReducedLineGeometry E R) (x : Surface d) :
    letI := H.fiberBundle
    MemTrivializationAtlas (actualReducedGeometryChart G E R H x) := by
  letI := H.fiberBundle
  change MemTrivializationAtlas (trivializationAt ℂ L x)
  infer_instance

variable (H1 H0 : ReducedLineGeometry E R)
local notation "e0" => actualReducedGeometryChart G E R H0
local notation "e1" => actualReducedGeometryChart G E R H1

/-- The constant is determined by the actual two frame vectors at x. -/
def actualReducedGeometryComparisonConstant (x : Surface d) : ℂ := by
  letI := H0.fiberBundle
  exact (e1 x).continuousLinearMapAt ℂ x ((e0 x).symmL ℂ x 1)

/-- An actual original-fiber complex linear map. Only its expression in the
two genuine atlas charts is constant; the physical map is generally not identity. -/
def actualReducedGeometryLocalComparison (x p : Surface d) : L p →L[ℂ] L p := by
  letI := H0.fiberBundle
  exact ((e1 x).symmL ℂ p).comp
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (actualReducedGeometryComparisonConstant G E R H1 H0 x)).comp
        ((e0 x).continuousLinearMapAt ℂ p))

/-- Relative scalar with respect to the physical identity in the SAME fiber. -/
def actualReducedGeometryComparisonCoefficient (x p : Surface d) : ℂ := by
  letI := H0.fiberBundle
  exact (e0 x).continuousLinearMapAt ℂ p
    ((e1 x).symmL ℂ p (actualReducedGeometryComparisonConstant G E R H1 H0 x))

theorem actualReducedGeometryComparisonCoefficient_center (x : Surface d) :
    actualReducedGeometryComparisonCoefficient G E R H1 H0 x x = 1 := by
  letI := H0.fiberBundle
  unfold actualReducedGeometryComparisonCoefficient actualReducedGeometryComparisonConstant
  rw [(e1 x).symmL_continuousLinearMapAt (actualReducedGeometryChart_mem G E R H1 x),
    (e0 x).continuousLinearMapAt_symmL (actualReducedGeometryChart_mem G E R H0 x)]

theorem actualReducedGeometryComparisonConstant_ne_zero (x : Surface d) :
    actualReducedGeometryComparisonConstant G E R H1 H0 x ≠ 0 := by
  letI := H0.fiberBundle
  intro h
  have hc := actualReducedGeometryComparisonCoefficient_center G E R H1 H0 x
  simp only [actualReducedGeometryComparisonCoefficient, h, map_zero] at hc
  exact zero_ne_one hc

/-- This continuity uses only the original common induced total topology,
and the actual two trivialization homeomorphisms. It asserts no mixed smoothness. -/
theorem actualReducedGeometryComparisonCoefficient_continuousAt
    (x p : Surface d) (hp0 : p ∈ (e0 x).baseSet) (hp1 : p ∈ (e1 x).baseSet) :
    ContinuousAt (actualReducedGeometryComparisonCoefficient G E R H1 H0 x) p := by
  letI := H0.fiberBundle
  let a := actualReducedGeometryComparisonConstant G E R H1 H0 x
  let s : Surface d → TotalSpace ℂ L := fun q => ⟨q, (e1 x).symmL ℂ q a⟩
  have hs : ContinuousAt s p := by
    have ht := ((e1 x).toOpenPartialHomeomorph.continuousAt_symm ((e1 x).mem_target.mpr hp1)).comp
      (continuousAt_id.prodMk (continuousAt_const (y := a)))
    apply ht.congr_of_eventuallyEq
    filter_upwards [(e1 x).open_baseSet.mem_nhds hp1] with q hq
    dsimp only [s, Function.comp_def]
    rw [(e1 x).symmL_apply hq]
    exact (e1 x).mk_symm hq a
  have h0 : s p ∈ (e0 x).source := (e0 x).mem_source.mpr hp0
  have ht := (((e0 x).toOpenPartialHomeomorph.continuousAt h0).comp hs).snd
  apply ht.congr_of_eventuallyEq
  filter_upwards [(e0 x).open_baseSet.mem_nhds hp0] with q hq
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℂ (e0 x) hq _

/-- The open comparison neighborhood is selected by its actual positive
relative coefficient, not by a desired global invertibility assumption. -/
def actualReducedGeometryComparisonDomain (x : Surface d) : Set (Surface d) :=
  interior (((e0 x).baseSet ∩ (e1 x).baseSet) ∩
    {p | 0 < (actualReducedGeometryComparisonCoefficient G E R H1 H0 x p).re})

theorem actualReducedGeometryComparisonDomain_open (x : Surface d) :
    IsOpen (actualReducedGeometryComparisonDomain G E R H1 H0 x) := isOpen_interior

theorem actualReducedGeometryComparisonDomain_mem (x : Surface d) :
    x ∈ actualReducedGeometryComparisonDomain G E R H1 H0 x := by
  let hp0 := actualReducedGeometryChart_mem G E R H0 x
  let hp1 := actualReducedGeometryChart_mem G E R H1 x
  have hc := actualReducedGeometryComparisonCoefficient_continuousAt G E R H1 H0 x x hp0 hp1
  have hpos : 0 < (actualReducedGeometryComparisonCoefficient G E R H1 H0 x x).re := by
    rw [actualReducedGeometryComparisonCoefficient_center]
    norm_num
  have hg : {p | 0 < (actualReducedGeometryComparisonCoefficient G E R H1 H0 x p).re} ∈ 𝓝 x :=
    (Complex.continuous_re.continuousAt.comp hc).preimage_mem_nhds (Ioi_mem_nhds hpos)
  exact mem_interior_iff_mem_nhds.mpr
    (inter_mem (inter_mem ((e0 x).open_baseSet.mem_nhds hp0)
      ((e1 x).open_baseSet.mem_nhds hp1)) hg)

theorem actualReducedGeometryComparisonDomain_spec (x p : Surface d)
    (hp : p ∈ actualReducedGeometryComparisonDomain G E R H1 H0 x) :
    p ∈ (e0 x).baseSet ∧ p ∈ (e1 x).baseSet ∧
      0 < (actualReducedGeometryComparisonCoefficient G E R H1 H0 x p).re := by
  have h := interior_subset hp
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Every original point belongs to its explicitly constructed comparison
domain. This actual open cover is the input for a later smooth partition. -/
theorem actualReducedGeometryComparisonDomain_cover :
    (univ : Set (Surface d)) ⊆ ⋃ x, actualReducedGeometryComparisonDomain G E R H1 H0 x := by
  intro p hp
  exact mem_iUnion.mpr ⟨p, actualReducedGeometryComparisonDomain_mem G E R H1 H0 p⟩

theorem actualReducedGeometryLocalComparison_in_coordinates
    (x p : Surface d) (hp0 : p ∈ (e0 x).baseSet) (hp1 : p ∈ (e1 x).baseSet) (z : ℂ) :
    letI := H0.fiberBundle
    (e1 x).continuousLinearMapAt ℂ p
      (actualReducedGeometryLocalComparison G E R H1 H0 x p ((e0 x).symmL ℂ p z)) =
        z * actualReducedGeometryComparisonConstant G E R H1 H0 x := by
  letI := H0.fiberBundle
  unfold actualReducedGeometryLocalComparison
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [(e0 x).continuousLinearMapAt_symmL hp0, (e1 x).continuousLinearMapAt_symmL hp1]

/-- The genuine mixed H0-to-H1 chart coefficient is actually constant and
smooth on the constructed domain, without smoothness of the physical identity. -/
theorem actualReducedGeometryLocalComparison_coordinate_smooth
    (x : Surface d) (z : ℂ) :
    letI := G.surfaceCharts
    letI := H0.fiberBundle
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p => (e1 x).continuousLinearMapAt ℂ p
        (actualReducedGeometryLocalComparison G E R H1 H0 x p ((e0 x).symmL ℂ p z)))
      (actualReducedGeometryComparisonDomain G E R H1 H0 x) := by
  letI := G.surfaceCharts
  letI := H0.fiberBundle
  apply (contMDiffOn_const (c := z * actualReducedGeometryComparisonConstant G E R H1 H0 x)).congr
  intro p hp
  have hs := actualReducedGeometryComparisonDomain_spec G E R H1 H0 x p hp
  exact actualReducedGeometryLocalComparison_in_coordinates G E R H1 H0 x p hs.1 hs.2.1 z

/-- The physical scalar formula is valid on the actual source chart, so the
later positive weighted sum can be checked in the original unchanged fiber. -/
theorem actualReducedGeometryLocalComparison_apply
    (x p : Surface d) (hp0 : p ∈ (e0 x).baseSet) (v : L p) :
    actualReducedGeometryLocalComparison G E R H1 H0 x p v =
      actualReducedGeometryComparisonCoefficient G E R H1 H0 x p • v := by
  letI := H0.fiberBundle
  let a := actualReducedGeometryComparisonConstant G E R H1 H0 x
  let c := (e0 x).continuousLinearMapAt ℂ p v
  have he : (e0 x).symmL ℂ p ((e0 x).continuousLinearMapAt ℂ p
      ((e1 x).symmL ℂ p a)) = (e1 x).symmL ℂ p a :=
    (e0 x).symmL_continuousLinearMapAt hp0 _
  have hv : (e0 x).symmL ℂ p c = v := (e0 x).symmL_continuousLinearMapAt hp0 v
  change (e1 x).symmL ℂ p (c • a) =
    ((e0 x).continuousLinearMapAt ℂ p ((e1 x).symmL ℂ p a)) • v
  calc
    _ = c • ((e1 x).symmL ℂ p a) := map_smul _ _ _
    _ = c • ((e0 x).symmL ℂ p ((e0 x).continuousLinearMapAt ℂ p ((e1 x).symmL ℂ p a))) :=
      congrArg (fun w : L p => c • w) he.symm
    _ = (e0 x).symmL ℂ p (c • ((e0 x).continuousLinearMapAt ℂ p ((e1 x).symmL ℂ p a))) :=
      (map_smul _ _ _).symm
    _ = (e0 x).symmL ℂ p (((e0 x).continuousLinearMapAt ℂ p ((e1 x).symmL ℂ p a)) • c) := by
      congr 1
      exact mul_comm _ _
    _ = ((e0 x).continuousLinearMapAt ℂ p ((e1 x).symmL ℂ p a)) • ((e0 x).symmL ℂ p c) :=
      map_smul _ _ _
    _ = _ := by rw [hv]

theorem actualReducedGeometryLocalComparison_center (x : Surface d) (v : L x) :
    actualReducedGeometryLocalComparison G E R H1 H0 x x v = v := by
  rw [actualReducedGeometryLocalComparison_apply G E R H1 H0 x x
    (actualReducedGeometryChart_mem G E R H0 x), actualReducedGeometryComparisonCoefficient_center,
      one_smul]

theorem actualReducedGeometryLocalComparison_injective (x p : Surface d)
    (hp : p ∈ actualReducedGeometryComparisonDomain G E R H1 H0 x) :
    Function.Injective (actualReducedGeometryLocalComparison G E R H1 H0 x p) := by
  have hs := actualReducedGeometryComparisonDomain_spec G E R H1 H0 x p hp
  have hc : actualReducedGeometryComparisonCoefficient G E R H1 H0 x p ≠ 0 := by
    intro hz
    rw [hz] at hs
    simpa using hs.2.2
  intro v w hvw
  rw [actualReducedGeometryLocalComparison_apply G E R H1 H0 x p hs.1,
    actualReducedGeometryLocalComparison_apply G E R H1 H0 x p hs.1] at hvw
  exact (smul_right_injective _ hc) hvw

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryLocalComparison
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryEndComparison -/
section

/-!
Actual relative-end data for EVERY pair of original reduced smooth structures
and original boundary framings on the same prescribed reduced fiber family.
The end map is the literal F1 inverse frame composed with the F0 frame. It
sends the original F0 unit to the original F1 unit on their common domain,
and equals the physical identity at every original EndTime. Its actual
physical scalar has positive real part on an open neighborhood of the whole
corresponding closed end, inside the original disjoint seam region.
No physical identity smoothness between H0 and H1, compact extension equality,
relative global isomorphism or characteristic integral equality is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryEndComparison

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local notation "L" => ReducedFiber E R

def actualReducedOriginalEndChart (H : ReducedLineGeometry E R)
    (F : ReducedBoundaryFraming E H) (side : Bool) :
    Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ L → Surface d) :=
  match side with
  | false => F.inner
  | true => F.outer

instance actualReducedOriginalEndChart_complexLinear (H : ReducedLineGeometry E R)
    (F : ReducedBoundaryFraming E H) (side : Bool) :
    (actualReducedOriginalEndChart G E R H F side).IsLinear ℂ := by
  cases side <;> dsimp only [actualReducedOriginalEndChart] <;> infer_instance

theorem actualReducedOriginalEndChart_atlas (H : ReducedLineGeometry E R)
    (F : ReducedBoundaryFraming E H) (side : Bool) :
    letI := H.fiberBundle
    MemTrivializationAtlas (actualReducedOriginalEndChart G E R H F side) := by
  letI := H.fiberBundle
  cases side
  · exact F.innerAtlas
  · exact F.outerAtlas

theorem actualReducedOriginalEndChart_mem (H : ReducedLineGeometry E R)
    (F : ReducedBoundaryFraming E H) (side : Bool) (p : Circle × EndTime) :
    actualGenericSourceEndWithZero (d := d) side p ∈
      (actualReducedOriginalEndChart G E R H F side).baseSet := by
  cases side
  · exact F.inner_end ⟨p, rfl⟩
  · exact F.outer_end ⟨p, rfl⟩

variable (H1 H0 : ReducedLineGeometry E R)
variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)
local notation "e0" => actualReducedOriginalEndChart G E R H0 F0
local notation "e1" => actualReducedOriginalEndChart G E R H1 F1

/-- The full original EndTime unit equality uses only the literal original
ambient first column in the two original framing fields. -/
theorem actualReducedOriginalEndChart_units_eq (side : Bool) (p : Circle × EndTime) :
    letI := H0.fiberBundle
    (e1 side).symmL ℂ (actualGenericSourceEndWithZero (d := d) side p) 1 =
      (e0 side).symmL ℂ (actualGenericSourceEndWithZero (d := d) side p) 1 := by
  letI := G.ambientCharts
  letI := H0.fiberBundle
  apply Subtype.ext
  cases side
  · exact (F1.inner_unit p).trans (F0.inner_unit p).symm
  · exact (F1.outer_unit p).trans (F0.outer_unit p).symm

def actualReducedGeometryEndComparison (side : Bool) (p : Surface d) : L p →L[ℂ] L p := by
  letI := H0.fiberBundle
  exact ((e1 side).symmL ℂ p).comp ((e0 side).continuousLinearMapAt ℂ p)

def actualReducedGeometryEndCoefficient (side : Bool) (p : Surface d) : ℂ := by
  letI := H0.fiberBundle
  exact (e0 side).continuousLinearMapAt ℂ p ((e1 side).symmL ℂ p 1)

local notation "M" => actualReducedGeometryEndComparison G E R H1 H0 F1 F0
local notation "c" => actualReducedGeometryEndCoefficient G E R H1 H0 F1 F0

theorem actualReducedGeometryEndComparison_unit (side : Bool) (p : Surface d)
    (hp0 : p ∈ (e0 side).baseSet) :
    letI := H0.fiberBundle
    M side p ((e0 side).symmL ℂ p 1) = (e1 side).symmL ℂ p 1 := by
  letI := H0.fiberBundle
  change (e1 side).symmL ℂ p ((e0 side).continuousLinearMapAt ℂ p
    ((e0 side).symmL ℂ p 1)) = _
  rw [(e0 side).continuousLinearMapAt_symmL hp0]

theorem actualReducedGeometryEndComparison_apply (side : Bool) (p : Surface d)
    (hp0 : p ∈ (e0 side).baseSet) (v : L p) : M side p v = c side p • v := by
  letI := H0.fiberBundle
  let z := (e0 side).continuousLinearMapAt ℂ p v
  let w := (e1 side).symmL ℂ p (1 : ℂ)
  have hw : (e0 side).symmL ℂ p ((e0 side).continuousLinearMapAt ℂ p w) = w :=
    (e0 side).symmL_continuousLinearMapAt hp0 w
  have hv : (e0 side).symmL ℂ p z = v := (e0 side).symmL_continuousLinearMapAt hp0 v
  change (e1 side).symmL ℂ p z = ((e0 side).continuousLinearMapAt ℂ p w) • v
  calc
    _ = z • w := by
      simpa only [smul_eq_mul, mul_one] using map_smul ((e1 side).symmL ℂ p) z (1 : ℂ)
    _ = z • ((e0 side).symmL ℂ p ((e0 side).continuousLinearMapAt ℂ p w)) :=
      congrArg (fun u : L p => z • u) hw.symm
    _ = (e0 side).symmL ℂ p (z • ((e0 side).continuousLinearMapAt ℂ p w)) :=
      (map_smul _ _ _).symm
    _ = (e0 side).symmL ℂ p (((e0 side).continuousLinearMapAt ℂ p w) • z) := by
      congr 1
      exact mul_comm _ _
    _ = ((e0 side).continuousLinearMapAt ℂ p w) • ((e0 side).symmL ℂ p z) :=
      map_smul _ _ _
    _ = _ := by rw [hv]

theorem actualReducedGeometryEndCoefficient_originalEnd (side : Bool) (p : Circle × EndTime) :
    c side (actualGenericSourceEndWithZero (d := d) side p) = 1 := by
  letI := H0.fiberBundle
  unfold actualReducedGeometryEndCoefficient
  rw [actualReducedOriginalEndChart_units_eq G E R H1 H0 F1 F0 side p,
    (e0 side).continuousLinearMapAt_symmL (actualReducedOriginalEndChart_mem G E R H0 F0 side p)]

theorem actualReducedGeometryEndComparison_originalEnd (side : Bool) (p : Circle × EndTime)
    (v : L (actualGenericSourceEndWithZero (d := d) side p)) :
    M side (actualGenericSourceEndWithZero (d := d) side p) v = v := by
  rw [actualReducedGeometryEndComparison_apply G E R H1 H0 F1 F0 side _
    (actualReducedOriginalEndChart_mem G E R H0 F0 side p) v,
    actualReducedGeometryEndCoefficient_originalEnd, one_smul]

theorem actualReducedGeometryEndCoefficient_continuousAt (side : Bool) (p : Surface d)
    (hp0 : p ∈ (e0 side).baseSet) (hp1 : p ∈ (e1 side).baseSet) :
    ContinuousAt (c side) p := by
  letI := H0.fiberBundle
  let s : Surface d → TotalSpace ℂ L := fun q => ⟨q, (e1 side).symmL ℂ q 1⟩
  have hs : ContinuousAt s p := by
    have ht := ((e1 side).toOpenPartialHomeomorph.continuousAt_symm
      ((e1 side).mem_target.mpr hp1)).comp
        (continuousAt_id.prodMk (continuousAt_const (y := (1 : ℂ))))
    apply ht.congr_of_eventuallyEq
    filter_upwards [(e1 side).open_baseSet.mem_nhds hp1] with q hq
    dsimp only [s, Function.comp_def]
    rw [(e1 side).symmL_apply hq]
    exact (e1 side).mk_symm hq 1
  have h0 : s p ∈ (e0 side).source := (e0 side).mem_source.mpr hp0
  have ht := (((e0 side).toOpenPartialHomeomorph.continuousAt h0).comp hs).snd
  apply ht.congr_of_eventuallyEq
  filter_upwards [(e0 side).open_baseSet.mem_nhds hp0] with q hq
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℂ (e0 side) hq _

theorem actualReducedGeometryEndComparison_section_coordinate (side : Bool) (p : Surface d)
    (hp0 : p ∈ (e0 side).baseSet) (hp1 : p ∈ (e1 side).baseSet) (v : L p) :
    ((e1 side) ⟨p, M side p v⟩).2 = ((e0 side) ⟨p, v⟩).2 := by
  letI := H0.fiberBundle
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ (e1 side) hp1,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ (e0 side) hp0]
  change (e1 side).continuousLinearMapAt ℂ p
    ((e1 side).symmL ℂ p ((e0 side).continuousLinearMapAt ℂ p v)) = _
  rw [(e1 side).continuousLinearMapAt_symmL hp1]

/-- Smoothness is established in the two actual original frame charts;
the physical identity is not used as a smooth map. -/
theorem actualReducedGeometryEndComparison_smoothSectionAt
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H0 s)
    (side : Bool) (p : Surface d) (hp0 : p ∈ (e0 side).baseSet) (hp1 : p ∈ (e1 side).baseSet) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := H1.fiberBundle
    letI := H1.realBundle
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, M side q (s q)⟩ : TotalSpace ℂ L)) p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hs0 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun q => ((e0 side) ⟨q, s q⟩).2) p := by
    letI := H0.fiberBundle
    letI := H0.realBundle
    letI := H0.smoothBundle
    letI : MemTrivializationAtlas (e0 side) := actualReducedOriginalEndChart_atlas G E R H0 F0 side
    have hs' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => (⟨q, s q⟩ : TotalSpace ℂ L)) := hs
    exact ((e0 side).contMDiffAt_section_iff hp0).mp hs'.contMDiffAt
  letI := H1.fiberBundle
  letI := H1.realBundle
  letI := H1.smoothBundle
  letI : MemTrivializationAtlas (e1 side) := actualReducedOriginalEndChart_atlas G E R H1 F1 side
  apply ((e1 side).contMDiffAt_section_iff hp1).mpr
  apply hs0.congr_of_eventuallyEq
  filter_upwards [(e0 side).open_baseSet.mem_nhds hp0, (e1 side).open_baseSet.mem_nhds hp1] with q hq0 hq1
  exact actualReducedGeometryEndComparison_section_coordinate G E R H1 H0 F1 F0 side q hq0 hq1 (s q)

def actualReducedGeometryEndComparisonDomain (side : Bool) : Set (Surface d) :=
  interior (((e0 side).baseSet ∩ (e1 side).baseSet) ∩
    {p | 0 < (c side p).re} ∩ (surfaceMap d ⁻¹' (originalSeamOpen G side : Set (Ambient d))))

theorem actualReducedGeometryEndComparisonDomain_open (side : Bool) :
    IsOpen (actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0 side) := isOpen_interior

theorem actualReducedGeometryEndComparisonDomain_spec (side : Bool) (p : Surface d)
    (hp : p ∈ actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0 side) :
    p ∈ (e0 side).baseSet ∧ p ∈ (e1 side).baseSet ∧ 0 < (c side p).re ∧
      surfaceMap d p ∈ originalSeamOpen G side := by
  have h := interior_subset hp
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem actualReducedGeometryEndComparisonDomain_contains_closedEnd (side : Bool) :
    actualGenericSourceClosedEnd (d := d) side ⊆
      actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0 side := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro q hq
  have hseam := actualGenericSourceClosedEnd_mapsTo_seam G side hq
  rw [actualGenericSourceClosedEnd_eq_range] at hq
  obtain ⟨p, rfl⟩ := hq
  let y := actualGenericSourceEndWithZero (d := d) side p
  have hp0 := actualReducedOriginalEndChart_mem G E R H0 F0 side p
  have hp1 := actualReducedOriginalEndChart_mem G E R H1 F1 side p
  have hc := actualReducedGeometryEndCoefficient_continuousAt G E R H1 H0 F1 F0 side y hp0 hp1
  have hpos : 0 < (c side y).re := by
    dsimp only [y]
    rw [actualReducedGeometryEndCoefficient_originalEnd]
    norm_num
  have hcoef : {z | 0 < (c side z).re} ∈ 𝓝 y :=
    (Complex.continuous_re.continuousAt.comp hc).preimage_mem_nhds (Ioi_mem_nhds hpos)
  have hS : IsOpen (surfaceMap d ⁻¹' (originalSeamOpen G side : Set (Ambient d))) :=
    (originalSeamOpen G side).isOpen.preimage G.surfaceEmbedding.isEmbedding.continuous
  exact mem_interior_iff_mem_nhds.mpr
    (inter_mem (inter_mem (inter_mem ((e0 side).open_baseSet.mem_nhds hp0)
      ((e1 side).open_baseSet.mem_nhds hp1)) hcoef) (hS.mem_nhds hseam))

theorem actualReducedGeometryEndComparisonDomain_disjoint :
    Disjoint (actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0 false)
      (actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0 true) := by
  apply Set.disjoint_left.mpr
  intro p hi ho
  exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
    (actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 true p ho).2.2.2
    (actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 false p hi).2.2.2

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryEndComparison
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeCutoff -/
section

/-!
Actual relative cutoffs for EVERY pair of original H1/H0 and F1/F0.
The open support domains have already been constructed from the actual end
comparison maps. Each cutoff is exactly one on an OPEN neighborhood of its
entire original closed end. The genuine original compact collar enters that
open neighborhood at one uniform positive width, by compactness of Circle.
The two supports remain disjoint inside the original seam regions.

These are concrete same-source inputs for the subsequent global relative
bundle map; neither frame equality on a compact collar nor a desired global
reference/isomorphism is assumed. No positive original EndTime is omitted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryEndComparison

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeCutoff

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)
local notation "U" => actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0

private theorem originalCompactSourceCollar_zero_mem_closedEnd (side : Bool) (c : Circle) :
    surfaceCore d (actualGenericSourceCollar (d := d) side (c, globalCollarTimeZero d)) ∈
      actualGenericSourceClosedEnd (d := d) side := by
  change attachCollapse (SourceBoundary d)
    (core (SourceBoundary d) (actualGenericSourceCollar (d := d) side
      (c, globalCollarTimeZero d))) ∈
        range (fun z : Circle => (actualGenericSourceEndBoundary (d := d) side z).val)
  rw [attachCollapse_core]
  refine ⟨c, ?_⟩
  cases side
  · exact (restrictedInnerSourceCollar_zero d c).symm
  · exact (restrictedOuterSourceCollar_zero d c).symm

structure ActualReducedComparisonEndCutoffData (side : Bool) where
  toFun : Surface d → ℝ
  smooth : letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ toFun
  bounds : ∀ p, toFun p ∈ Icc (0 : ℝ) 1
  support : tsupport toFun ⊆ U side
  oneNear : ∀ p ∈ actualGenericSourceClosedEnd (d := d) side,
    toFun =ᶠ[𝓝 p] fun _ => (1 : ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  compactOpen : ∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < radius →
    surfaceCore d (actualGenericSourceCollar (d := d) side p) ∈ interior {q | toFun q = 1}

theorem exists_actualReducedComparisonEndCutoffData (side : Bool) :
    Nonempty (ActualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) := ChartedSpace.locallyCompactSpace (Model 2) _
  have hU := actualReducedGeometryEndComparisonDomain_open G E R H1 H0 F1 F0 side
  have hAU := actualReducedGeometryEndComparisonDomain_contains_closedEnd G E R H1 H0 F1 F0 side
  have hdis : Disjoint (U side)ᶜ (actualGenericSourceClosedEnd (d := d) side) :=
    Set.disjoint_left.mpr (fun p hp hA => hp (hAU hA))
  obtain ⟨b, hbzero, hbone, hbound⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
      hU.isClosed_compl (actualGenericSourceClosedEnd_isClosed (d := d) side) hdis (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Surface d → ℝ) ⊆ U side := by
    intro p hp
    by_contra hout
    have he : (b : Surface d → ℝ) =ᶠ[𝓝 p] (0 : Surface d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  have hone : ∀ p ∈ actualGenericSourceClosedEnd (d := d) side,
      (b : Surface d → ℝ) =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
    fun p hp => hbone.filter_mono (nhds_le_nhdsSet hp)
  let g : Circle × CollarTime (globalCollarWidth d) → Surface d :=
    fun p => surfaceCore d (actualGenericSourceCollar (d := d) side p)
  have hg : Continuous g := by
    cases side
    · exact G.surfaceCore_smooth.continuous.comp (restrictedInnerSourceCollar_smooth d).continuous
    · exact G.surfaceCore_smooth.continuous.comp (restrictedOuterSourceCollar_smooth d).continuous
  have hnear : actualGenericSourceClosedEnd (d := d) side ⊆ interior {p | b p = 1} := by
    intro p hp
    exact mem_interior_iff_mem_nhds.mpr (hone p hp)
  have hzero : (univ : Set Circle) ×ˢ {globalCollarTimeZero d} ⊆
      g ⁻¹' interior {p | b p = 1} := by
    rintro ⟨c, t⟩ ⟨_, ht⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    exact hnear (originalCompactSourceCollar_zero_mem_closedEnd side c)
  obtain ⟨V, T, _, hT, hVall, hTzero, hVT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (isOpen_interior.preimage hg) hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hTzero (Set.mem_singleton (globalCollarTimeZero d))))
  have hcompact : ∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < r →
      g p ∈ interior {q : Surface d | b q = 1} := by
    intro p hp
    have hdist : dist p.2 (globalCollarTimeZero d) < r := by
      change dist (p.2 : ℝ) (0 : ℝ) < r
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg p.2.property.1] using hp
    exact hVT ⟨hVall (Set.mem_univ p.1), hball hdist⟩
  exact ⟨{
    toFun := b
    smooth := b.contMDiff
    bounds := hbound
    support := hbsupp
    oneNear := hone
    radius := r
    radius_pos := hr
    compactOpen := hcompact
  }⟩

def actualReducedComparisonEndCutoffData (side : Bool) :
    ActualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side :=
  Classical.choice (exists_actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side)

def actualReducedComparisonEndCutoff (side : Bool) : Surface d → ℝ :=
  (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).toFun

def actualReducedComparisonEndOpen (side : Bool) : Set (Surface d) :=
  interior {p | actualReducedComparisonEndCutoff G E R H1 H0 F1 F0 side p = 1}

def actualReducedComparisonCommonWidth : ℝ :=
  min (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 false).radius
    (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 true).radius

local notation "χ" => actualReducedComparisonEndCutoff G E R H1 H0 F1 F0
local notation "V" => actualReducedComparisonEndOpen G E R H1 H0 F1 F0

theorem actualReducedComparisonCommonWidth_pos :
    0 < actualReducedComparisonCommonWidth G E R H1 H0 F1 F0 :=
  lt_min (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 false).radius_pos
    (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 true).radius_pos

theorem actualReducedComparisonEndCutoff_smooth (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (χ side) :=
  (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).smooth

theorem actualReducedComparisonEndCutoff_bounds (side : Bool) (p : Surface d) :
    χ side p ∈ Icc (0 : ℝ) 1 :=
  (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).bounds p

theorem actualReducedComparisonEndCutoff_support (side : Bool) : tsupport (χ side) ⊆ U side :=
  (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).support

theorem actualReducedComparisonEndOpen_open (side : Bool) : IsOpen (V side) := isOpen_interior

theorem actualReducedComparisonEndOpen_one (side : Bool) {p : Surface d}
    (hp : p ∈ V side) : χ side p = 1 :=
  (interior_subset : interior {q : Surface d | χ side q = 1} ⊆
    {q : Surface d | χ side q = 1}) hp

theorem actualReducedComparisonEndOpen_subset_domain (side : Bool) : V side ⊆ U side := by
  intro p hp
  apply actualReducedComparisonEndCutoff_support G E R H1 H0 F1 F0 side
  apply subset_closure
  change χ side p ≠ 0
  rw [actualReducedComparisonEndOpen_one G E R H1 H0 F1 F0 side hp]
  exact one_ne_zero

theorem actualReducedComparisonEndOpen_contains_closedEnd (side : Bool) :
    actualGenericSourceClosedEnd (d := d) side ⊆ V side := by
  intro p hp
  exact mem_interior_iff_mem_nhds.mpr
    ((actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).oneNear p hp)

theorem actualReducedComparisonEndOpen_originalEnd (side : Bool) (p : Circle × EndTime) :
    actualGenericSourceEndWithZero (d := d) side p ∈ V side := by
  apply actualReducedComparisonEndOpen_contains_closedEnd G E R H1 H0 F1 F0 side
  rw [actualGenericSourceClosedEnd_eq_range]
  exact ⟨p, rfl⟩

/-- One common strictly positive width puts the ENTIRE original compact
collar on each side inside the actual open equality region. -/
theorem actualReducedComparisonEndOpen_compact (side : Bool)
    (p : Circle × CollarTime (globalCollarWidth d))
    (hp : p.2.val < actualReducedComparisonCommonWidth G E R H1 H0 F1 F0) :
    surfaceCore d (actualGenericSourceCollar (d := d) side p) ∈ V side := by
  have hle : actualReducedComparisonCommonWidth G E R H1 H0 F1 F0 ≤
      (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).radius := by
    cases side
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact (actualReducedComparisonEndCutoffData G E R H1 H0 F1 F0 side).compactOpen p (hp.trans_le hle)

theorem actualReducedComparisonEndCutoff_support_disjoint :
    Disjoint (tsupport (χ false)) (tsupport (χ true)) :=
  (actualReducedGeometryEndComparisonDomain_disjoint G E R H1 H0 F1 F0).mono
    (actualReducedComparisonEndCutoff_support G E R H1 H0 F1 F0 false)
    (actualReducedComparisonEndCutoff_support G E R H1 H0 F1 F0 true)

theorem actualReducedComparisonEndCutoff_other_zero (side : Bool) {p : Surface d}
    (hp : p ∈ V side) : χ (!side) p = 0 := by
  have hone := actualReducedComparisonEndOpen_one G E R H1 H0 F1 F0 side hp
  have hself : p ∈ tsupport (χ side) := subset_closure (by change χ side p ≠ 0; rw [hone]; exact one_ne_zero)
  by_contra hne
  have hother : p ∈ tsupport (χ (!side)) := subset_closure hne
  cases side
  · exact Set.disjoint_left.mp (actualReducedComparisonEndCutoff_support_disjoint G E R H1 H0 F1 F0) hself hother
  · exact Set.disjoint_left.mp (actualReducedComparisonEndCutoff_support_disjoint G E R H1 H0 F1 F0) hother hself

theorem actualReducedComparisonEndCutoff_sum_le_one (p : Surface d) : χ false p + χ true p ≤ 1 := by
  by_cases hi : χ false p = 0
  · simpa only [hi, zero_add] using (actualReducedComparisonEndCutoff_bounds G E R H1 H0 F1 F0 true p).2
  · have ho : χ true p = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp (actualReducedComparisonEndCutoff_support_disjoint G E R H1 H0 F1 F0)
        (subset_closure hi) (subset_closure hne)
    simpa only [ho, add_zero] using (actualReducedComparisonEndCutoff_bounds G E R H1 H0 F1 F0 false p).2

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeCutoff
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryPUComparison -/
section

/-!
Actual smooth-PU assembly for two ORIGINAL reduced-line smooth structures
on the SAME prescribed range and inclusion-induced total topology.

The local comparison cover is supplied by the actual atlas construction.
The partition is constructed, not assumed. Its physical relative coefficient
has positive real part everywhere, so the actual sum is fiberwise invertible.
The same sum carries every genuine H0-smooth section to an H1-smooth section.
No smoothness of the physical identity or metric-preservation of this sum is
asserted. Inverse smoothness, relative end patching and the comparison of
original characteristic integrals are subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryLocalComparison

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryPUComparison

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
local notation "L" => ReducedFiber E R
local notation "e0" => actualReducedGeometryChart G E R H0
local notation "e1" => actualReducedGeometryChart G E R H1
local notation "U" => actualReducedGeometryComparisonDomain G E R H1 H0
local notation "M" => actualReducedGeometryLocalComparison G E R H1 H0
local notation "c" => actualReducedGeometryComparisonCoefficient G E R H1 H0

/-- The original manifold supplies an actual locally finite smooth partition
subordinate to the actual comparison cover. -/
def actualReducedGeometryComparisonPartitionData :
    letI := G.surfaceCharts
    {ρ : SmoothPartitionOfUnity (Surface d) (𝓡 2) (Surface d) // ρ.IsSubordinate U} := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) := ChartedSpace.locallyCompactSpace (Model 2) _
  have h := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ U
    (actualReducedGeometryComparisonDomain_open G E R H1 H0)
    (actualReducedGeometryComparisonDomain_cover G E R H1 H0)
  exact ⟨h.choose, h.choose_spec⟩

def actualReducedGeometryComparisonPartition :
    letI := G.surfaceCharts
    SmoothPartitionOfUnity (Surface d) (𝓡 2) (Surface d) :=
  (actualReducedGeometryComparisonPartitionData G E R H1 H0).val

theorem actualReducedGeometryComparisonPartition_subordinate :
    letI := G.surfaceCharts
    (actualReducedGeometryComparisonPartition G E R H1 H0).IsSubordinate U :=
  (actualReducedGeometryComparisonPartitionData G E R H1 H0).property

local notation "ρ" => actualReducedGeometryComparisonPartition G E R H1 H0

theorem actualReducedGeometryComparisonPartition_mem_domain {x p : Surface d} :
    letI := G.surfaceCharts
    x ∈ (ρ).finsupport p → p ∈ U x := by
  letI := G.surfaceCharts
  intro hx
  exact actualReducedGeometryComparisonPartition_subordinate G E R H1 H0 x
    (subset_closure (((ρ).mem_finsupport p).mp hx))

/-- The physical coefficient is used only to verify actual nonvanishing;
its smoothness relative to the identity is not assumed. -/
def actualReducedGeometryGlobalCoefficient (p : Surface d) : ℂ := by
  letI := G.surfaceCharts
  exact ∑ x ∈ (ρ).finsupport p, ρ x p • c x p

def actualReducedGeometryGlobalComparison (p : Surface d) : L p →L[ℂ] L p := by
  letI := G.surfaceCharts
  exact ∑ x ∈ (ρ).finsupport p, ρ x p • M x p

theorem actualReducedGeometryGlobalComparison_apply (p : Surface d) (v : L p) :
    actualReducedGeometryGlobalComparison G E R H1 H0 p v =
      actualReducedGeometryGlobalCoefficient G E R H1 H0 p • v := by
  letI := G.surfaceCharts
  simp only [actualReducedGeometryGlobalComparison, actualReducedGeometryGlobalCoefficient,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x hx
  have hU := actualReducedGeometryComparisonPartition_mem_domain G E R H1 H0 hx
  have h0 := (actualReducedGeometryComparisonDomain_spec G E R H1 H0 x p hU).1
  rw [actualReducedGeometryLocalComparison_apply G E R H1 H0 x p h0 v]
  exact (smul_assoc (ρ x p) (c x p) v).symm

theorem actualReducedGeometryGlobalCoefficient_re_positive (p : Surface d) :
    0 < (actualReducedGeometryGlobalCoefficient G E R H1 H0 p).re := by
  letI := G.surfaceCharts
  classical
  have hsum := (ρ).sum_finsupport p (mem_univ p)
  have hne : ((ρ).finsupport p).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  change 0 < Complex.reCLM (∑ x ∈ (ρ).finsupport p, ρ x p • c x p)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_pos _ hne
  intro x hx
  have hn : ρ x p ≠ 0 := ((ρ).mem_finsupport p).mp hx
  have hr : 0 < ρ x p := lt_of_le_of_ne ((ρ).nonneg x p) hn.symm
  have hU := actualReducedGeometryComparisonPartition_mem_domain G E R H1 H0 hx
  exact mul_pos hr (actualReducedGeometryComparisonDomain_spec G E R H1 H0 x p hU).2.2

theorem actualReducedGeometryGlobalCoefficient_ne_zero (p : Surface d) :
    actualReducedGeometryGlobalCoefficient G E R H1 H0 p ≠ 0 := by
  intro h
  have hp := actualReducedGeometryGlobalCoefficient_re_positive G E R H1 H0 p
  rw [h] at hp
  norm_num at hp

/-- Fiberwise continuous complex equivalence of the original fibers, with
the actual PU sum as forward map. Inverse bundle smoothness is not claimed here. -/
def actualReducedGeometryGlobalEquiv (p : Surface d) : L p ≃L[ℂ] L p where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ (L p)
    (actualReducedGeometryGlobalCoefficient G E R H1 H0 p)
    (actualReducedGeometryGlobalCoefficient_ne_zero G E R H1 H0 p)
  continuous_toFun := by
    change Continuous (fun v : L p => actualReducedGeometryGlobalCoefficient G E R H1 H0 p • v)
    exact continuous_const_smul _
  continuous_invFun := by
    change Continuous (fun v : L p => (actualReducedGeometryGlobalCoefficient G E R H1 H0 p)⁻¹ • v)
    exact continuous_const_smul _

theorem actualReducedGeometryGlobalEquiv_apply (p : Surface d) (v : L p) :
    actualReducedGeometryGlobalEquiv G E R H1 H0 p v =
      actualReducedGeometryGlobalComparison G E R H1 H0 p v := by
  change actualReducedGeometryGlobalCoefficient G E R H1 H0 p • v = _
  exact (actualReducedGeometryGlobalComparison_apply G E R H1 H0 p v).symm

theorem actualReducedGeometryGlobalEquiv_symm_apply (p : Surface d) (v : L p) :
    (actualReducedGeometryGlobalEquiv G E R H1 H0 p).symm v =
      (actualReducedGeometryGlobalCoefficient G E R H1 H0 p)⁻¹ • v := rfl

/-- Actual local chart formula for every vector, rather than just the unit. -/
theorem actualReducedGeometryLocalComparison_section_coordinate
    (x p : Surface d) (hp0 : p ∈ (e0 x).baseSet) (hp1 : p ∈ (e1 x).baseSet) (v : L p) :
    ((e1 x) ⟨p, M x p v⟩).2 =
      ((e0 x) ⟨p, v⟩).2 * actualReducedGeometryComparisonConstant G E R H1 H0 x := by
  letI := H0.fiberBundle
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ (e1 x) hp1,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ (e0 x) hp0]
  unfold actualReducedGeometryLocalComparison
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [(e1 x).continuousLinearMapAt_symmL hp1]

/-- The actual local map sends a genuine H0-smooth section to an H1-smooth
section on its comparison domain. The two original atlases remain distinct. -/
theorem actualReducedGeometryLocalComparison_smoothSectionAt
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H0 s)
    (x p : Surface d) (hp : p ∈ U x) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := H1.fiberBundle
    letI := H1.realBundle
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, M x q (s q)⟩ : TotalSpace ℂ L)) p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hdom := actualReducedGeometryComparisonDomain_spec G E R H1 H0 x p hp
  have hs0 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun q => ((e0 x) ⟨q, s q⟩).2) p := by
    letI := H0.fiberBundle
    letI := H0.realBundle
    letI := H0.smoothBundle
    letI : MemTrivializationAtlas (e0 x) := actualReducedGeometryChart_atlas G E R H0 x
    have hs' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => (⟨q, s q⟩ : TotalSpace ℂ L)) := hs
    exact ((e0 x).contMDiffAt_section_iff hdom.1).mp hs'.contMDiffAt
  let a := actualReducedGeometryComparisonConstant G E R H1 H0 x
  let C : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a).restrictScalars ℝ
  have hprod := C.contMDiff.contMDiffAt.comp p hs0
  change ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
    (fun q => ((e0 x) ⟨q, s q⟩).2 * a) p at hprod
  letI := H1.fiberBundle
  letI := H1.realBundle
  letI := H1.smoothBundle
  letI : MemTrivializationAtlas (e1 x) := actualReducedGeometryChart_atlas G E R H1 x
  apply ((e1 x).contMDiffAt_section_iff hdom.2.1).mpr
  apply hprod.congr_of_eventuallyEq
  filter_upwards [(actualReducedGeometryComparisonDomain_open G E R H1 H0 x).mem_nhds hp] with q hq
  have hd := actualReducedGeometryComparisonDomain_spec G E R H1 H0 x q hq
  exact actualReducedGeometryLocalComparison_section_coordinate G E R H1 H0 x q hd.1 hd.2.1 (s q)

theorem actualReducedGeometryGlobalComparison_section_finsum
    (s : ReducedSection E (R := R)) (p : Surface d) :
    letI := G.surfaceCharts
    actualReducedGeometryGlobalComparison G E R H1 H0 p (s p) =
      ∑ᶠ x, ρ x p • M x p (s p) := by
  letI := G.surfaceCharts
  simp only [actualReducedGeometryGlobalComparison, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  exact (ρ).sum_finsupport_smul_eq_finsum p (fun x _ => M x p (s p))

/-- The actual locally finite sum is smooth between the two supplied
structures, in the precise forward-section sense used in native calculus. -/
theorem actualReducedGeometryGlobalComparison_smoothSection
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H0 s) :
    SmoothReducedSection E H1
      (fun p => actualReducedGeometryGlobalComparison G E R H1 H0 p (s p)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H1.fiberBundle
  letI := H1.realBundle
  letI := H1.smoothBundle
  have hw (x : Surface d) : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun p => (⟨p, ρ x p • M x p (s p)⟩ : TotalSpace ℂ L)) := by
    apply ContMDiffOn.smul_section_of_tsupport (ρ x).contMDiff.contMDiffOn
      (actualReducedGeometryComparisonDomain_open G E R H1 H0 x)
      (actualReducedGeometryComparisonPartition_subordinate G E R H1 H0 x)
    intro p hp
    exact (actualReducedGeometryLocalComparison_smoothSectionAt G E R H1 H0 s hs x p hp).contMDiffWithinAt
  have hloc : LocallyFinite (fun x : Surface d => {p | ρ x p • M x p (s p) ≠ 0}) := by
    apply (ρ).locallyFinite.subset
    intro x p hp
    exact left_ne_zero_of_smul hp
  have hsum : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun p => (⟨p, ∑ᶠ x, ρ x p • M x p (s p)⟩ : TotalSpace ℂ L)) :=
    ContMDiff.finsum_section_of_locallyFinite hloc hw
  apply hsum.congr
  intro p
  exact congrArg (fun v : L p => (⟨p, v⟩ : TotalSpace ℂ L))
    (actualReducedGeometryGlobalComparison_section_finsum G E R H1 H0 s p)

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryPUComparison
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryInverseRegularity -/
section

/-!
The actual PU comparison between every pair of ORIGINAL H0/H1 has a smooth
inverse on original smooth sections. A nonzero H0-smooth section through the
point is supplied by the existing native global-section theorem. Its actual
image under the comparison is H1-smooth and nonzero. In one fixed genuine
H1 chart the inverse is the quotient of two actual smooth scalar coefficients.
This proves inverse regularity; it does not assume physical identity smoothness
or a smoothly selected preferred chart, and it does not assert end agreement.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryLocalComparison
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryPUComparison

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryInverseRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
local notation "L" => ReducedFiber E R

/-- General local inverse calculation in the two original smooth structures.
The concrete PU comparison below supplies the forward regularity premise. -/
theorem reducedFiberEquiv_inverse_smoothSection_of_forward
    (M : ∀ p : Surface d, L p ≃L[ℂ] L p)
    (hM : ∀ s : ReducedSection E (R := R), SmoothReducedSection E H0 s →
      SmoothReducedSection E H1 (fun p => M p (s p)))
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H1 s) :
    SmoothReducedSection E H0 (fun p => (M p).symm (s p)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  change ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
    (fun p => (⟨p, (M p).symm (s p)⟩ : TotalSpace ℂ L))
  intro p
  let e0 := actualReducedGeometryChart G E R H0 p
  let e1 := actualReducedGeometryChart G E R H1 p
  have hp0 : p ∈ e0.baseSet := actualReducedGeometryChart_mem G E R H0 p
  have hp1 : p ∈ e1.baseSet := actualReducedGeometryChart_mem G E R H1 p
  let w : L p := (reducedCoordinates E H0 p).symm (1 : ℂ)
  have hw : w ≠ 0 := by
    intro hz
    have he := congrArg (reducedCoordinates E H0 p) hz
    change (reducedCoordinates E H0 p) ((reducedCoordinates E H0 p).symm (1 : ℂ)) =
      (reducedCoordinates E H0 p) 0 at he
    have hbad : (1 : ℂ) = 0 := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using he
    exact one_ne_zero hbad
  obtain ⟨t, ht, htp⟩ : ∃ t : ReducedSection E (R := R),
      SmoothReducedSection E H0 t ∧ t p = w := by
    letI := H0.complexBundle
    exact exists_smooth_section_value (𝓡 2) (F := ℂ) w
  have ht1 : SmoothReducedSection E H1 (fun q => M q (t q)) := hM t ht
  let f : Surface d → ℂ := fun q => (e1 ⟨q, M q (t q)⟩).2
  let g : Surface d → ℂ := fun q => (e1 ⟨q, s q⟩).2
  have hf : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ f p := by
    letI := H1.fiberBundle
    letI := H1.realBundle
    letI := H1.smoothBundle
    letI : MemTrivializationAtlas e1 := actualReducedGeometryChart_atlas G E R H1 p
    have ht1' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => (⟨q, M q (t q)⟩ : TotalSpace ℂ L)) := ht1
    exact (e1.contMDiffAt_section_iff hp1).mp ht1'.contMDiffAt
  have hg : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ g p := by
    letI := H1.fiberBundle
    letI := H1.realBundle
    letI := H1.smoothBundle
    letI : MemTrivializationAtlas e1 := actualReducedGeometryChart_atlas G E R H1 p
    have hs' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => (⟨q, s q⟩ : TotalSpace ℂ L)) := hs
    exact (e1.contMDiffAt_section_iff hp1).mp hs'.contMDiffAt
  have hfne : f p ≠ 0 := by
    intro hz
    have he : e1.continuousLinearMapAt ℂ p (M p (t p)) = 0 := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e1 hp1]
      exact hz
    have hmt : M p (t p) = 0 := by
      have hi := congrArg (e1.symmL ℂ p) he
      simpa only [e1.symmL_continuousLinearMapAt hp1, map_zero] using hi
    have htzero : t p = 0 := (M p).injective (by simpa only [map_zero] using hmt)
    exact hw (htp.symm.trans htzero)
  let a : Surface d → ℂ := fun q => g q * (f q)⁻¹
  have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun q => (f q)⁻¹) p :=
    (contDiffAt_inv ℝ hfne).contMDiffAt.comp p hf
  have ha : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ a p := by
    exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp p hg).clm_apply hinv
  letI : MemTrivializationAtlas e0 := actualReducedGeometryChart_atlas G E R H0 p
  have ht' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, t q⟩ : TotalSpace ℂ L)) := ht
  have ht0 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun q => (e0 ⟨q, t q⟩).2) p :=
    (e0.contMDiffAt_section_iff hp0).mp ht'.contMDiffAt
  have haprod : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun q => a q * (e0 ⟨q, t q⟩).2) p :=
    ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp p ha).clm_apply ht0
  apply (e0.contMDiffAt_section_iff hp0).mpr
  apply haprod.congr_of_eventuallyEq
  filter_upwards [e0.open_baseSet.mem_nhds hp0, e1.open_baseSet.mem_nhds hp1,
    hf.continuousAt.eventually_ne hfne] with q hq0 hq1 hqf
  have hMrep : M q (a q • t q) = s q := by
    apply (e1.continuousLinearEquivAt ℂ q hq1).injective
    change (e1 ⟨q, M q (a q • t q)⟩).2 = (e1 ⟨q, s q⟩).2
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e1 hq1,
      map_smul, map_smul, Trivialization.continuousLinearMapAt_apply_of_mem ℂ e1 hq1]
    change (g q * (f q)⁻¹) * f q = g q
    rw [mul_assoc, inv_mul_cancel₀ hqf, mul_one]
  have hrep : (M q).symm (s q) = a q • t q := by
    have hi := congrArg (M q).symm hMrep
    rw [ContinuousLinearEquiv.symm_apply_apply] at hi
    exact hi.symm
  rw [hrep, ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e0 hq0,
    map_smul, Trivialization.continuousLinearMapAt_apply_of_mem ℂ e0 hq0]
  rfl

/-- Actual inverse regularity for the SAME constructed PU equivalence.
The forward premise is discharged by the actual PU theorem, not assumed. -/
theorem actualReducedGeometryGlobalEquiv_inverse_smoothSection
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H1 s) :
    SmoothReducedSection E H0
      (fun p => (actualReducedGeometryGlobalEquiv G E R H1 H0 p).symm (s p)) := by
  apply reducedFiberEquiv_inverse_smoothSection_of_forward G E R H1 H0
    (actualReducedGeometryGlobalEquiv G E R H1 H0) _ s hs
  intro t ht
  have he : (fun p => actualReducedGeometryGlobalEquiv G E R H1 H0 p (t p)) =
      (fun p => actualReducedGeometryGlobalComparison G E R H1 H0 p (t p)) :=
    funext (fun p => actualReducedGeometryGlobalEquiv_apply G E R H1 H0 p (t p))
  rw [he]
  exact actualReducedGeometryGlobalComparison_smoothSection G E R H1 H0 t ht

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryInverseRegularity
end
end

/- BEGIN EXACT BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeComparison -/
section

/-!
The actual global relative comparison for EVERY pair of original H1/H0 and
their original F1/F0, on the same reduced range and induced total topology.
The actual positive-real PU comparison is patched with the actual two end
frame maps using the constructed disjoint smooth cutoffs. The resulting
fiber equivalence carries native smooth sections in both directions and
equals the prescribed end frame map on genuine open neighborhoods containing
the WHOLE original ends and one common positive-width original compact collar.

No physical identity smoothness, unitarity of this map, desired reference
existence or characteristic equality is assumed. Transporting the actual
connections and checking their original compatibility remains a later step.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryPUComparison
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryEndComparison
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeCutoff
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryInverseRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeComparison

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)
local notation "L" => ReducedFiber E R
local notation "MG" => actualReducedGeometryGlobalComparison G E R H1 H0
local notation "cG" => actualReducedGeometryGlobalCoefficient G E R H1 H0
local notation "ME" => actualReducedGeometryEndComparison G E R H1 H0 F1 F0
local notation "cE" => actualReducedGeometryEndCoefficient G E R H1 H0 F1 F0
local notation "χ" => actualReducedComparisonEndCutoff G E R H1 H0 F1 F0
local notation "V" => actualReducedComparisonEndOpen G E R H1 H0 F1 F0
local notation "U" => actualReducedGeometryEndComparisonDomain G E R H1 H0 F1 F0
local notation "e0" => actualReducedOriginalEndChart G E R H0 F0
local notation "e1" => actualReducedOriginalEndChart G E R H1 F1

def actualReducedRelativeInteriorWeight (p : Surface d) : ℝ := 1 - χ false p - χ true p

local notation "w" => actualReducedRelativeInteriorWeight G E R H1 H0 F1 F0

theorem actualReducedRelativeInteriorWeight_nonneg (p : Surface d) : 0 ≤ w p := by
  have hs := actualReducedComparisonEndCutoff_sum_le_one G E R H1 H0 F1 F0 p
  dsimp only [actualReducedRelativeInteriorWeight]
  linarith

theorem actualReducedRelativeInteriorWeight_smooth :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (contMDiff_const.sub
    (actualReducedComparisonEndCutoff_smooth G E R H1 H0 F1 F0 false)).sub
      (actualReducedComparisonEndCutoff_smooth G E R H1 H0 F1 F0 true)

def actualReducedRelativeComparison (p : Surface d) : L p →L[ℂ] L p :=
  w p • MG p + χ false p • ME false p + χ true p • ME true p

def actualReducedRelativeCoefficient (p : Surface d) : ℂ :=
  w p • cG p + χ false p • cE false p + χ true p • cE true p

private theorem endTerm_apply (side : Bool) (p : Surface d) (v : L p) :
    χ side p • ME side p v = (χ side p • cE side p) • v := by
  by_cases hz : χ side p = 0
  · simp only [hz, zero_smul]
  have hU : p ∈ U side := actualReducedComparisonEndCutoff_support G E R H1 H0 F1 F0 side
    (subset_closure hz)
  have hp0 := (actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 side p hU).1
  rw [actualReducedGeometryEndComparison_apply G E R H1 H0 F1 F0 side p hp0 v]
  exact (smul_assoc (χ side p) (cE side p) v).symm

theorem actualReducedRelativeComparison_apply (p : Surface d) (v : L p) :
    actualReducedRelativeComparison G E R H1 H0 F1 F0 p v =
      actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p • v := by
  change w p • MG p v + χ false p • ME false p v + χ true p • ME true p v = _
  rw [actualReducedGeometryGlobalComparison_apply G E R H1 H0 p v,
    endTerm_apply G E R H1 H0 F1 F0 false p v, endTerm_apply G E R H1 H0 F1 F0 true p v]
  simp only [actualReducedRelativeCoefficient, add_smul, smul_assoc]

private theorem endTerm_re_positive (side : Bool) (p : Surface d) (hp : χ side p ≠ 0) :
    0 < χ side p * (cE side p).re := by
  have hU : p ∈ U side := actualReducedComparisonEndCutoff_support G E R H1 H0 F1 F0 side
    (subset_closure hp)
  have hc := (actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 side p hU).2.2.1
  have hw : 0 < χ side p := lt_of_le_of_ne
    (actualReducedComparisonEndCutoff_bounds G E R H1 H0 F1 F0 side p).1 hp.symm
  exact mul_pos hw hc

private theorem endTerm_re_nonneg (side : Bool) (p : Surface d) :
    0 ≤ χ side p * (cE side p).re := by
  by_cases hz : χ side p = 0
  · simp only [hz, zero_mul, le_refl]
  exact (endTerm_re_positive G E R H1 H0 F1 F0 side p hz).le

theorem actualReducedRelativeCoefficient_re_positive (p : Surface d) :
    0 < (actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p).re := by
  have hg := actualReducedGeometryGlobalCoefficient_re_positive G E R H1 H0 p
  have hbase : 0 ≤ w p * (cG p).re :=
    mul_nonneg (actualReducedRelativeInteriorWeight_nonneg G E R H1 H0 F1 F0 p) hg.le
  have hi := endTerm_re_nonneg G E R H1 H0 F1 F0 false p
  have ho := endTerm_re_nonneg G E R H1 H0 F1 F0 true p
  change 0 < Complex.reCLM (w p • cG p + χ false p • cE false p + χ true p • cE true p)
  simp only [map_add, map_smul, smul_eq_mul]
  change 0 < w p * (cG p).re + χ false p * (cE false p).re + χ true p * (cE true p).re
  by_cases h0 : χ false p = 0
  · by_cases h1 : χ true p = 0
    · simpa only [actualReducedRelativeInteriorWeight, h0, h1, sub_zero, one_mul,
        zero_mul, add_zero] using hg
    · have hp := endTerm_re_positive G E R H1 H0 F1 F0 true p h1
      linarith
  · have hp := endTerm_re_positive G E R H1 H0 F1 F0 false p h0
    linarith

theorem actualReducedRelativeCoefficient_ne_zero (p : Surface d) :
    actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p ≠ 0 := by
  intro hz
  have hp := actualReducedRelativeCoefficient_re_positive G E R H1 H0 F1 F0 p
  rw [hz] at hp
  norm_num at hp

def actualReducedRelativeEquiv (p : Surface d) : L p ≃L[ℂ] L p where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ (L p)
    (actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p)
    (actualReducedRelativeCoefficient_ne_zero G E R H1 H0 F1 F0 p)
  continuous_toFun := by
    change Continuous (fun v : L p => actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p • v)
    exact continuous_const_smul _
  continuous_invFun := by
    change Continuous (fun v : L p => (actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p)⁻¹ • v)
    exact continuous_const_smul _

theorem actualReducedRelativeEquiv_apply (p : Surface d) (v : L p) :
    actualReducedRelativeEquiv G E R H1 H0 F1 F0 p v =
      actualReducedRelativeComparison G E R H1 H0 F1 F0 p v := by
  change actualReducedRelativeCoefficient G E R H1 H0 F1 F0 p • v = _
  exact (actualReducedRelativeComparison_apply G E R H1 H0 F1 F0 p v).symm

/-- Equality holds on the whole actual open end neighborhood, not just on
its original boundary or at individual compact-collar points. -/
theorem actualReducedRelativeComparison_eq_end_onOpen (side : Bool) {p : Surface d}
    (hp : p ∈ V side) :
    actualReducedRelativeComparison G E R H1 H0 F1 F0 p = ME side p := by
  have hone := actualReducedComparisonEndOpen_one G E R H1 H0 F1 F0 side hp
  have hother := actualReducedComparisonEndCutoff_other_zero G E R H1 H0 F1 F0 side hp
  apply ContinuousLinearMap.ext
  intro v
  change w p • MG p v + χ false p • ME false p v + χ true p • ME true p v = ME side p v
  cases side
  · have hi : χ false p = 1 := hone
    have ho : χ true p = 0 := hother
    simp only [actualReducedRelativeInteriorWeight,
      hi, ho, sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero]
  · have ho : χ true p = 1 := hone
    have hi : χ false p = 0 := hother
    simp only [actualReducedRelativeInteriorWeight,
      hi, ho, sub_zero, sub_self, zero_smul, one_smul, zero_add]

theorem actualReducedRelativeComparison_end_germ (side : Bool) {p : Surface d}
    (hp : p ∈ V side) :
    ∀ᶠ q in 𝓝 p, actualReducedRelativeComparison G E R H1 H0 F1 F0 q = ME side q := by
  filter_upwards [(actualReducedComparisonEndOpen_open G E R H1 H0 F1 F0 side).mem_nhds hp] with q hq
  exact actualReducedRelativeComparison_eq_end_onOpen G E R H1 H0 F1 F0 side hq

/-- Exact native unit-section equality as a genuine germ at every point
of the actual open equality region. -/
theorem actualReducedRelativeEquiv_end_unit_germ (side : Bool) {p : Surface d}
    (hp : p ∈ V side) :
    letI := H0.fiberBundle
    ∀ᶠ q in 𝓝 p,
      actualReducedRelativeEquiv G E R H1 H0 F1 F0 q ((e0 side).symmL ℂ q 1) =
        (e1 side).symmL ℂ q 1 := by
  letI := H0.fiberBundle
  filter_upwards [(actualReducedComparisonEndOpen_open G E R H1 H0 F1 F0 side).mem_nhds hp] with q hq
  have hU := actualReducedComparisonEndOpen_subset_domain G E R H1 H0 F1 F0 side hq
  have h0 := (actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 side q hU).1
  rw [actualReducedRelativeEquiv_apply,
    actualReducedRelativeComparison_eq_end_onOpen G E R H1 H0 F1 F0 side hq]
  exact actualReducedGeometryEndComparison_unit G E R H1 H0 F1 F0 side q h0

theorem actualReducedRelativeEquiv_originalEnd (side : Bool) (p : Circle × EndTime)
    (v : L (actualGenericSourceEndWithZero (d := d) side p)) :
    actualReducedRelativeEquiv G E R H1 H0 F1 F0
      (actualGenericSourceEndWithZero (d := d) side p) v = v := by
  have hp := actualReducedComparisonEndOpen_originalEnd G E R H1 H0 F1 F0 side p
  rw [actualReducedRelativeEquiv_apply,
    actualReducedRelativeComparison_eq_end_onOpen G E R H1 H0 F1 F0 side hp]
  exact actualReducedGeometryEndComparison_originalEnd G E R H1 H0 F1 F0 side p v

/-- Both original frame domains and the actual unit-section germ are supplied
on the full positive-width ORIGINAL compact collar needed by the reference predicate. -/
theorem actualReducedRelativeEquiv_compact_frames (side : Bool)
    (p : Circle × CollarTime (globalCollarWidth d))
    (hp : p.2.val < actualReducedComparisonCommonWidth G E R H1 H0 F1 F0) :
    letI := H0.fiberBundle
    let q := surfaceCore d (actualGenericSourceCollar (d := d) side p)
    q ∈ (e0 side).baseSet ∧ q ∈ (e1 side).baseSet ∧
      ∀ᶠ z in 𝓝 q,
        actualReducedRelativeEquiv G E R H1 H0 F1 F0 z ((e0 side).symmL ℂ z 1) =
          (e1 side).symmL ℂ z 1 := by
  letI := H0.fiberBundle
  let q := surfaceCore d (actualGenericSourceCollar (d := d) side p)
  have hq : q ∈ V side := actualReducedComparisonEndOpen_compact G E R H1 H0 F1 F0 side p hp
  have hU := actualReducedComparisonEndOpen_subset_domain G E R H1 H0 F1 F0 side hq
  have hd := actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 side q hU
  exact ⟨hd.1, hd.2.1, actualReducedRelativeEquiv_end_unit_germ G E R H1 H0 F1 F0 side hq⟩

theorem actualReducedRelativeComparison_smoothSection
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H0 s) :
    SmoothReducedSection E H1
      (fun p => actualReducedRelativeComparison G E R H1 H0 F1 F0 p (s p)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H1.fiberBundle
  letI := H1.realBundle
  letI := H1.smoothBundle
  have hG : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun p => (⟨p, MG p (s p)⟩ : TotalSpace ℂ L)) :=
    actualReducedGeometryGlobalComparison_smoothSection G E R H1 H0 s hs
  have hw : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun p => (⟨p, w p • MG p (s p)⟩ : TotalSpace ℂ L)) :=
    (actualReducedRelativeInteriorWeight_smooth G E R H1 H0 F1 F0).smul_section hG
  have hE (side : Bool) : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun p => (⟨p, χ side p • ME side p (s p)⟩ : TotalSpace ℂ L)) := by
    apply ContMDiffOn.smul_section_of_tsupport
      (actualReducedComparisonEndCutoff_smooth G E R H1 H0 F1 F0 side).contMDiffOn
      (actualReducedGeometryEndComparisonDomain_open G E R H1 H0 F1 F0 side)
      (actualReducedComparisonEndCutoff_support G E R H1 H0 F1 F0 side)
    intro p hp
    have hd := actualReducedGeometryEndComparisonDomain_spec G E R H1 H0 F1 F0 side p hp
    exact (actualReducedGeometryEndComparison_smoothSectionAt G E R H1 H0 F1 F0 s hs side p hd.1 hd.2.1).contMDiffWithinAt
  have hall := (hw.add_section (hE false)).add_section (hE true)
  apply hall.congr
  intro p
  rfl

theorem actualReducedRelativeEquiv_smoothSection
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H0 s) :
    SmoothReducedSection E H1
      (fun p => actualReducedRelativeEquiv G E R H1 H0 F1 F0 p (s p)) := by
  have he : (fun p => actualReducedRelativeEquiv G E R H1 H0 F1 F0 p (s p)) =
      (fun p => actualReducedRelativeComparison G E R H1 H0 F1 F0 p (s p)) :=
    funext (fun p => actualReducedRelativeEquiv_apply G E R H1 H0 F1 F0 p (s p))
  rw [he]
  exact actualReducedRelativeComparison_smoothSection G E R H1 H0 F1 F0 s hs

theorem actualReducedRelativeEquiv_inverse_smoothSection
    (s : ReducedSection E (R := R)) (hs : SmoothReducedSection E H1 s) :
    SmoothReducedSection E H0
      (fun p => (actualReducedRelativeEquiv G E R H1 H0 F1 F0 p).symm (s p)) :=
  reducedFiberEquiv_inverse_smoothSection_of_forward G E R H1 H0
    (actualReducedRelativeEquiv G E R H1 H0 F1 F0)
    (actualReducedRelativeEquiv_smoothSection G E R H1 H0 F1 F0) s hs

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeComparison
end
end

/- BEGIN EXACT BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeDifferentiability -/
section

/-!
The actual relative comparison preserves the native differentiability of every
section at every original source point. A fixed genuine H0 frame has a genuine
H1-smooth image. In those two fixed charts the transported section is the
product of its original coefficient and that smooth image coefficient. This
supplies the differentiability input for the native connection transport;
physical identity smoothness between the two atlases is never assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryLocalComparison
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeComparison

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeDifferentiability

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
local notation "L" => ReducedFiber E R

/-- Actual fixed-chart calculation. The concrete relative map below supplies
its forward smoothness premise by construction. -/
theorem reducedFiberEquiv_mdifferentiableAtSection_of_forward
    (M : ∀ p : Surface d, L p ≃L[ℂ] L p)
    (hM : ∀ s : ReducedSection E (R := R), SmoothReducedSection E H0 s →
      SmoothReducedSection E H1 (fun p => M p (s p)))
    (s : ReducedSection E (R := R)) (p : Surface d)
    (hs : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H0.fiberBundle; letI := H0.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
        (fun q => (⟨q, s q⟩ : TotalSpace ℂ L)) p) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := H1.fiberBundle; letI := H1.realBundle
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, M q (s q)⟩ : TotalSpace ℂ L)) p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.complexBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  let e0 := actualReducedGeometryChart G E R H0 p
  let e1 := actualReducedGeometryChart G E R H1 p
  let t := smoothFrame (𝓡 2) (V := L) p
  have ht : SmoothReducedSection E H0 t := smoothFrame_contMDiff (𝓡 2) p
  have hp0 : p ∈ e0.baseSet := actualReducedGeometryChart_mem G E R H0 p
  have hp1 : p ∈ e1.baseSet := actualReducedGeometryChart_mem G E R H1 p
  have hsg : ∀ᶠ q in 𝓝 p,
      s q = (e0 ⟨q, s q⟩).2 • t q := by
    filter_upwards [smoothFrame_trivialization_germ (𝓡 2) (V := L) p,
      e0.open_baseSet.mem_nhds hp0] with q htq hq0
    change t q = e0.symmL ℂ q 1 at htq
    rw [htq, ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e0 hq0]
    rw [← map_smul, smul_eq_mul, mul_one, e0.symmL_continuousLinearMapAt hq0]
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
      (fun q => (e0 ⟨q, s q⟩).2) p := by
    letI : MemTrivializationAtlas e0 := actualReducedGeometryChart_atlas G E R H0 p
    exact (e0.mdifferentiableAt_section_iff (𝓡 2) s hp0).mp hs
  have hMt : SmoothReducedSection E H1 (fun q => M q (t q)) := hM t ht
  letI := H1.fiberBundle
  letI := H1.complexBundle
  letI := H1.realBundle
  letI := H1.smoothBundle
  letI : MemTrivializationAtlas e1 := actualReducedGeometryChart_atlas G E R H1 p
  have hcM : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
      (fun q => (e1 ⟨q, M q (t q)⟩).2) p := by
    have hMt' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => (⟨q, M q (t q)⟩ : TotalSpace ℂ L)) := hMt
    exact ((e1.contMDiffAt_section_iff hp1).mp hMt'.contMDiffAt).mdifferentiableAt (by simp)
  have hmul : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (ContinuousLinearMap.mul ℝ ℂ) := (ContinuousLinearMap.mul ℝ ℂ).contMDiff
  have hprod : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
      (fun q => (e0 ⟨q, s q⟩).2 * (e1 ⟨q, M q (t q)⟩).2) p :=
    ((hmul.contMDiffAt.mdifferentiableAt (by simp)).comp p hc).clm_apply hcM
  apply (e1.mdifferentiableAt_section_iff (𝓡 2) (fun q => M q (s q)) hp1).mpr
  apply hprod.congr_of_eventuallyEq
  filter_upwards [hsg, e1.open_baseSet.mem_nhds hp1] with q hsq hq1
  have hMq : M q (s q) = (e0 ⟨q, s q⟩).2 • M q (t q) := by
    calc
      M q (s q) = M q ((e0 ⟨q, s q⟩).2 • t q) := congrArg (M q) hsq
      _ = (e0 ⟨q, s q⟩).2 • M q (t q) := map_smul (M q) _ _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e1 hq1, hMq,
    map_smul, Trivialization.continuousLinearMapAt_apply_of_mem ℂ e1 hq1]
  rfl

variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)

/-- Native differentiability for the SAME constructed relative comparison. -/
theorem actualReducedRelativeEquiv_mdifferentiableAtSection
    (s : ReducedSection E (R := R)) (p : Surface d)
    (hs : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H0.fiberBundle; letI := H0.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
        (fun q => (⟨q, s q⟩ : TotalSpace ℂ L)) p) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := H1.fiberBundle; letI := H1.realBundle
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, actualReducedRelativeEquiv G E R H1 H0 F1 F0 q (s q)⟩ : TotalSpace ℂ L)) p :=
  reducedFiberEquiv_mdifferentiableAtSection_of_forward G E R H1 H0
    (actualReducedRelativeEquiv G E R H1 H0 F1 F0)
    (actualReducedRelativeEquiv_smoothSection G E R H1 H0 F1 F0) s p hs

/-- The inverse is an actual native differentiable map of sections too. -/
theorem actualReducedRelativeEquiv_inverse_mdifferentiableAtSection
    (s : ReducedSection E (R := R)) (p : Surface d)
    (hs : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H1.fiberBundle; letI := H1.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
        (fun q => (⟨q, s q⟩ : TotalSpace ℂ L)) p) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := H0.fiberBundle; letI := H0.realBundle
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, (actualReducedRelativeEquiv G E R H1 H0 F1 F0 q).symm (s q)⟩ : TotalSpace ℂ L)) p :=
  reducedFiberEquiv_mdifferentiableAtSection_of_forward G E R H0 H1
    (fun p => (actualReducedRelativeEquiv G E R H1 H0 F1 F0 p).symm)
    (actualReducedRelativeEquiv_inverse_smoothSection G E R H1 H0 F1 F0) s p hs

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeDifferentiability
end
end

/- BEGIN EXACT BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedConnection -/
section

/-!
Literal transport of the ORIGINAL native b1 from H1 to H0 along the SAME
constructed relative complex fiber equivalence M. The native operator is
M^{-1}(b1(Ms)); its real-base connection laws use the actual differentiability
of M on arbitrary differentiable sections. Its native C-infinity law follows
from actual smooth section evaluations and the existing fixed tangent germs.
The original complex Leibniz law is preserved as well.

This transported connection is not declared physical-Hermitian: M has not
been declared unitary. A later purely imaginary scalar correction of the
original b0 will supply an actual physical-Hermitian comparison connection.
No characteristic equality or new reference predicate is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth
open KnotHolonomy.ContractRevision20261024.NativeTensorSectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeComparison
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedGeometryRelativeDifferentiability

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedConnection

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)
local notation "L" => ReducedFiber E R
local notation "M" => actualReducedRelativeEquiv G E R H1 H0 F1 F0

/-- The unchanged b1 is evaluated on the actual transported section and then
carried back by the actual fiber inverse. -/
def actualReducedTransportedDerivative (b1 : ReducedConnection E H1)
    (s : ReducedSection E (R := R)) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] L p := by
  letI := G.surfaceCharts
  exact ((M p).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (b1 (fun q => M q (s q)) p)

theorem actualReducedTransportedDerivative_apply (b1 : ReducedConnection E H1)
    (s : ReducedSection E (R := R)) (p : Surface d)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1 s p v =
      (M p).symm (b1 (fun q => M q (s q)) p v) := rfl

theorem actualReducedTransportedDerivative_add (b1 : ReducedConnection E H1)
    (s t : ReducedSection E (R := R)) (p : Surface d)
    (hs : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H0.fiberBundle; letI := H0.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) (T% s) p)
    (ht : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H0.fiberBundle; letI := H0.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) (T% t) p) :
    actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1 (s + t) p =
      actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1 s p +
      actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1 t p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H1.fiberBundle
  letI := H1.realBundle
  have hs1 := actualReducedRelativeEquiv_mdifferentiableAtSection G E R H1 H0 F1 F0 s p hs
  have ht1 := actualReducedRelativeEquiv_mdifferentiableAtSection G E R H1 H0 F1 F0 t p ht
  have hadd := b1.isCovariantDerivativeOnUniv.add hs1 ht1
  have hm : (fun q => M q ((s + t) q)) =
      (fun q => M q (s q)) + (fun q => M q (t q)) := by
    funext q
    exact map_add (M q) (s q) (t q)
  apply ContinuousLinearMap.ext
  intro v
  change (M p).symm (b1 (fun q => M q ((s + t) q)) p v) =
    (M p).symm (b1 (fun q => M q (s q)) p v) +
      (M p).symm (b1 (fun q => M q (t q)) p v)
  rw [hm, hadd, ContinuousLinearMap.add_apply, map_add]

theorem actualReducedTransportedDerivative_leibniz (b1 : ReducedConnection E H1)
    (s : ReducedSection E (R := R)) (f : Surface d → ℝ) (p : Surface d)
    (hs : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H0.fiberBundle; letI := H0.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) (T% s) p)
    (hf : letI := G.surfaceCharts; MDifferentiableAt (𝓡 2) 𝓘(ℝ) f p) :
    letI := G.surfaceCharts
    actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1 (f • s) p =
      f p • actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1 s p +
      (mvfderiv (𝓡 2) f p).smulRight (s p) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H1.fiberBundle
  letI := H1.realBundle
  have hs1 := actualReducedRelativeEquiv_mdifferentiableAtSection G E R H1 H0 F1 F0 s p hs
  have hleib := b1.isCovariantDerivativeOnUniv.leibniz hs1 hf
  have hm : (fun q => M q ((f • s) q)) = f • (fun q => M q (s q)) := by
    funext q
    exact ((M q).toContinuousLinearMap.restrictScalars ℝ).map_smul (f q) (s q)
  have hreal (a : ℝ) (w : L p) : (M p).symm (a • w) = a • (M p).symm w :=
    ((M p).symm.toContinuousLinearMap.restrictScalars ℝ).map_smul a w
  apply ContinuousLinearMap.ext
  intro v
  change (M p).symm (b1 (fun q => M q ((f • s) q)) p v) =
    f p • (M p).symm (b1 (fun q => M q (s q)) p v) +
      mvfderiv (𝓡 2) f p v • s p
  rw [hm, hleib, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, hreal, hreal,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A genuine native CovariantDerivative on the original H0. -/
def actualReducedTransportedConnection (b1 : ReducedConnection E H1) :
    ReducedConnection E H0 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H0.fiberBundle
  letI := H0.realBundle
  exact {
    toFun := actualReducedTransportedDerivative G E R H1 H0 F1 F0 b1
    isCovariantDerivativeOnUniv := {
      add := fun hs ht _ => actualReducedTransportedDerivative_add G E R H1 H0 F1 F0 b1 _ _ _ hs ht
      leibniz := fun hs hf _ => actualReducedTransportedDerivative_leibniz G E R H1 H0 F1 F0 b1 _ _ _ hs hf
    }
  }

theorem actualReducedTransportedConnection_apply (b1 : ReducedConnection E H1)
    (s : ReducedSection E (R := R)) (p : Surface d)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedTransportedConnection G E R H1 H0 F1 F0 b1 s p v =
      (M p).symm (b1 (fun q => M q (s q)) p v) := rfl

/-- Reuse the existing fixed tangent germs and finite-dimensional evaluation
criterion for a native one-form section in an arbitrary original H. -/
theorem originalReducedOneForm_smooth_of_field_evaluations
    (H : ReducedLineGeometry E R)
    (B : letI := G.surfaceCharts; ∀ p : Surface d, TangentSpace (𝓡 2) p →L[ℝ] L p)
    (hB : letI := G.surfaceCharts; letI := G.surfaceManifold
      ∀ X : ∀ p : Surface d, TangentSpace (𝓡 2) p,
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X) →
        SmoothReducedSection E H (fun p => B p (X p))) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := H.fiberBundle; letI := H.realBundle
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] ℂ)) ∞
      (fun p => (⟨p, B p⟩ : TotalSpace (Model 2 →L[ℝ] ℂ)
        (fun q => TangentSpace (𝓡 2) q →L[ℝ] L q))) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.realBundle
  letI := H.smoothBundle
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] ℂ) ∞
    (fun y => ContinuousLinearMap.inCoordinates (Model 2) (TangentSpace (𝓡 2)) ℂ L x y x y (B y)) x
  apply smoothAt_linearMap_of_evaluations
  intro u
  obtain ⟨X, hX, hgX⟩ := exists_smooth_tangent_frame_germ (𝓡 2) x u
  have h := (Bundle.contMDiffAt_section (IB := 𝓡 2) x).mp (hB X hX x)
  apply h.congr_of_eventuallyEq
  filter_upwards [hgX,
    (trivializationAt (Model 2) (TangentSpace (𝓡 2)) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt (Model 2) (TangentSpace (𝓡 2)) x),
    (trivializationAt ℂ L x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ℂ L x)] with y hxy hyT hyL
  change (trivializationAt ℂ L x).continuousLinearMapAt ℝ y
      (B y ((trivializationAt (Model 2) (TangentSpace (𝓡 2)) x).symmL ℝ y u)) =
    (trivializationAt ℂ L x ⟨y, B y (X y)⟩).2
  rw [← hxy, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hyL]

/-- Native C-infinity is proved for the literal transported operator, using
both actual directions of the SAME relative smooth fiber map. -/
theorem actualReducedTransportedConnection_smooth (b1 : ReducedConnection E H1)
    (h1 : ReducedCompatible E H1 b1) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := H0.fiberBundle; letI := H0.realBundle
    CovariantDerivative.ContMDiffCovariantDerivative
      (actualReducedTransportedConnection G E R H1 H0 F1 F0 b1) ∞ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  refine ⟨⟨?_⟩⟩
  intro s hs
  have hs0 : SmoothReducedSection E H0 s := contMDiffOn_univ.mp (by simpa using hs)
  apply ContMDiff.contMDiffOn
  apply originalReducedOneForm_smooth_of_field_evaluations G E R H0
    (fun p => actualReducedTransportedConnection G E R H1 H0 F1 F0 b1 s p)
  intro X hX
  have hs1 : SmoothReducedSection E H1 (fun q => M q (s q)) :=
    actualReducedRelativeEquiv_smoothSection G E R H1 H0 F1 F0 s hs0
  have hd1 : SmoothReducedSection E H1
      (fun p => b1 (fun q => M q (s q)) p (X p)) := by
    letI := H1.fiberBundle
    letI := H1.realBundle
    letI := H1.smoothBundle
    letI : CovariantDerivative.ContMDiffCovariantDerivative b1 ∞ := h1.1
    exact covariantAlong_smooth (𝓡 2) b1 hs1 hX
  exact actualReducedRelativeEquiv_inverse_smoothSection G E R H1 H0 F1 F0
    (fun p => b1 (fun q => M q (s q)) p (X p)) hd1

/-- The original complex Leibniz clause survives the actual native transport. -/
theorem actualReducedTransportedConnection_complexLeibniz
    (b1 : ReducedConnection E H1) (h1 : ReducedCompatible E H1 b1)
    (f : Surface d → ℂ) (s : ReducedSection E (R := R))
    (hf : letI := G.surfaceCharts; ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hs : SmoothReducedSection E H0 s) (p : Surface d)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedTransportedConnection G E R H1 H0 F1 F0 b1 (fun q => f q • s q) p v =
      f p • actualReducedTransportedConnection G E R H1 H0 F1 F0 b1 s p v +
        (letI := G.surfaceCharts; mvfderiv (𝓡 2) f p v) • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hm : (fun q => M q (f q • s q)) = (fun q => f q • M q (s q)) :=
    funext (fun q => map_smul (M q) (f q) (s q))
  simp only [actualReducedTransportedConnection_apply]
  rw [hm, h1.2.1 f (fun q => M q (s q)) hf
      (actualReducedRelativeEquiv_smoothSection G E R H1 H0 F1 F0 s hs),
    map_add, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedConnection
end
end

/- BEGIN EXACT BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedDifference -/
section

/-!
The SAME fixed but arbitrary ORIGINAL ReducedLineGeometry H and its two actual
native compatible connections. The existing native difference tensor and the
existing generic smooth-section/complex-line locality machinery supply an
intrinsic scalar one-form. Complex linearity follows by subtracting the two
original complex Leibniz laws; the original physical Hermitian law makes the
scalar purely imaginary. Smooth field evaluation uses one fixed local frame,
never regularity of the pointwise selected atlas.

This is the actual input for a later curvature-change/Stokes comparison. It
asserts neither an integral equality nor integrality, does not replace H by the
constructed geometry, and does not identify two different smooth atlases.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
open KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth
open KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame
open KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedDifference

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (R : NormalReduction E) (H : ReducedLineGeometry E R)
local notation "L" => ReducedFiber E R

/-- Literal b1-b0 in each unchanged physical reduced fiber. -/
def actualOriginalReducedNativeDifference (b1 b0 : ReducedConnection E H) :
    letI := G.surfaceCharts
    ∀ p : Surface d, L p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] L p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  exact CovariantDerivative.difference b1 b0

/-- The scalar is calculated from the ORIGINAL preferred fiber coordinates.
Its intrinsic character and regularity are proved below, not assumed. -/
def actualOriginalReducedDifferenceScalar (b1 b0 : ReducedConnection E H) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] ℂ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  exact ((lineCoordinates (V := L) p).toContinuousLinearMap.restrictScalars ℝ).comp
    (actualOriginalReducedNativeDifference G E R H b1 b0 p (lineUnit (V := L) p))

theorem actualOriginalReducedDifferenceScalar_apply
    (b1 b0 : ReducedConnection E H) (p : Surface d) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualOriginalReducedDifferenceScalar G E R H b1 b0 p v =
      reducedCoordinates E H p
        (actualOriginalReducedNativeDifference G E R H b1 b0 p
          ((reducedCoordinates E H p).symm 1) v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  rfl

/-- Existing native tensoriality, on every actual smooth section of this H. -/
theorem actualOriginalReducedNativeDifference_section
    (b1 b0 : ReducedConnection E H) (s : ∀ p : Surface d, L p)
    (hs : SmoothReducedSection E H s) (p : Surface d) :
    actualOriginalReducedNativeDifference G E R H b1 b0 p (s p) = b1 s p - b0 s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  exact IsCovariantDerivativeOn.difference_apply b1.isCovariantDerivativeOnUniv
    b0.isCovariantDerivativeOnUniv (hx := Set.mem_univ p)
      ((hs.contMDiffAt (x := p)).mdifferentiableAt (by simp))

/-- Complex linearity is obtained from the two ORIGINAL Leibniz clauses and
an already verified genuine global smooth section through the same vector. -/
theorem actualOriginalReducedNativeDifference_complex_smul
    (b1 b0 : ReducedConnection E H)
    (h1 : ReducedCompatible E H b1) (h0 : ReducedCompatible E H b0)
    (p : Surface d) (a : ℂ) (w : L p) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualOriginalReducedNativeDifference G E R H b1 b0 p (a • w) v =
      a • actualOriginalReducedNativeDifference G E R H b1 b0 p w v := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  obtain ⟨s, hs, hv⟩ := exists_smooth_section_value (𝓡 2) (F := ℂ) w
  have has : SmoothReducedSection E H (fun q => a • s q) :=
    contMDiffOn_univ.mp (complex_smul_contMDiffOn (𝓡 2)
      (contMDiff_const (c := a)).contMDiffOn hs.contMDiffOn)
  have hd := congrArg (fun A : TangentSpace (𝓡 2) p →L[ℝ] L p => A v)
    (actualOriginalReducedNativeDifference_section G E R H b1 b0 s hs p)
  have had := congrArg (fun A : TangentSpace (𝓡 2) p →L[ℝ] L p => A v)
    (actualOriginalReducedNativeDifference_section G E R H b1 b0
      (fun q => a • s q) has p)
  change actualOriginalReducedNativeDifference G E R H b1 b0 p (s p) v =
    b1 s p v - b0 s p v at hd
  change actualOriginalReducedNativeDifference G E R H b1 b0 p (a • s p) v =
    b1 (fun q => a • s q) p v - b0 (fun q => a • s q) p v at had
  rw [hv] at hd had
  rw [had, h1.2.1 (fun _ => a) s contMDiff_const hs p v,
    h0.2.1 (fun _ => a) s contMDiff_const hs p v]
  simpa only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul,
    add_zero, ← smul_sub] using congrArg (fun z => a • z) hd.symm

/-- The actual whole fiber difference acts by THIS scalar on every vector. -/
theorem actualOriginalReducedNativeDifference_scalar_action
    (b1 b0 : ReducedConnection E H)
    (h1 : ReducedCompatible E H b1) (h0 : ReducedCompatible E H b0)
    (p : Surface d) (w : L p) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualOriginalReducedNativeDifference G E R H b1 b0 p w v =
      actualOriginalReducedDifferenceScalar G E R H b1 b0 p v • w := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  calc
    actualOriginalReducedNativeDifference G E R H b1 b0 p w v =
        actualOriginalReducedNativeDifference G E R H b1 b0 p
          (lineCoordinates (V := L) p w • lineUnit (V := L) p) v :=
      congrArg (fun z => actualOriginalReducedNativeDifference G E R H b1 b0 p z v)
        (lineUnit_generates (V := L) p w).symm
    _ = lineCoordinates (V := L) p w •
        actualOriginalReducedNativeDifference G E R H b1 b0 p (lineUnit (V := L) p) v :=
      actualOriginalReducedNativeDifference_complex_smul G E R H b1 b0 h1 h0 p _ _ v
    _ = lineCoordinates (V := L) p w •
        (actualOriginalReducedDifferenceScalar G E R H b1 b0 p v • lineUnit (V := L) p) := by
      congr 1
      exact (lineUnit_generates (V := L) p _).symm
    _ = actualOriginalReducedDifferenceScalar G E R H b1 b0 p v • w := by
      rw [smul_comm, lineUnit_generates]

/-- Actual difference on the same smooth section, including the precise order
b1-b0. This relation is used in the subsequent Cartan calculation. -/
theorem actualOriginalReducedDerivative_difference
    (b1 b0 : ReducedConnection E H)
    (h1 : ReducedCompatible E H b1) (h0 : ReducedCompatible E H b0)
    (s : ∀ p : Surface d, L p) (hs : SmoothReducedSection E H s)
    (p : Surface d) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    b1 s p v - b0 s p v =
      actualOriginalReducedDifferenceScalar G E R H b1 b0 p v • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  rw [← actualOriginalReducedNativeDifference_scalar_action G E R H b1 b0 h1 h0]
  exact (congrArg (fun A : TangentSpace (𝓡 2) p →L[ℝ] L p => A v)
    (actualOriginalReducedNativeDifference_section G E R H b1 b0 s hs p)).symm

/-- Fixed-frame local expression proves smoothness of the actual intrinsic
scalar, without any joint regularity of the preferred chart selector. -/
theorem actualOriginalReducedDifferenceScalar_field_smooth
    (b1 b0 : ReducedConnection E H)
    (h1 : ReducedCompatible E H b1) (h0 : ReducedCompatible E H b0)
    (X : letI := G.surfaceCharts; ∀ p : Surface d, TangentSpace (𝓡 2) p)
    (hX : letI := G.surfaceCharts; letI := G.surfaceManifold;
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X)) :
    letI := G.surfaceCharts
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p => actualOriginalReducedDifferenceScalar G E R H b1 b0 p (X p)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b1 ∞ := h1.1
  letI : CovariantDerivative.ContMDiffCovariantDerivative b0 ∞ := h0.1
  intro x
  let e := trivializationAt ℂ L x
  let t := smoothFrame (𝓡 2) (V := L) x
  have ht : SmoothReducedSection E H t := smoothFrame_contMDiff (𝓡 2) x
  have hD := (covariantAlong_smooth (𝓡 2) b1 ht hX).sub_section
    (covariantAlong_smooth (𝓡 2) b0 ht hX)
  have hc := localCoefficient_smooth (𝓡 2) x hD
  apply (hc.contMDiffAt (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt ℂ L x))).congr_of_eventuallyEq
  filter_upwards [smoothFrame_trivialization_germ (𝓡 2) (V := L) x,
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ L x)] with p htp hp
  change t p = e.symmL ℂ p 1 at htp
  change actualOriginalReducedDifferenceScalar G E R H b1 b0 p (X p) =
    e.continuousLinearMapAt ℂ p (b1 t p (X p) - b0 t p (X p))
  rw [actualOriginalReducedDerivative_difference G E R H b1 b0 h1 h0 t ht,
    map_smul, htp, e.continuousLinearMapAt_symmL hp]
  simp only [smul_eq_mul, mul_one]

/-- The ORIGINAL physical Hermitian compatibility makes the actual scalar
purely imaginary. No unit normalization or metric is replaced. -/
theorem actualOriginalReducedDifferenceScalar_re
    (b1 b0 : ReducedConnection E H)
    (h1 : ReducedCompatible E H b1) (h0 : ReducedCompatible E H b0)
    (p : Surface d) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    (actualOriginalReducedDifferenceScalar G E R H b1 b0 p v).re = 0 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  let t := smoothFrame (𝓡 2) (V := L) p
  have ht : SmoothReducedSection E H t := smoothFrame_contMDiff (𝓡 2) p
  have hu : t p ≠ 0 := by
    rw [show t p = lineUnit (V := L) p from smoothFrame_value (𝓡 2) p]
    intro hz
    have hc := congrArg (lineCoordinates (V := L) p) hz
    change (lineCoordinates (V := L) p)
      ((lineCoordinates (V := L) p).symm 1) = (lineCoordinates (V := L) p) 0 at hc
    exact one_ne_zero (by
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using hc)
  have hinner : inner ℂ (t p) (t p) ≠ 0 := by
    intro hz
    have hp := (re_inner_self_pos (𝕜 := ℂ)).mpr hu
    rw [hz] at hp
    norm_num at hp
  let a := actualOriginalReducedDifferenceScalar G E R H b1 b0 p v
  have hzero : inner ℂ (b1 t p v - b0 t p v) (t p) +
      inner ℂ (t p) (b1 t p v - b0 t p v) = 0 := by
    have he := (h1.2.2 t t ht ht p v).symm.trans (h0.2.2 t t ht ht p v)
    rw [inner_sub_left, inner_sub_right]
    linear_combination he
  rw [actualOriginalReducedDerivative_difference G E R H b1 b0 h1 h0 t ht] at hzero
  have ha : (star a + a) * inner ℂ (t p) (t p) = 0 := by
    simpa only [a, add_mul, inner_smul_left, inner_smul_right, starRingEnd_apply] using hzero
  have hs : star a + a = 0 := (mul_eq_zero.mp ha).resolve_right hinner
  have hr : a.re + a.re = 0 := by
    simpa using congrArg Complex.re hs
  dsimp [a] at hr
  linarith

/-- The actual real one-form alpha is the imaginary part of the computed
native difference coefficient. The connection order remains b1-b0. -/
def actualOriginalReducedDifferenceOneForm (b1 b0 : ReducedConnection E H) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  exact Complex.imCLM.comp (actualOriginalReducedDifferenceScalar G E R H b1 b0 p)

theorem actualOriginalReducedDifferenceOneForm_apply
    (b1 b0 : ReducedConnection E H) (p : Surface d) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualOriginalReducedDifferenceOneForm G E R H b1 b0 p v =
      (actualOriginalReducedDifferenceScalar G E R H b1 b0 p v).im := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  rfl

theorem actualOriginalReducedDifferenceScalar_eq_imaginary
    (b1 b0 : ReducedConnection E H)
    (h1 : ReducedCompatible E H b1) (h0 : ReducedCompatible E H b0)
    (p : Surface d) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualOriginalReducedDifferenceScalar G E R H b1 b0 p v =
      (actualOriginalReducedDifferenceOneForm G E R H b1 b0 p v : ℂ) * Complex.I := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  apply Complex.ext
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
      using actualOriginalReducedDifferenceScalar_re G E R H b1 b0 h1 h0 p v
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero,
      actualOriginalReducedDifferenceOneForm_apply]

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedDifference
end
end

/- BEGIN EXACT BODY 10: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedDifference -/
section

/-!
The actual scalar difference between the literal transported native b1 and
original b0 on H0. Only the original complex Leibniz laws are needed for its
complex scalar action. The transported connection is not assumed physical-
Hermitian. The resulting scalar need not be imaginary; its imaginary part is
retained for the later actual original-compatible comparison connection.

All native pointwise difference tensors and preferred fiber coordinates are
the SAME existing objects. Their regularity is proved in a fixed genuine H0
frame, not by assuming any regularity of the pointwise atlas selector.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
open KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth
open KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame
open KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedDifference
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedConnection

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedDifference

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)
local notation "L" => ReducedFiber E R
local notation "bt" => actualReducedTransportedConnection G E R H1 H0 F1 F0
local notation "D" => actualOriginalReducedNativeDifference G E R H0

/-- The existing actual native scalar evaluated on the two specified
connections, in the exact order M^{-1}b1M - b0. -/
def actualReducedTransportDifferenceScalar
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] ℂ :=
  actualOriginalReducedDifferenceScalar G E R H0 (bt b1) b0 p

local notation "A" => actualReducedTransportDifferenceScalar G E R H1 H0 F1 F0

theorem actualReducedTransportDifference_complex_smul
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0)
    (p : Surface d) (a : ℂ) (w : L p)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    D (bt b1) b0 p (a • w) v = a • D (bt b1) b0 p w v := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.complexBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  obtain ⟨s, hs, hv⟩ := exists_smooth_section_value (𝓡 2) (F := ℂ) w
  have has : SmoothReducedSection E H0 (fun q => a • s q) :=
    contMDiffOn_univ.mp (complex_smul_contMDiffOn (𝓡 2)
      (contMDiff_const (c := a)).contMDiffOn hs.contMDiffOn)
  have hd := congrArg (fun B : TangentSpace (𝓡 2) p →L[ℝ] L p => B v)
    (actualOriginalReducedNativeDifference_section G E R H0 (bt b1) b0 s hs p)
  have had := congrArg (fun B : TangentSpace (𝓡 2) p →L[ℝ] L p => B v)
    (actualOriginalReducedNativeDifference_section G E R H0 (bt b1) b0
      (fun q => a • s q) has p)
  change D (bt b1) b0 p (s p) v = bt b1 s p v - b0 s p v at hd
  change D (bt b1) b0 p (a • s p) v =
    bt b1 (fun q => a • s q) p v - b0 (fun q => a • s q) p v at had
  rw [hv] at hd had
  rw [had, actualReducedTransportedConnection_complexLeibniz G E R H1 H0 F1 F0
    b1 h1 (fun _ => a) s contMDiff_const hs p v,
    h0.2.1 (fun _ => a) s contMDiff_const hs p v]
  simpa only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul,
    add_zero, ← smul_sub] using congrArg (fun z => a • z) hd.symm

/-- Every original physical fiber vector is acted on by the actual scalar A.
No Hermitian compatibility of bt is used or claimed. -/
theorem actualReducedTransportDifference_scalar_action
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0)
    (p : Surface d) (w : L p)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    D (bt b1) b0 p w v = A b1 b0 p v • w := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.complexBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  calc
    D (bt b1) b0 p w v = D (bt b1) b0 p
        (lineCoordinates (V := L) p w • lineUnit (V := L) p) v :=
      congrArg (fun z => D (bt b1) b0 p z v) (lineUnit_generates (V := L) p w).symm
    _ = lineCoordinates (V := L) p w • D (bt b1) b0 p (lineUnit (V := L) p) v :=
      actualReducedTransportDifference_complex_smul G E R H1 H0 F1 F0 b1 b0 h1 h0 p _ _ v
    _ = lineCoordinates (V := L) p w • (A b1 b0 p v • lineUnit (V := L) p) := by
      congr 1
      exact (lineUnit_generates (V := L) p _).symm
    _ = A b1 b0 p v • w := by rw [smul_comm, lineUnit_generates]

/-- Literal scalar action on every section differentiable at the point.
This includes the original totalized end-unit section at each frame point. -/
theorem actualReducedTransportDerivative_difference
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0)
    (s : ReducedSection E (R := R)) (p : Surface d)
    (hs : letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := H0.fiberBundle; letI := H0.realBundle
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) (T% s) p)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    bt b1 s p v - b0 s p v = A b1 b0 p v • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.complexBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  have hd := IsCovariantDerivativeOn.difference_apply
    (bt b1).isCovariantDerivativeOnUniv b0.isCovariantDerivativeOnUniv
    (hx := Set.mem_univ p) hs
  rw [← actualReducedTransportDifference_scalar_action G E R H1 H0 F1 F0 b1 b0 h1 h0]
  exact (congrArg (fun B : TangentSpace (𝓡 2) p →L[ℝ] L p => B v) hd).symm

/-- Actual scalar regularity is obtained in a fixed H0 frame, using the
proved native smoothness of the transported derivative and original b0. -/
theorem actualReducedTransportDifferenceScalar_field_smooth
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0)
    (X : letI := G.surfaceCharts; ∀ p : Surface d, TangentSpace (𝓡 2) p)
    (hX : letI := G.surfaceCharts; letI := G.surfaceManifold
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X)) :
    letI := G.surfaceCharts
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun p => A b1 b0 p (X p)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.complexBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative (bt b1) ∞ :=
    actualReducedTransportedConnection_smooth G E R H1 H0 F1 F0 b1 h1
  letI : CovariantDerivative.ContMDiffCovariantDerivative b0 ∞ := h0.1
  intro x
  let e := trivializationAt ℂ L x
  let t := smoothFrame (𝓡 2) (V := L) x
  have ht : SmoothReducedSection E H0 t := smoothFrame_contMDiff (𝓡 2) x
  have hD := (covariantAlong_smooth (𝓡 2) (bt b1) ht hX).sub_section
    (covariantAlong_smooth (𝓡 2) b0 ht hX)
  have hc := localCoefficient_smooth (𝓡 2) x hD
  apply (hc.contMDiffAt (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt ℂ L x))).congr_of_eventuallyEq
  filter_upwards [smoothFrame_trivialization_germ (𝓡 2) (V := L) x,
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ L x)] with p htp hp
  change t p = e.symmL ℂ p 1 at htp
  change A b1 b0 p (X p) = e.continuousLinearMapAt ℂ p (bt b1 t p (X p) - b0 t p (X p))
  rw [actualReducedTransportDerivative_difference G E R H1 H0 F1 F0 b1 b0 h1 h0 t p
    ((ht p).mdifferentiableAt (by simp)), map_smul, htp, e.continuousLinearMapAt_symmL hp]
  simp only [smul_eq_mul, mul_one]

/-- The actual imaginary part, retaining the b1 transport minus b0 order. -/
def actualReducedTransportDifferenceOneForm
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] ℝ := by
  letI := G.surfaceCharts
  exact Complex.imCLM.comp (A b1 b0 p)

theorem actualReducedTransportDifferenceOneForm_apply
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0) (p : Surface d)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedTransportDifferenceOneForm G E R H1 H0 F1 F0 b1 b0 p v =
      (A b1 b0 p v).im := rfl

theorem actualReducedTransportDifferenceOneForm_field_smooth
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0)
    (X : letI := G.surfaceCharts; ∀ p : Surface d, TangentSpace (𝓡 2) p)
    (hX : letI := G.surfaceCharts; letI := G.surfaceManifold
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X)) :
    letI := G.surfaceCharts
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun p => actualReducedTransportDifferenceOneForm G E R H1 H0 F1 F0 b1 b0 p (X p)) := by
  letI := G.surfaceCharts
  exact Complex.imCLM.contMDiff.comp
    (actualReducedTransportDifferenceScalar_field_smooth G E R H1 H0 F1 F0 b1 b0 h1 h0 X hX)

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedDifference
end
end

/- BEGIN EXACT BODY 11: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedImaginaryConnection -/
section

/-!
The actual original-H0 comparison connection is b* = b0 + i Im A, where A
is the computed native difference M^{-1}b1M-b0. It is constructed with the
native addOneForm operation. The original real-base native smoothness,
complex Leibniz and unchanged physical Hermitian laws are proved here.
No unitary property of M or physical metric smoothness is assumed.

The original compact-framing condition and equality with b1's imaginary
curvature remain distinct subsequent calculations using these actual data.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth
open KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedConnection
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedTransportedDifference

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedImaginaryConnection

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H1 H0 : ReducedLineGeometry E R)
variable (F1 : ReducedBoundaryFraming E H1) (F0 : ReducedBoundaryFraming E H0)
local notation "L" => ReducedFiber E R
local notation "α" => actualReducedTransportDifferenceOneForm G E R H1 H0 F1 F0

/-- The actual real-linear End-valued one-form i Im A. -/
def actualReducedImaginaryCorrection
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0) (p : Surface d) :
    letI := G.surfaceCharts
    L p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] L p := by
  letI := G.surfaceCharts
  letI : NormedAddCommGroup (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (NormedAddCommGroup (Model 2))
  letI : NormedSpace ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (NormedSpace ℝ (Model 2))
  let J : L p →L[ℝ] L p :=
    (Complex.I • ContinuousLinearMap.id ℂ (L p)).restrictScalars ℝ
  exact (ContinuousLinearMap.smulRightL ℝ (TangentSpace (𝓡 2) p) (L p) (α b1 b0 p)).comp J

theorem actualReducedImaginaryCorrection_apply
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0) (p : Surface d)
    (w : L p) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedImaginaryCorrection G E R H1 H0 F1 F0 b1 b0 p w v =
      ((α b1 b0 p v : ℂ) * Complex.I) • w := by
  letI := G.surfaceCharts
  change α b1 b0 p v • (Complex.I • w) = ((α b1 b0 p v : ℂ) * Complex.I) • w
  simpa only [Complex.real_smul] using (smul_assoc (α b1 b0 p v) Complex.I w).symm

/-- A genuine native connection on the SAME supplied original H0. -/
def actualReducedImaginaryConnection
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0) : ReducedConnection E H0 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H0.fiberBundle
  letI := H0.realBundle
  exact b0.addOneForm (actualReducedImaginaryCorrection G E R H1 H0 F1 F0 b1 b0)

theorem actualReducedImaginaryConnection_apply
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (s : ReducedSection E (R := R)) (p : Surface d)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0 s p v =
      b0 s p v + ((α b1 b0 p v : ℂ) * Complex.I) • s p := by
  letI := G.surfaceCharts
  change b0 s p v + actualReducedImaginaryCorrection G E R H1 H0 F1 F0 b1 b0 p (s p) v = _
  rw [actualReducedImaginaryCorrection_apply]

/-- The native connection smoothness follows from the actual smooth scalar
and original b0, on all original globally smooth sections. -/
theorem actualReducedImaginaryConnection_smooth
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := H0.fiberBundle; letI := H0.realBundle
    CovariantDerivative.ContMDiffCovariantDerivative
      (actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0) ∞ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := H0.fiberBundle
  letI := H0.complexBundle
  letI := H0.realBundle
  letI := H0.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b0 ∞ := h0.1
  refine ⟨⟨?_⟩⟩
  intro s hs
  have hs0 : SmoothReducedSection E H0 s := contMDiffOn_univ.mp (by simpa using hs)
  apply ContMDiff.contMDiffOn
  apply originalReducedOneForm_smooth_of_field_evaluations G E R H0
    (fun p => actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0 s p)
  intro X hX
  have hα := actualReducedTransportDifferenceOneForm_field_smooth
    G E R H1 H0 F1 F0 b1 b0 h1 h0 X hX
  have hiα : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p => (α b1 b0 p (X p) : ℂ) * Complex.I) := by
    have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).contMDiff.comp hα
    simpa only [Function.comp_def, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul] using h
  have hprod : SmoothReducedSection E H0
      (fun p => ((α b1 b0 p (X p) : ℂ) * Complex.I) • s p) :=
    contMDiffOn_univ.mp (complex_smul_contMDiffOn (𝓡 2) hiα.contMDiffOn hs0.contMDiffOn)
  have hall := (covariantAlong_smooth (𝓡 2) b0 hs0 hX).add_section hprod
  apply hall.congr
  intro p
  exact congrArg (fun w : L p => (⟨p, w⟩ : TotalSpace ℂ L))
    (actualReducedImaginaryConnection_apply G E R H1 H0 F1 F0 b1 b0 s p (X p))

theorem actualReducedImaginaryConnection_complexLeibniz
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h0 : ReducedCompatible E H0 b0)
    (f : Surface d → ℂ) (s : ReducedSection E (R := R))
    (hf : letI := G.surfaceCharts; ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hs : SmoothReducedSection E H0 s) (p : Surface d)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0 (fun q => f q • s q) p v =
      f p • actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0 s p v +
        (letI := G.surfaceCharts; mvfderiv (𝓡 2) f p v) • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [actualReducedImaginaryConnection_apply, actualReducedImaginaryConnection_apply,
    h0.2.1 f s hf hs p v]
  module

/-- The unchanged original physical Hermitian pairing is compatible because
the ACTUAL added scalar is purely imaginary. -/
theorem actualReducedImaginaryConnection_hermitian
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h0 : ReducedCompatible E H0 b0)
    (s t : ReducedSection E (R := R))
    (hs : SmoothReducedSection E H0 s) (ht : SmoothReducedSection E H0 t)
    (p : Surface d) (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    (letI := G.surfaceCharts; mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p v) =
      inner ℂ (actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0 s p v) (t p) +
      inner ℂ (s p) (actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0 t p v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let a : ℂ := (α b1 b0 p v : ℂ) * Complex.I
  have ha : star a + a = 0 := by
    apply Complex.ext <;> simp [a]
  have hz : star a * inner ℂ (s p) (t p) + a * inner ℂ (s p) (t p) = 0 := by
    rw [← add_mul, ha, zero_mul]
  rw [h0.2.2 s t hs ht p v, actualReducedImaginaryConnection_apply,
    actualReducedImaginaryConnection_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply]
  change inner ℂ (b0 s p v) (t p) + inner ℂ (s p) (b0 t p v) =
    (inner ℂ (b0 s p v) (t p) + star a * inner ℂ (s p) (t p)) +
      (inner ℂ (s p) (b0 t p v) + a * inner ℂ (s p) (t p))
  linear_combination -hz

/-- Literal original ReducedCompatible, on H0 and its original physical
Hermitian metric, is a theorem for the actual constructed b*. -/
theorem actualReducedImaginaryConnection_compatible
    (b1 : ReducedConnection E H1) (b0 : ReducedConnection E H0)
    (h1 : ReducedCompatible E H1 b1) (h0 : ReducedCompatible E H0 b0) :
    ReducedCompatible E H0 (actualReducedImaginaryConnection G E R H1 H0 F1 F0 b1 b0) := by
  refine ⟨actualReducedImaginaryConnection_smooth G E R H1 H0 F1 F0 b1 b0 h1 h0, ?_, ?_⟩
  · intro f s hf hs p v
    exact actualReducedImaginaryConnection_complexLeibniz G E R H1 H0 F1 F0 b1 b0 h0 f s hf hs p v
  · intro s t hs ht p v
    exact actualReducedImaginaryConnection_hermitian G E R H1 H0 F1 F0 b1 b0 h0 s t hs ht p v

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedImaginaryConnection
end
end
