import KnotHolonomy.ContractRevision20261020.NativeEndTranslationMeasure

/-!
The actual inverse physical end chart and actual outward translation on
the original complement. These partial homeomorphisms are constructed
from the original open end map; they do not assert preservation of the
chosen normal atlas or any lift through its axis.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslationGeometry NativeEndTranslation

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def nativeEndPhysicalAnchor (side : Bool) (anchor : endSource (G := G) side) :
    physicalEndOpen G side :=
  ⟨endSourcePoint (G := G) side anchor,⟨anchor.val,rfl⟩⟩

/-- The inverse parameter takes values in the actual off-axis end
source, including its unchanged positivity and complement proofs. -/
def nativeEndParameterLift (side : Bool) (anchor : endSource (G := G) side)
    (q : ASDGeometry.Complement G) : endSource (G := G) side :=
  ⟨endParameter G side (nativeEndPhysicalAnchor G side anchor) q,
    physicalEndParameter_offAxis G side
      (physicalEndRetraction G side (nativeEndPhysicalAnchor G side anchor) q)⟩

theorem nativeEndParameterLift_base (side : Bool) (anchor : endSource (G := G) side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    endSourcePoint (G := G) side (nativeEndParameterLift G side anchor q) = q :=
  endPoint_endParameter G side (nativeEndPhysicalAnchor G side anchor) q hq

theorem nativeEndParameterLift_contMDiffAt (side : Bool)
    (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ (nativeEndParameterLift G side anchor) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiffAt.subtypeVal_comp_iff (endSource (G := G) side)
    (nativeEndParameterLift G side anchor) q).mp
  exact endParameter_contMDiffAt G side (nativeEndPhysicalAnchor G side anchor) q hq

def nativeEndBaseChart (side : Bool) (anchor : endSource (G := G) side) :
    OpenPartialHomeomorph (endSource (G := G) side) (ASDGeometry.Complement G) := by
  letI : Nonempty (endSource (G := G) side) := ⟨anchor⟩
  exact (nativeEndSourcePoint_isOpenEmbedding G side).toOpenPartialHomeomorph
    (endSourcePoint (G := G) side)

theorem nativeEndBaseChart_apply (side : Bool) (anchor : endSource (G := G) side)
    (p : endSource (G := G) side) :
    nativeEndBaseChart G side anchor p = endSourcePoint (G := G) side p := rfl

theorem nativeEndBaseChart_source (side : Bool) (anchor : endSource (G := G) side) :
    (nativeEndBaseChart G side anchor).source = Set.univ := rfl

theorem nativeEndBaseChart_target_iff (side : Bool) (anchor : endSource (G := G) side)
    (q : ASDGeometry.Complement G) :
    q ∈ (nativeEndBaseChart G side anchor).target ↔ q.val ∈ actualEndOpen G side := by
  simp only [nativeEndBaseChart,IsOpenEmbedding.toOpenPartialHomeomorph_target]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,rfl⟩
  · intro hq
    exact ⟨nativeEndParameterLift G side anchor q,
      nativeEndParameterLift_base G side anchor q hq⟩

theorem nativeEndBaseChart_symm_eq_parameter (side : Bool)
    (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    (nativeEndBaseChart G side anchor).symm q = nativeEndParameterLift G side anchor q := by
  apply (nativeEndSourcePoint_isOpenEmbedding G side).injective
  exact ((nativeEndBaseChart G side anchor).right_inv
    ((nativeEndBaseChart_target_iff G side anchor q).mpr hq)).trans
      (nativeEndParameterLift_base G side anchor q hq).symm

theorem nativeEndBaseChart_symm_contMDiffAt (side : Bool)
    (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ (nativeEndBaseChart G side anchor).symm q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (nativeEndParameterLift_contMDiffAt G side anchor q hq).congr_of_eventuallyEq
  filter_upwards [(physicalEndOpen G side).isOpen.mem_nhds hq] with y hy
  exact nativeEndBaseChart_symm_eq_parameter G side anchor y hy

/-- An actual partial homeomorphism from the original physical end to
its outward-translated image. Its source is unchanged for every c≥0. -/
def nativePhysicalEndTranslation (side : Bool) (anchor : endSource (G := G) side)
    (c : ℝ) (hc : 0 ≤ c) :
    OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G) := by
  letI : Nonempty (endSource (G := G) side) := ⟨anchor⟩
  exact (nativeEndBaseChart G side anchor).symm.trans
    ((nativeEndPhysicalMap_isOpenEmbedding G side c hc).toOpenPartialHomeomorph
      (nativeEndPhysicalMap G side c hc))

theorem nativePhysicalEndTranslation_source (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c) :
    (nativePhysicalEndTranslation G side anchor c hc).source =
      (nativeEndBaseChart G side anchor).target := by
  simp only [nativePhysicalEndTranslation,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ,inter_univ]

theorem nativePhysicalEndTranslation_apply (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement G) :
    nativePhysicalEndTranslation G side anchor c hc q =
      nativeEndPhysicalMap G side c hc ((nativeEndBaseChart G side anchor).symm q) := rfl

theorem nativePhysicalEndTranslation_contMDiffOn (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (nativePhysicalEndTranslation G side anchor c hc)
      (nativePhysicalEndTranslation G side anchor c hc).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q hq
  have hqt : q.val ∈ actualEndOpen G side :=
    (nativeEndBaseChart_target_iff G side anchor q).mp
      (by simpa only [nativePhysicalEndTranslation_source] using hq)
  exact (((nativeEndPhysicalMap_contMDiff G side c hc)
    ((nativeEndBaseChart G side anchor).symm q)).comp q
    (nativeEndBaseChart_symm_contMDiffAt G side anchor q hqt)).contMDiffWithinAt

theorem nativePhysicalEndTranslation_zero (side : Bool)
    (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    nativePhysicalEndTranslation G side anchor 0 (by rfl) q = q := by
  rw [nativePhysicalEndTranslation_apply,nativeEndBaseChart_symm_eq_parameter G side anchor q hq]
  have he : nativeEndPhysicalMap G side 0 (by rfl) = endSourcePoint (G := G) side := by
    funext p
    apply Subtype.ext
    change ASDGeometry.openEndMap (d := d) side (nativeEndShift 0 (by rfl) p.val) =
      ASDGeometry.openEndMap (d := d) side p.val
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      exact add_zero _
  rw [he]
  exact nativeEndParameterLift_base G side anchor q hq

end KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
