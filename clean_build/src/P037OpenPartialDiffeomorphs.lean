import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OpenPartial

variable {M N E F H G : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [ChartedSpace H M] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

/-- The genuine open-subtype inclusion, including its actual local inverse. -/
def inclusion (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I I U M ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe hU
  refine {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := ?_ }
  intro p hp
  apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target p).mp
  have hEq : (Subtype.val ∘ e.symm) =ᶠ[𝓝 p] (id : M → M) := by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact e.right_inv hq
  exact (contMDiffAt_id.congr_of_eventuallyEq hEq).contMDiffWithinAt

theorem inclusion_value (U : TopologicalSpace.Opens M) (hU : Nonempty U) (p : U) :
    inclusion I U hU p = p.val := rfl

theorem inclusion_source (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (inclusion I U hU).source = univ := rfl

theorem inclusion_target (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (inclusion I U hU).target = U := by
  exact U.openPartialHomeomorphSubtypeCoe_target hU

def restrictDomain (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (e : PartialDiffeomorph I J M N ∞) : PartialDiffeomorph I J U N ∞ :=
  (inclusion I U hU).trans e

theorem restrictDomain_source (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (e : PartialDiffeomorph I J M N ∞) :
    (restrictDomain I J U hU e).source = Subtype.val ⁻¹' e.source := by
  change univ ∩ Subtype.val ⁻¹' e.source = _
  exact univ_inter _

def betweenOpens (U V : TopologicalSpace.Opens M) (hU : Nonempty U) (hV : Nonempty V) :
    PartialDiffeomorph I I U V ∞ :=
  (inclusion I U hU).trans (inclusion I V hV).symm

theorem betweenOpens_source (U V : TopologicalSpace.Opens M)
    (hU : Nonempty U) (hV : Nonempty V) (hUV : U ≤ V) :
    (betweenOpens I U V hU hV).source = univ := by
  ext p
  change (p ∈ univ ∧ p.val ∈ (inclusion I V hV).target) ↔ p ∈ univ
  rw [inclusion_target]
  exact ⟨fun _ => trivial,fun _ => ⟨trivial,hUV p.property⟩⟩

theorem betweenOpens_value (U V : TopologicalSpace.Opens M)
    (hU : Nonempty U) (hV : Nonempty V) (hUV : U ≤ V) (p : U) :
    betweenOpens I U V hU hV p = ⟨p.val,hUV p.property⟩ := by
  apply Subtype.ext
  have hp : p.val ∈ (inclusion I V hV).target := by
    rw [inclusion_target]
    exact hUV p.property
  exact (inclusion I V hV).right_inv hp

/-- Product with the genuine open real interval; its clock is unchanged. -/
def productOpenInclusion (U : TopologicalSpace.Opens ℝ) (hU : Nonempty U) :
    PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)) (M × U) (M × ℝ) ∞ := by
  let e := (OpenPartialHomeomorph.refl M).prod (U.openPartialHomeomorphSubtypeCoe hU)
  refine {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
    contMDiffOn_invFun := ?_ }
  intro p hp
  have hi : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (U.openPartialHomeomorphSubtypeCoe hU).symm p.2 :=
    (inclusion 𝓘(ℝ,ℝ) U hU).contMDiffOn_invFun.contMDiffAt
      ((U.openPartialHomeomorphSubtypeCoe hU).open_target.mem_nhds hp.2)
  exact (contMDiffAt_fst.prodMk (hi.comp p contMDiffAt_snd)).contMDiffWithinAt

theorem productOpenInclusion_value (U : TopologicalSpace.Opens ℝ) (hU : Nonempty U)
    (p : M × U) : productOpenInclusion I U hU p = (p.1,p.2.val) := rfl

theorem productOpenInclusion_source (U : TopologicalSpace.Opens ℝ) (hU : Nonempty U) :
    (productOpenInclusion (M := M) I U hU).source = univ := by
  change univ ×ˢ univ = univ
  exact univ_prod_univ

theorem productOpenInclusion_target (U : TopologicalSpace.Opens ℝ) (hU : Nonempty U) :
    (productOpenInclusion (M := M) I U hU).target = univ ×ˢ (U : Set ℝ) := by
  change univ ×ˢ (U.openPartialHomeomorphSubtypeCoe hU).target = _
  rw [U.openPartialHomeomorphSubtypeCoe_target hU]

def productBetweenOpens (U V : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) (hV : Nonempty V) :
    PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)) (M × U) (M × V) ∞ :=
  (productOpenInclusion I U hU).trans (productOpenInclusion I V hV).symm

theorem productBetweenOpens_source (U V : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) (hV : Nonempty V) (hUV : U ≤ V) :
    (productBetweenOpens (M := M) I U V hU hV).source = univ := by
  ext p
  change (p ∈ (productOpenInclusion I U hU).source ∧
    productOpenInclusion I U hU p ∈ (productOpenInclusion I V hV).target) ↔ p ∈ univ
  rw [productOpenInclusion_source,productOpenInclusion_target,productOpenInclusion_value]
  exact ⟨fun _ => trivial,fun _ => ⟨trivial,trivial,hUV p.2.property⟩⟩

theorem productBetweenOpens_value (U V : TopologicalSpace.Opens ℝ)
    (hU : Nonempty U) (hV : Nonempty V) (hUV : U ≤ V) (p : M × U) :
    productBetweenOpens I U V hU hV p = (p.1,⟨p.2.val,hUV p.2.property⟩) := by
  let q : M × V := (p.1,⟨p.2.val,hUV p.2.property⟩)
  have hq : q ∈ (productOpenInclusion I V hV).source := by
    rw [productOpenInclusion_source];trivial
  exact (productOpenInclusion I V hV).left_inv hq

theorem fullSource_bridge {P : Type*} [TopologicalSpace P]
    (f : OpenPartialHomeomorph P M) (g : OpenPartialHomeomorph P N)
    (hf : f.source = univ) (hg : g.source = univ) (a : M) (b : N) :
    (a ∈ (f.symm.trans g).source ∧ (f.symm.trans g) a = b) ↔
      ∃ p, f p = a ∧ g p = b := by
  constructor
  · rintro ⟨ha,hab⟩
    exact ⟨f.symm a,f.right_inv ha.1,hab⟩
  · rintro ⟨p,rfl,rfl⟩
    have hp : p ∈ f.source := hf ▸ mem_univ p
    refine ⟨⟨f.map_source hp,?_⟩,?_⟩
    · rw [hg];trivial
    · change g (f.symm (f p)) = g p
      rw [f.left_inv hp]

#print axioms inclusion
#print axioms productOpenInclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OpenPartial
