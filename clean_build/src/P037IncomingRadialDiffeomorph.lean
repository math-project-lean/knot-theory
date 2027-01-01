import P037IncomingCapSmoothAction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 GG41Original GG41Product P037IncomingAuxiliary P037IncomingShort
open P037OpenPartial P037Postings
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem outerRadial_norm_half_lt (v : outerRadialOpen) : (1/2 : ℝ) < ‖v.val‖ := by
  have hv : (1/2 : ℝ) < dist v.val (0 : E4) := v.property
  simpa only [dist_zero_right] using hv

theorem outerRadial_ne_zero (v : outerRadialOpen) : v.val ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) (outerRadial_norm_half_lt v))

def outerRadialBoundary (v : outerRadialOpen) : UnitS3 :=
  ⟨‖v.val‖⁻¹ • v.val,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (outerRadial_ne_zero v))]⟩

def outerRadialTime (v : outerRadialOpen) : outwardTime x d :=
  ⟨2 * capAttachmentWidth x d * (‖v.val‖-1),by
    have hv := outerRadial_norm_half_lt v
    have hw := capAttachmentWidth_pos x d
    change -capAttachmentWidth x d < _
    nlinarith⟩

def tailRadialInverse (v : outerRadialOpen) : ActualIncomingTail x d :=
  (outerRadialBoundary v,outerRadialTime x d v)

theorem tailRadialInverse_eq (v : outerRadialOpen) :
    tailRadialInverse x d v = (tailRadialHomeomorph x d).symm v := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖v.val‖⁻¹ • v.val = (dist v.val (0 : E4))⁻¹ • (v.val-0)
    simp only [dist_zero_right,sub_zero]
  · apply Subtype.ext
    change 2 * capAttachmentWidth x d * (‖v.val‖-1) =
      2 * capAttachmentWidth x d * (dist v.val (0 : E4)-1)
    rw [dist_zero_right]

theorem outerRadialNorm_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun v : outerRadialOpen => ‖v.val‖) := by
  intro v
  exact (contDiffAt_norm ℝ (outerRadial_ne_zero v)).comp_contMDiffAt
    (contMDiff_subtype_val (U := outerRadialOpen) v)

theorem tailRadialInverse_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (tailRadialInverse x d) := by
  apply ContMDiff.prodMk
  · have hi := outerRadialNorm_smooth.inv₀
      (fun v => norm_ne_zero_iff.mpr (outerRadial_ne_zero v))
    have hv := hi.smul (contMDiff_subtype_val (U := outerRadialOpen))
    exact hv.codRestrict_sphere (fun v => (outerRadialBoundary v).property)
  · apply (ContMDiff.subtypeVal_comp_iff (outwardTime x d) _).mp
    exact contMDiff_const.mul (outerRadialNorm_smooth.sub contMDiff_const)

theorem tailRadial_smooth :
    ContMDiff SphereTimeModel (𝓡 4) ∞ (tailRadial x d) :=
  (contMDiff_const.add ((contMDiff_subtype_val.comp contMDiff_snd).div_const _)).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

def tailRadialDiffeomorph : Diffeomorph SphereTimeModel (𝓡 4)
    (ActualIncomingTail x d) outerRadialOpen ∞ where
  toEquiv := (tailRadialHomeomorph x d).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff outerRadialOpen _).mp
    have he : (Subtype.val ∘ tailRadialHomeomorph x d) = tailRadial x d :=
      funext (tailRadialHomeomorph_value x d)
    change ContMDiff SphereTimeModel (𝓡 4) ∞ (Subtype.val ∘ tailRadialHomeomorph x d)
    rw [he]
    exact tailRadial_smooth x d
  contMDiff_invFun := by
    change ContMDiff (𝓡 4) SphereTimeModel ∞ (tailRadialHomeomorph x d).symm
    rw [←funext (tailRadialInverse_eq x d)]
    exact tailRadialInverse_smooth x d

private theorem outerRadial_nonempty : Nonempty outerRadialOpen := by
  refine ⟨⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ),?_⟩⟩
  change (1/2 : ℝ) < dist _ (0 : E4)
  norm_num [dist_zero_right]

def tailRadialPartial : PartialDiffeomorph SphereTimeModel (𝓡 4)
    (ActualIncomingTail x d) E4 ∞ :=
  (tailRadialDiffeomorph x d).toPartialDiffeomorph.trans
    (inclusion (𝓡 4) outerRadialOpen outerRadial_nonempty)

theorem tailRadialPartial_source : (tailRadialPartial x d).source = univ := by
  ext p
  change (p ∈ univ ∧ (tailRadialDiffeomorph x d) p ∈ (univ : Set outerRadialOpen)) ↔ p ∈ univ
  simp

theorem tailRadialPartial_value (q : ActualIncomingTail x d) :
    tailRadialPartial x d q = tailRadial x d q := tailRadialHomeomorph_value x d q

section Local
variable {M X Y EM EX EY HM HX HY : Type*}
  [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HM] [TopologicalSpace HX] [TopologicalSpace HY]
  [ChartedSpace HM M] [ChartedSpace HX X] [ChartedSpace HY Y]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EX HX)
  (K : ModelWithCorners ℝ EY HY)

theorem localDiffeomorph_from_posting
    (e : PartialDiffeomorph I J M X ∞) (he : e.source = univ)
    (r : PartialDiffeomorph I K M Y ∞) (hr : r.source = univ)
    (f : X → Y) (law : ∀ a, f (e a) = r a) (a : M) :
    IsLocalDiffeomorphAt J K ∞ f (e a) := by
  refine ⟨e.symm.trans r, ?_, ?_⟩
  · refine ⟨e.map_source (he ▸ mem_univ a), ?_⟩
    change e.symm (e a) ∈ r.source
    rw [hr]; trivial
  · intro p hp
    change f p = r (e.symm p)
    exact (congrArg f (e.right_inv hp.1)).symm.trans (law (e.symm p))
end Local

variable (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)

def shortTailRadialPartial : PartialDiffeomorph SphereTimeModel (𝓡 4) (ShortTail β) E4 ∞ :=
  (tailInclusionDiffeomorph x d β hβ).trans (tailRadialPartial x d)

include hβw in
theorem shortTailRadialPartial_source : (shortTailRadialPartial x d β hβ).source = univ := by
  ext p
  change (p ∈ (tailInclusionDiffeomorph x d β hβ).source ∧
    _ ∈ (tailRadialPartial x d).source) ↔ p ∈ univ
  rw [tailInclusionDiffeomorph_source x d β hβ hβw,tailRadialPartial_source]
  simp

theorem radialCoordinates_short_localDiffeomorph :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (radialCoordinates x d) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  intro p
  have hp : p ∈ range (capPoint x d) ∪ range (shortTailPoint x d β hβw) := by
    rw [cap_shortTail_cover x d β hβ hβw]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact localDiffeomorph_from_posting (𝓡 4) (𝓡 4) (𝓡 4)
      (shortCapPosting x d β hβ hβw) (shortCapPosting_source x d β hβ hβw)
      ballChart rfl (radialCoordinates x d) (radialCoordinates_cap x d) a
  · apply localDiffeomorph_from_posting SphereTimeModel (𝓡 4) (𝓡 4)
      (shortTailPosting x d β hβ hβw) (shortTailPosting_source x d β hβ hβw)
      (shortTailRadialPartial x d β hβ) (shortTailRadialPartial_source x d β hβ hβw)
      (radialCoordinates x d) _ q
    intro b
    change tailRadial x d (tailInclusion x d β hβw b) =
      tailRadialPartial x d (tailInclusionDiffeomorph x d β hβ b)
    rw [tailRadialPartial_value,tailInclusionDiffeomorph_value x d β hβ hβw]

def radialDiffeomorph :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    Diffeomorph (𝓡 4) (𝓡 4) (ActualIncomingNativeCap x d) E4 ∞ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact (radialCoordinates_short_localDiffeomorph x d β hβ hβw).diffeomorphOfBijective
    ⟨radialCoordinates_injective x d,radialCoordinates_surjective x d⟩

theorem radialDiffeomorph_value (p : ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    radialDiffeomorph x d β hβ hβw p = radialCoordinates x d p := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  rfl

theorem radialDiffeomorph_cap (a : incomingCapBall) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    radialDiffeomorph x d β hβ hβw (capPoint x d a) = a.val := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact radialCoordinates_cap x d a

theorem radialDiffeomorph_tail (q : ActualIncomingTail x d) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    radialDiffeomorph x d β hβ hβw (tailPoint x d q) = tailRadial x d q := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact radialCoordinates_tail x d q

#print axioms tailRadialDiffeomorph
#print axioms radialCoordinates_short_localDiffeomorph
#print axioms radialDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
