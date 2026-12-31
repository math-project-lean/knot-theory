import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalProperSmoothEmbedding

/-! # Actual regular blowdown inverse in the genuine exterior and local open pieces -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalRegularInverseValue (d : ImmersedDisk K) (q : globalRegularTarget d) : GlobalBlowup d :=
  ((globalRegularHomeomorph d).symm q).val

theorem globalRegularInverseValue_continuous (d : ImmersedDisk K) : Continuous (globalRegularInverseValue d) :=
  continuous_subtype_val.comp (globalRegularHomeomorph d).symm.continuous

theorem globalRegularInverseValue_blowdown (d : ImmersedDisk K) (q : globalRegularTarget d) :
    globalBlowdownToShell d (globalRegularInverseValue d q) = q.val :=
  congrArg Subtype.val ((globalRegularHomeomorph d).apply_symm_apply q)

def regularInverseExteriorOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (globalRegularTarget d) :=
  ⟨globalRegularInverseValue d ⁻¹' globalExteriorImage d,
    (globalExteriorImage d).isOpen.preimage (globalRegularInverseValue_continuous d)⟩

def regularInverseLocalOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    TopologicalSpace.Opens (globalRegularTarget d) :=
  ⟨globalRegularInverseValue d ⁻¹' globalLocalSiteImage d y,
    (globalLocalSiteImage d y).isOpen.preimage (globalRegularInverseValue_continuous d)⟩

def regularInverseExteriorPoint (d : ImmersedDisk K) (q : regularInverseExteriorOpen d) : globalExteriorOpen d :=
  (globalExteriorDiffeomorph d).symm ⟨globalRegularInverseValue d q.val, q.property⟩

def regularInverseLocalPoint (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : regularInverseLocalOpen d y) : globalLocalOpen d y :=
  (globalLocalSiteDiffeomorph d y).symm ⟨globalRegularInverseValue d q.val, q.property⟩

theorem regularInverseExteriorPoint_inclusion (d : ImmersedDisk K) (q : regularInverseExteriorOpen d) :
    globalExteriorInclusion d (regularInverseExteriorPoint d q) = globalRegularInverseValue d q.val :=
  congrArg Subtype.val ((globalExteriorDiffeomorph d).apply_symm_apply _)

theorem regularInverseLocalPoint_inclusion (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : regularInverseLocalOpen d y) :
    globalLocalSiteInclusion d y (regularInverseLocalPoint d y q) = globalRegularInverseValue d q.val :=
  congrArg Subtype.val ((globalLocalSiteDiffeomorph d y).apply_symm_apply _)

theorem regularInverseExteriorPoint_value (d : ImmersedDisk K) (q : regularInverseExteriorOpen d) :
    (regularInverseExteriorPoint d q).val = q.val.val := by
  have h := congrArg (globalBlowdownToShell d) (regularInverseExteriorPoint_inclusion d q)
  exact h.trans (globalRegularInverseValue_blowdown d q.val)

theorem regularInverseLocalPoint_blowdown (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : regularInverseLocalOpen d y) :
    globalLocalMap d ⟨y, regularInverseLocalPoint d y q⟩ = (q.val.val : E4) := by
  have h := congrArg (fun z => (globalBlowdownToShell d z : E4)) (regularInverseLocalPoint_inclusion d y q)
  exact h.trans (congrArg Subtype.val (globalRegularInverseValue_blowdown d q.val))

/-- Original center exclusion is still explicit before applying a nonexceptional inverse. -/
theorem regularInverseLocalPoint_mem_attachment_source (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : regularInverseLocalOpen d y) :
    (regularInverseLocalPoint d y q).val ∈ (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).source := by
  refine ⟨?_, globalLocal_real_mem_chart d y (regularInverseLocalPoint d y q)⟩
  apply globalLocal_nonexceptional_off_double d ⟨y, regularInverseLocalPoint d y q⟩
  rw [regularInverseLocalPoint_blowdown]
  exact q.val.property

theorem regularInverseLocalPoint_mem_attachment_target (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : regularInverseLocalOpen d y) :
    (q.val.val : E4) ∈ (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).target := by
  have h := (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).map_source
    (regularInverseLocalPoint_mem_attachment_source d y q)
  change globalLocalMap d ⟨y, regularInverseLocalPoint d y q⟩ ∈ _ at h
  rwa [regularInverseLocalPoint_blowdown] at h

/-- The actual chosen global inverse has the already proved normalized attaching-inverse formula. -/
theorem regularInverseLocalPoint_value (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : regularInverseLocalOpen d y) :
    (regularInverseLocalPoint d y q).val =
      (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).symm (q.val.val : E4) := by
  have h := (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).left_inv
    (regularInverseLocalPoint_mem_attachment_source d y q)
  change (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).symm
    (globalLocalMap d ⟨y, regularInverseLocalPoint d y q⟩) = _ at h
  rw [regularInverseLocalPoint_blowdown] at h
  exact h.symm

theorem regularInverseExteriorPoint_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (regularInverseExteriorPoint d) := by
  apply (ContMDiff.subtypeVal_comp_iff (globalExteriorOpen d) _).mp
  exact ((contMDiff_subtype_val (U := globalRegularTarget d)).comp
    (contMDiff_subtype_val (U := regularInverseExteriorOpen d))).congr
      (regularInverseExteriorPoint_value d)

theorem regularInverseLocalPoint_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (regularInverseLocalPoint d y) := by
  apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
  have hv : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞
      (fun q : regularInverseLocalOpen d y => (q.val.val : E4)) :=
    (puncturedSpace_inclusion_immersion d).contMDiff.comp
      ((contMDiff_subtype_val (U := globalRegularTarget d)).comp
        (contMDiff_subtype_val (U := regularInverseLocalOpen d y)))
  exact ((normalizedAttachment_inverse_halfspace_smooth (disjointDoublePointSites d y)).comp_contMDiff
    hv (regularInverseLocalPoint_mem_attachment_target d y)).congr (regularInverseLocalPoint_value d y)

end KnotHolonomy.Dots.Development.ImmersedCobordism
