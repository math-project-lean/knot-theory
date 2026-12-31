import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthParamDerivative
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormCoefficients

/-! Genuine compact source tests constructed by zero extension through the
actual open arclength chart. The normal axis is part of this smooth chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold TopologicalSpace
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2OneForm

/-- The actual open longitude chart, retaining the entire normal plane. -/
def regularArclengthOpen (K : Representative) (c : Circle) : Opens Source :=
  ⟨(tubeArclengthSpatialChart K c).source,(tubeArclengthSpatialChart K c).open_source⟩

/-- Literal restriction of a Spatial test to the actual open source chart. -/
def regularArclengthRestrictedTest (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (x : regularArclengthOpen K c) : RealForm :=
  phi (tubeArclengthSpatialChart K c (x : Source))

/-- The genuine compact image controls the restricted test support. -/
theorem regularArclengthRestrictedTest_tsupport (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (hc : HasCompactSupport phi) :
    tsupport (regularArclengthRestrictedTest K c phi) ⊆
      (Subtype.val : regularArclengthOpen K c → Source) ⁻¹'
        ((tubeArclengthSpatialChart K c).symm '' tsupport phi) := by
  apply closure_minimal _ (((hc.image (tubeArclengthSpatialChart_symm_contMDiff K c).continuous).isClosed).preimage continuous_subtype_val)
  intro x hx
  refine ⟨tubeArclengthSpatialChart K c (x : Source),?_,?_⟩
  · exact subset_tsupport phi hx
  · exact (tubeArclengthSpatialChart K c).left_inv x.property

/-- Compactness on the open carrier is proved by a compact image contained in
the actual chart source, rather than inferred from an arbitrary restriction. -/
theorem regularArclengthRestrictedTest_hasCompactSupport (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    HasCompactSupport (regularArclengthRestrictedTest K c phi) := by
  let S : Set Source := (tubeArclengthSpatialChart K c).symm '' tsupport phi
  have hS : IsCompact S := hc.image (tubeArclengthSpatialChart_symm_contMDiff K c).continuous
  have hsub : S ⊆ Set.range (Subtype.val : regularArclengthOpen K c → Source) := by
    rintro x ⟨v,hv,rfl⟩
    exact ⟨⟨_,(tubeArclengthSpatialChart K c).mapsTo_symm (ht hv)⟩,rfl⟩
  have hp : IsCompact ((Subtype.val : regularArclengthOpen K c → Source) ⁻¹' S) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hsub).mpr hS
  exact HasCompactSupport.of_support_subset_isCompact hp
    ((subset_tsupport _).trans (regularArclengthRestrictedTest_tsupport K c phi hc))

/-- Genuine smoothness of the restricted test uses the actual arclength chart. -/
theorem regularArclengthRestrictedTest_contMDiff (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (hphi : ContDiff ℝ ∞ phi) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularArclengthRestrictedTest K c phi) := by
  have he : ContMDiff sourceModel 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : regularArclengthOpen K c => tubeArclengthSpatialChart K c (x : Source)) := by
    intro x
    exact (tubeArclengthSpatialChart_contMDiffAt K c x.property).comp x contMDiff_subtype_val.contMDiffAt
  exact hphi.contMDiff.comp he

/-- Actual zero extension from the genuine open longitude chart. -/
def regularArclengthTest (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) : Source → RealForm :=
  Function.extend (Subtype.val : regularArclengthOpen K c → Source)
    (regularArclengthRestrictedTest K c phi) 0

theorem regularArclengthTest_apply (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (x : Source)
    (hx : x ∈ (tubeArclengthSpatialChart K c).source) :
    regularArclengthTest K c phi x = phi (tubeArclengthSpatialChart K c x) :=
  Subtype.val_injective.extend_apply _ _ (⟨x,hx⟩ : regularArclengthOpen K c)

/-- The extension is genuinely smooth across the chart boundary because the
restricted test has compact support inside that open carrier. -/
theorem regularArclengthTest_contMDiff (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularArclengthTest K c phi) :=
  ContMDiff.extend_zero (regularArclengthRestrictedTest_hasCompactSupport K c phi hc ht)
    (regularArclengthRestrictedTest_contMDiff K c phi hphi)

theorem regularArclengthTest_hasCompactSupport (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    HasCompactSupport (regularArclengthTest K c phi) :=
  (regularArclengthRestrictedTest_hasCompactSupport K c phi hc ht).extend_zero continuous_subtype_val

/-- Exact actual compact image containment for the whole-source topological support. -/
theorem regularArclengthTest_tsupport (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    tsupport (regularArclengthTest K c phi) ⊆ (tubeArclengthSpatialChart K c).symm '' tsupport phi := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (regularArclengthRestrictedTest_hasCompactSupport K c phi hc ht).tsupport_extend_zero_subset
    continuous_subtype_val hx
  exact regularArclengthRestrictedTest_tsupport K c phi hc hy

/-- Literal inverse-chart identity on its true target. -/
theorem regularArclengthTest_symm (K : Representative) (c : Circle)
    (phi : EuclideanSpace ℝ (Fin 3) → RealForm) (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ (tubeArclengthSpatialChart K c).target) :
    regularArclengthTest K c phi ((tubeArclengthSpatialChart K c).symm v) = phi v := by
  rw [regularArclengthTest_apply K c phi _ ((tubeArclengthSpatialChart K c).mapsTo_symm hv),
    (tubeArclengthSpatialChart K c).right_inv hv]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
