import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthL2Projection
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialWeakRegularity

/-! Actual scalar cutoff functions in the original whole regular source.
Their genuine source-frame derivatives are the inverse arclength transports
of the ordinary Spatial derivatives, including across the chart boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory TopologicalSpace
open scoped Manifold ContDiff InnerProductSpace SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection
open KnotHolonomy.Dots.Development.EuclideanDirac
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

def arclengthSourceScalarRestricted (K : Representative) (c : Circle)
    (phi : Spatial → ℝ) (x : regularArclengthOpen K c) : ℝ :=
  phi (tubeArclengthSpatialChart K c (x : Source))

def arclengthSourceScalar (K : Representative) (c : Circle) (phi : Spatial → ℝ) : Source → ℝ :=
  Function.extend (Subtype.val : regularArclengthOpen K c → Source)
    (arclengthSourceScalarRestricted K c phi) 0

theorem arclengthSourceScalar_apply (K : Representative) (c : Circle) (phi : Spatial → ℝ)
    (x : Source) (hx : x ∈ (tubeArclengthSpatialChart K c).source) :
    arclengthSourceScalar K c phi x = phi (tubeArclengthSpatialChart K c x) :=
  Subtype.val_injective.extend_apply _ _ (⟨x,hx⟩ : regularArclengthOpen K c)

theorem arclengthSourceScalar_zero (K : Representative) (c : Circle) (phi : Spatial → ℝ)
    (x : Source) (hx : x ∉ (tubeArclengthSpatialChart K c).source) :
    arclengthSourceScalar K c phi x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y,rfl⟩
  exact hx y.property

theorem arclengthSourceScalar_symm (K : Representative) (c : Circle) (phi : Spatial → ℝ)
    (v : Spatial) (hv : v ∈ (tubeArclengthSpatialChart K c).target) :
    arclengthSourceScalar K c phi ((tubeArclengthSpatialChart K c).symm v) = phi v := by
  rw [arclengthSourceScalar_apply K c phi _ ((tubeArclengthSpatialChart K c).mapsTo_symm hv),
    (tubeArclengthSpatialChart K c).right_inv hv]

theorem arclengthSourceScalarRestricted_tsupport (K : Representative) (c : Circle)
    (phi : Spatial → ℝ) (hc : HasCompactSupport phi) :
    tsupport (arclengthSourceScalarRestricted K c phi) ⊆
      (Subtype.val : regularArclengthOpen K c → Source) ⁻¹'
        ((tubeArclengthSpatialChart K c).symm '' tsupport phi) := by
  apply closure_minimal _
    (((hc.image (tubeArclengthSpatialChart_symm_contMDiff K c).continuous).isClosed).preimage
      continuous_subtype_val)
  intro x hx
  exact ⟨tubeArclengthSpatialChart K c (x : Source), subset_tsupport phi hx,
    (tubeArclengthSpatialChart K c).left_inv x.property⟩

theorem arclengthSourceScalarRestricted_hasCompactSupport (K : Representative) (c : Circle)
    (phi : Spatial → ℝ) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    HasCompactSupport (arclengthSourceScalarRestricted K c phi) := by
  let S : Set Source := (tubeArclengthSpatialChart K c).symm '' tsupport phi
  have hS : IsCompact S := hc.image (tubeArclengthSpatialChart_symm_contMDiff K c).continuous
  have hsub : S ⊆ Set.range (Subtype.val : regularArclengthOpen K c → Source) := by
    rintro x ⟨v,hv,rfl⟩
    exact ⟨⟨_,(tubeArclengthSpatialChart K c).mapsTo_symm (ht hv)⟩,rfl⟩
  have hp : IsCompact ((Subtype.val : regularArclengthOpen K c → Source) ⁻¹' S) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hsub).mpr hS
  exact HasCompactSupport.of_support_subset_isCompact hp
    ((subset_tsupport _).trans (arclengthSourceScalarRestricted_tsupport K c phi hc))

theorem arclengthSourceScalar_contMDiff (K : Representative) (c : Circle)
    (phi : Spatial → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ (arclengthSourceScalar K c phi) := by
  apply ContMDiff.extend_zero (arclengthSourceScalarRestricted_hasCompactSupport K c phi hc ht)
  have he : ContMDiff sourceModel 𝓘(ℝ,Spatial) ∞
      (fun x : regularArclengthOpen K c => tubeArclengthSpatialChart K c (x : Source)) := by
    intro x
    exact (tubeArclengthSpatialChart_contMDiffAt K c x.property).comp x contMDiff_subtype_val.contMDiffAt
  exact hphi.contMDiff.comp he

theorem arclengthSourceScalar_hasCompactSupport (K : Representative) (c : Circle)
    (phi : Spatial → ℝ) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    HasCompactSupport (arclengthSourceScalar K c phi) :=
  (arclengthSourceScalarRestricted_hasCompactSupport K c phi hc ht).extend_zero continuous_subtype_val

theorem arclengthSourceScalar_tsupport_source (K : Representative) (c : Circle)
    (phi : Spatial → ℝ) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    tsupport (arclengthSourceScalar K c phi) ⊆ (tubeArclengthSpatialChart K c).source := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ :=
    (arclengthSourceScalarRestricted_hasCompactSupport K c phi hc ht).tsupport_extend_zero_subset
      continuous_subtype_val hx
  exact y.property

theorem arclengthSourceScalar_norm_le (K : Representative) (c : Circle)
    (phi : 𝓢(Spatial,ℝ)) (x : Source) :
    ‖arclengthSourceScalar K c phi x‖ ≤ ‖phi.toBoundedContinuousFunction‖ := by
  by_cases hx : x ∈ (tubeArclengthSpatialChart K c).source
  · rw [arclengthSourceScalar_apply K c phi x hx]
    exact phi.toBoundedContinuousFunction.norm_coe_le_norm _
  · rw [arclengthSourceScalar_zero K c phi x hx, norm_zero]
    exact norm_nonneg _

/-- The chart construction preserves the actual scalar source-frame derivative,
not merely a formal coordinate symbol. -/
theorem arclengthSourceScalar_derivative (K : Representative) (c : Circle)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (i : Fin 3) (x : Source) :
    mvfderiv sourceModel (arclengthSourceScalar K c phi) x (tubeCartesianSourceFrame K x i) =
      arclengthSourceScalar K c (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi : 𝓢(Spatial,ℝ)) x := by
  by_cases hx : x ∈ (tubeArclengthSpatialChart K c).source
  · let v := tubeArclengthSpatialChart K c x
    have hv : v ∈ (tubeArclengthSpatialChart K c).target :=
      (tubeArclengthSpatialChart K c).mapsTo hx
    have hinv : (tubeArclengthSpatialChart K c).symm v = x :=
      (tubeArclengthSpatialChart K c).left_inv hx
    have hs := (arclengthSourceScalar_contMDiff K c phi phi.smooth' hc ht).mdifferentiable (by simp)
      ((tubeArclengthSpatialChart K c).symm v)
    have he : (arclengthSourceScalar K c phi ∘ (tubeArclengthSpatialChart K c).symm) =ᶠ[𝓝 v]
        (phi : Spatial → ℝ) := by
      filter_upwards [(tubeArclengthSpatialChart K c).open_target.mem_nhds hv] with w hw
      exact arclengthSourceScalar_symm K c phi w hw
    have hd := tubeArclengthSpatialChart_fderiv K c (arclengthSourceScalar K c phi) v hs i
    rw [he.fderiv_eq,hinv] at hd
    rw [arclengthSourceScalar_apply K c _ x hx, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simpa only [EuclideanSpace.basisFun_apply] using hd.symm
  · have hnot : x ∉ tsupport (arclengthSourceScalar K c phi) :=
      fun hh => hx (arclengthSourceScalar_tsupport_source K c phi hc ht hh)
    have he : arclengthSourceScalar K c phi =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hd : mvfderiv sourceModel (arclengthSourceScalar K c phi) x =
        mvfderiv sourceModel (0 : Source → ℝ) x := by
      unfold mvfderiv
      rw [he.mfderiv_eq]
      ext v
      rfl
    rw [hd,mvfderiv_zero,zero_apply,arclengthSourceScalar_zero K c _ x hx]

end KnotHolonomy.Dots.Development.FixedConeBridge
