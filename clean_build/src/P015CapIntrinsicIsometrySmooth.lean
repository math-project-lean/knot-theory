import P015IntrinsicCoordinateReadback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
open SourceCapFilledCompact SourceCapFilledHausdorff
open KnotHolonomy.Dots.SharedGeometry
open GG02 GC03

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor)

/-- Only the genuine local intrinsic-distance equality remains to be supplied.
Locality, the exact original chart path-cost readout, positivity, and GC05
smoothness are derived from the same original physical cap tuple. -/
theorem outgoingCap_intrinsic_isometry_native_smoothAt
    (f : OpenPartialHomeomorph (CapFilledCarrier x d n) (CapFilledCarrier x d n))
    (z : capInteriorOpen x d n hn) (hz : z.val∈f.source)
    (hfz : f z.val∈capInteriorOpen x d n hn)
    (W : Set (CapFilledCarrier x d n)) (oW : IsOpen W) (zW : z.val∈W)
    (law : letI := capFilledChartedSpace x d n hn
      ∀ a∈W, ∀ b∈W,
        ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g univ (f a) (f b) =
          ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g univ a b) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ f z.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  letI := capFilled_t2Space x d n
  let z₁ : capInteriorOpen x d n hn := ⟨f z.val,hfz⟩
  let j₀ := outgoing877CoordinateChart x d n hn z original891TargetFrame
  let j₁ := outgoing877CoordinateChart x d n hn z₁ original891TargetFrame
  have hzj : z.val∈j₀.target := outgoing877_chart_center_mem x d n hn z original891TargetFrame
  have hfj : f z.val∈j₁.target := outgoing877_chart_center_mem x d n hn z₁ original891TargetFrame
  have hg : Continuous (fun q : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
      B.g q.proj q.snd q.snd) := B.physical.2.2.1.continuous
  obtain ⟨V₀,oV₀,zV₀,sV₀,loc₀⟩ := relative873_nearby_all_pairs
    (modelWithCornersEuclideanHalfSpace 4) B.g B.physical.2.1 hg z.val j₀.target j₀.open_target hzj
  obtain ⟨V₁,oV₁,zV₁,sV₁,loc₁⟩ := relative873_nearby_all_pairs
    (modelWithCornersEuclideanHalfSpace 4) B.g B.physical.2.1 hg (f z.val) j₁.target j₁.open_target hfj
  let N : Set (CapFilledCarrier x d n) := (W∩V₀) ∩ (f.source ∩ f ⁻¹' V₁)
  have oN : IsOpen N := (oW.inter oV₀).inter (f.isOpen_inter_preimage oV₁)
  let A : Set (Coord 4) := j₀.source ∩ j₀ ⁻¹' N
  have oA : IsOpen A := j₀.isOpen_inter_preimage oN
  have za : j₀.symm z.val∈A := by
    refine ⟨j₀.map_target hzj,?_⟩
    change j₀ (j₀.symm z.val)∈N
    rw [j₀.right_inv hzj]
    exact ⟨⟨zW,zV₀⟩,hz,zV₁⟩
  let E := outgoingCapIsometryCoordinates x d n hn z z₁ f
  have sA : A⊆E.source := by
    intro a ha
    exact ⟨ha.1,ha.2.2.1,sV₁ ha.2.2.2⟩
  have mA : MapsTo E A j₁.source := by
    intro a ha
    exact j₁.map_target (sV₁ ha.2.2.2)
  have hjE : ∀ a∈A, j₁ (E a)=f (j₀ a) := by
    intro a ha
    exact j₁.right_inv (sV₁ ha.2.2.2)
  have eqD : ∀ a∈A, ∀ w∈A,
      GC06.intrinsicBoxDistance (outgoingSameCapMetricCoeff x d n S hn anchor B z₁) j₁.source (E a) (E w) =
        GC06.intrinsicBoxDistance (outgoingSameCapMetricCoeff x d n S hn anchor B z) j₀.source a w := by
    intro a ha w hw
    have h₁ := outgoingSameCapMetricCoeff_distance x d n S hn anchor B z₁ j₁.source
      (Subset.refl _) (E a) (E w) (mA ha) (mA hw)
    have h₀ := outgoingSameCapMetricCoeff_distance x d n S hn anchor B z j₀.source
      (Subset.refl _) a w ha.1 hw.1
    change (ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g (j₁ '' j₁.source)
      (j₁ (E a)) (j₁ (E w))).toReal = _ at h₁
    change (ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g (j₀ '' j₀.source)
      (j₀ a) (j₀ w)).toReal = _ at h₀
    rw [j₁.image_source_eq_target,hjE a ha,hjE w hw] at h₁
    rw [j₀.image_source_eq_target] at h₀
    have hc : ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g j₁.target
        (f (j₀ a)) (f (j₀ w)) =
        ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g j₀.target (j₀ a) (j₀ w) :=
      (loc₁ univ (subset_univ _) _ ha.2.2.2 _ hw.2.2.2).2.symm.trans
        ((law _ ha.2.1.1 _ hw.2.1.1).trans
          (loc₀ univ (subset_univ _) _ ha.2.1.2 _ hw.2.1.2).2)
    exact h₁.symm.trans ((congrArg ENNReal.toReal hc).trans h₀)
  exact outgoingCap_local_isometry_native_smoothAt x d n S hn anchor B z z₁ f
    j₀.source j₁.source A j₀.open_source j₁.open_source oA (Subset.refl _) (Subset.refl _)
    sA (fun _ ha => ha.1) mA eqD z.val hzj za

#print axioms outgoingCap_intrinsic_isometry_native_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
