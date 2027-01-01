import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeSignedLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootNeighborhood

/-! The actual full-axis native end-cover lift, constructed from the original
Raw.GeometryConditions. There is no extra normal-form, atlas or connection
assumption: the normal form and its smooth O(2) coefficient were derived from
the original four-dimensional cone/product metric identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNativeLift
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryActualNormalIsometry BoundaryActualOrthogonalForm
open BoundaryNormalOrthogonal BoundaryNormalOrthogonalFamily BoundaryNormalPhaseCircle
open BoundarySignedNormalLift BoundaryLocalRootLift BoundaryNormalReflection
open BoundaryNativeSignedLift BoundaryConeRadialNeighborhood BoundaryLocalRootNeighborhood

universe u
variable {K : Representative} {d : ImmersedDisk K}

theorem metric_native_lift (G : Completion.Geometry d) (D : ASDGeometry.MetricData G)
    {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (c : Circle)
    (hsource : ((c,(0 : E2)),t) ∈
      (fullEndChartDiffeomorph G (D.normalCharts a) side).source) :
    ∃ (U : Set Source) (L : Source → Model 4) (reverse : Bool),
      IsOpen U ∧ (c,(0 : E2)) ∈ U ∧
      U ⊆ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side) ∧
      ContMDiffOn sourceModel 𝓘(ℝ,Model 4) ∞ L U ∧
      (∀ x ∈ U, L x ∈ ASDGeometry.uniformizingSource G n (D.normalCharts a)) ∧
      (∀ x ∈ U, ASDGeometry.uniformizingMap G n (D.normalCharts a) (L x) =
        endTubePoint (d := d) side t (tubeSourceCover n x)) ∧
      ∀ (k : ℤ) (x : Source),
        L (BoundaryFullCore.rotateSource (ASDAdjoint.deckCircle n k) x) =
          ASDAdjoint.deckCoordinates n (if reverse then -k else k) (L x) := by
  obtain ⟨W,O,hW,hW0,hstar,hO,hform⟩ :=
    actual_orthogonal_form_near_axis G D hD a side c t ht hsource
  let P : Source → fullEndSource := fun x => (tubeSourceCover n x,t)
  have hP : Continuous P :=
    (continuous_fst.prodMk ((ASDGeometry.normalCoverMap_continuous n).comp continuous_snd)).prodMk
      continuous_const
  let U₀ : Set Source := P ⁻¹' W
  have hU₀ : IsOpen U₀ := hW.preimage hP
  have hx₀ : (c,(0 : E2)) ∈ U₀ := by
    have hz : coverMap n (0 : E2) = 0 := by simp [coverMap]
    simpa only [U₀,P,mem_preimage,tubeSourceCover,hz] using hW0
  have haxis : ∀ x ∈ U₀, axisBasePoint (nativeBase t x) ∈ W := by
    intro x hx
    simpa only [nativeRadialSegment,zero_smul,P,tubeSourceCover,axisBasePoint,nativeBase] using
      hstar (P x) hx 0 ⟨le_rfl,zero_le_one⟩
  have hO₀ := (hO (c,t) hW0).1
  have hor : ∃ reverse : Bool, ∀ᶠ b in 𝓝 (c,t),
      ∀ z, O b z = signedNormalMap reverse (phase (O b)) z := by
    rcases locally_rotation_or_reflectionAt O (c,t) hO₀.continuousAt with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨reverse,hor⟩ := hor
  obtain ⟨V,hVsub,hV,hV0⟩ := mem_nhds_iff.1 hor
  obtain ⟨R,hR,hR0,hroot⟩ := exists_open_localRoot n (phase (O (c,t)))
  let phaseNative : Source → Circle := fun x => phase (O (nativeBase t x))
  have hphase : ∀ x ∈ U₀,
      ContMDiffAt sourceModel (𝓡 1) ∞ phaseNative x := by
    intro x hx
    exact (phase_circle_contMDiffAt normalBaseModel O (nativeBase t x)
      (hO _ (haxis x hx)).1).comp x (nativeBase_smooth t).contMDiffAt
  let U₁ : Set Source := U₀ ∩ nativeBase t ⁻¹' V
  have hU₁ : IsOpen U₁ := hU₀.inter (hV.preimage (nativeBase_smooth t).continuous)
  have hphaseOn : ContinuousOn phaseNative U₁ :=
    fun x hx => (hphase x hx.1).continuousAt.continuousWithinAt
  let U : Set Source := U₁ ∩ phaseNative ⁻¹' R
  have hU : IsOpen U := hphaseOn.isOpen_inter_preimage hU₁ hR
  have hxU : (c,(0 : E2)) ∈ U := ⟨⟨hx₀,hV0⟩,hR0⟩
  let L := nativeSignedLift G (D.normalCharts a) side n t c O reverse
  have hxchart : ∀ x ∈ U, tubeSourceCover n x ∈
      endChartDomain G (D.normalCharts a) side t := by
    intro x hx
    exact (fullEndChart_source_iff G (D.normalCharts a) side (P x)).1
      (hform (P x) hx.1.1).1
  have hsquare : ∀ x ∈ U, ASDGeometry.normalUniformizingCoordinates n (L x) =
      endChartCoordinates G (D.normalCharts a) side t (tubeSourceCover n x) := by
    intro x hx
    exact nativeSignedLift_square G (D.normalCharts a) side (Nat.ne_of_gt hD.1) t c O reverse x
      (hform (P x) hx.1.1).2.2.2 (hVsub hx.1.2)
  refine ⟨U,L,reverse,hU,hxU,?_,?_,?_,?_,?_⟩
  · intro x hx
    have he := (hxchart x hx).1
    change ‖coverMap n x.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) side) at he
    change ‖x.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) side)
    simpa only [coverMap_norm] using he
  · intro x hx
    exact (nativeSignedLift_smoothAt G (D.normalCharts a) side n t c O reverse x
      (hform _ (haxis x hx.1.1)).1
      (hO _ (haxis x hx.1.1)).1
      ((hroot _ hx.2).contMDiffAt (hR.mem_nhds hx.2))).contMDiffWithinAt
  · intro x hx
    exact nativeSignedLift_mem_cover G (D.normalCharts a) side t c O reverse
      (hxchart x hx) (hsquare x hx)
  · intro x hx
    exact nativeSignedLift_physical G (D.normalCharts a) side t c O reverse
      (hxchart x hx) (hsquare x hx)
  · exact nativeSignedLift_deck G (D.normalCharts a) side n t c O reverse

/-- Every actual end-axis point at any original time t>1 has the required
smooth full-axis lift into this same S.atlas chart. -/
theorem actual_native_lift {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (c : Circle) :
    let C := (S.atlas.charts
      (BoundaryConnectionRestriction.endSurfacePoint (d := d) side t c)).chart
    ∃ (U : Set Source) (L : Source → Model 4) (reverse : Bool),
      IsOpen U ∧ (c,(0 : E2)) ∈ U ∧
      U ⊆ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side) ∧
      ContMDiffOn sourceModel 𝓘(ℝ,Model 4) ∞ L U ∧
      (∀ x ∈ U, L x ∈ ASDGeometry.uniformizingSource S.completion n C) ∧
      (∀ x ∈ U, ASDGeometry.uniformizingMap S.completion n C (L x) =
        endTubePoint (d := d) side t (tubeSourceCover n x)) ∧
      ∀ (k : ℤ) (x : Source),
        L (BoundaryFullCore.rotateSource (ASDAdjoint.deckCircle n k) x) =
          ASDAdjoint.deckCoordinates n (if reverse then -k else k) (L x) := by
  let a := BoundaryConnectionRestriction.endSurfacePoint (d := d) side t c
  have he := hS.atlasReduction.1 a
  have hdom := actual_axis_mem_domain S side t c
  rw [he] at hdom
  have hs := (fullEndChart_source_iff S.completion (S.metricData.normalCharts a) side
    ((c,(0 : E2)),t)).2 hdom
  have h := metric_native_lift S.completion S.metricData hS.metric a side t ht c hs
  rw [← he] at h
  exact h

#print axioms metric_native_lift
#print axioms actual_native_lift

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNativeLift
