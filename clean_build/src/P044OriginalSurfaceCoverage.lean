import P044CompactSurfaceSourceGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Full original surface source coverage and genuine source injectivity.
The only missing lines of the open angular fundamental domain are the
actual two angular seams, whose literal parameter-plane measure is zero
in P044SurfaceSeamMeasure. The full Q/B finite bands remain retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044OriginalCoverage
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020 NativeSurfaceEndRegularity PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031047 GP031050 P044SurfaceExtension P044CompactSource
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-- Every actual original surface point is either on the whole compact
source or on one of the two positive-time original ends. -/
theorem original_surface_core_or_end {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) :
    p ∈ range (surfaceCore d) ∨
      ∃ side : Bool, ∃ z : Circle × PositiveTime, actualOpenSurfaceEnd d side z = p := by
  refine Quotient.inductionOn p ?_
  intro a
  cases a with
  | inl q => exact Or.inl ⟨q,rfl⟩
  | inr q =>
    rcases q with ⟨q,t⟩
    by_cases ht : t.val = 0
    · have he : t = endTimeZero := Subtype.ext ht
      subst t
      exact Or.inl ⟨q.val,core_eq_end_zero (SourceBoundary d) q⟩
    · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
      have hq : q.val ∈ range (outerSourceCircle d) ∪ range (innerSourceCircle d) := by
        rw [source_boundary_parametrizations]
        exact q.property
      rcases hq with ⟨z,hz⟩ | ⟨z,hz⟩
      · have hb : outerSourceBoundary d z = q := Subtype.ext hz
        refine Or.inr ⟨true,(z,⟨t.val,htpos⟩),?_⟩
        change endMap (SourceBoundary d) (outerSourceBoundary d z,t) = _
        rw [hb]
        rfl
      · have hb : innerSourceBoundary d z = q := Subtype.ext hz
        refine Or.inr ⟨false,(z,⟨t.val,htpos⟩),?_⟩
        change endMap (SourceBoundary d) (innerSourceBoundary d z,t) = _
        rw [hb]
        rfl

/-- The full open angular interval covers every circle point except
its actual angle-zero seam. -/
theorem circle_fundamental_domain (c : Circle) :
    c = 1 ∨ ∃ t : ℝ, t ∈ Ioo 0 (2 * Real.pi) ∧ Circle.exp t = c := by
  obtain ⟨t,ht,he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ c)
  by_cases hz : t = 0
  · left
    simpa only [hz,Circle.exp_zero] using he.symm
  · right
    by_cases hp : 0 < t
    · exact ⟨t,⟨hp,by linarith [ht.2,Real.pi_pos]⟩,he⟩
    · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      refine ⟨t + 2 * Real.pi,⟨by linarith [ht.1,Real.pi_pos],by linarith⟩,?_⟩
      rw [Circle.exp_add_two_pi]
      exact he

def originalAngularSeam {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    Set (Completion.Surface d) :=
  range (fun t : PositiveTime => actualOpenSurfaceEnd d side (1,t))

/-- Exact compact-source plus both signed full-end coverage, with only
the actual angle-zero seams isolated. -/
theorem original_surface_signed_parameter_cover {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) :
    p ∈ range (surfaceCore d) ∨
      (∃ side : Bool, ∃ z : Model 2, z ∈ endParameterRegion ∧ surfaceEndParam d side z = p) ∨
      (∃ side : Bool, p ∈ originalAngularSeam d side) := by
  rcases original_surface_core_or_end d p with h | ⟨side,c,hc⟩
  · exact Or.inl h
  · rcases circle_fundamental_domain c.1 with h | ⟨t,ht,he⟩
    · right; right
      refine ⟨side,c.2,?_⟩
      have he : c = (1,c.2) := Prod.ext h rfl
      rw [he] at hc
      exact hc
    · right; left
      let z : Model 2 := WithLp.toLp 2 ![t,c.2.val]
      have hz : 0 < z 1 := c.2.property
      have hcoord : originalEndCoordinates (⟨z,hz⟩ : positiveSurfaceParameter) = c := by
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          rfl
      refine ⟨side,z,⟨ht.1,ht.2,c.2.property⟩,?_⟩
      rw [surfaceEndParam_eq_originalEnd (d := d) side ⟨z,hz⟩,hcoord]
      exact hc

theorem original_open_end_injective {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) : Injective (actualOpenSurfaceEnd d side) := by
  cases side
  · exact G.innerOpenSurfaceEnd_openEmbedding.injective
  · exact G.outerOpenSurfaceEnd_openEmbedding.injective

/-- Actual end parameter injectivity on the unchanged open fundamental
angle-time region, separately on each of the two original signed ends. -/
theorem original_signed_parameter_injective {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) : InjOn (surfaceEndParam d side) endParameterRegion := by
  intro z hz w hw h
  have hzpos : 0 < z 1 := hz.2.2
  have hwpos : 0 < w 1 := hw.2.2
  have he : originalEndCoordinates (⟨z,hzpos⟩ : positiveSurfaceParameter) =
      originalEndCoordinates (⟨w,hwpos⟩ : positiveSurfaceParameter) := by
    apply original_open_end_injective G side
    rw [← surfaceEndParam_eq_originalEnd (d := d) side ⟨z,hzpos⟩,
      ← surfaceEndParam_eq_originalEnd (d := d) side ⟨w,hwpos⟩]
    exact h
  have ha : Circle.exp (z 0) = Circle.exp (w 0) := congrArg Prod.fst he
  have ht : z 1 = w 1 := congrArg (fun a : Circle × PositiveTime => a.2.val) he
  have hangle : z 0 = w 0 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi)
    (by linarith) ⟨hz.1.le,hz.2.1⟩ ⟨hw.1.le,hw.2.1⟩ ha
  ext i
  fin_cases i
  · exact hangle
  · exact ht

/-- The compact original source is injective in the actual quotient. -/
theorem original_core_injective {K : Representative} (d : ImmersedDisk K) :
    Injective (surfaceCore d) := originalSurfaceCore_injective

/-- The positive-time pieces have no overlap with the compact source. -/
theorem original_core_positive_end_disjoint {K : Representative} (d : ImmersedDisk K)
    (side : Bool) : Disjoint (range (surfaceCore d)) (range (actualOpenSurfaceEnd d side)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨q,rfl⟩ ⟨z,hz⟩
  have he := congrArg (fun p => actualAttachedTime d (surfaceMap d p)) hz
  rw [actualAttachedTime_openSurfaceEnd,originalSurfaceCore_zero_time] at he
  exact (ne_of_gt z.2.property) he

/-- The two genuine positive ends are disjoint, as their original source
boundary circles are disjoint. This prevents counting an end twice. -/
theorem original_positive_ends_disjoint {K : Representative} (d : ImmersedDisk K) :
    Disjoint (range (actualOpenSurfaceEnd d false)) (range (actualOpenSurfaceEnd d true)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨z,hz⟩ ⟨w,hw⟩
  have he : actualOpenSurfaceEnd d false z = actualOpenSurfaceEnd d true w := hz.trans hw.symm
  have hr := congrArg (originalAttachRetraction (SourceBoundary d)) he
  change innerSourceCircle d z.1 = outerSourceCircle d w.1 at hr
  have ha := congrArg Subtype.val hr
  change innerSource (punctureGeometry d).center (punctureGeometry d).radius z.1 = circlePoint w.1 at ha
  have hinner : circlePoint w.1 ∈
      Metric.sphere (punctureGeometry d).center (punctureGeometry d).radius := by
    rw [← ha]
    exact innerSource_dist (punctureGeometry d).center (punctureGeometry d).radius_pos z.1
  have houter : circlePoint w.1 ∈ Metric.sphere (0 : E2) 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using circlePoint_norm w.1
  exact (Set.disjoint_left.mp (boundary_components_disjoint (punctureGeometry d).source_ball))
    houter hinner

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (paired : P037SameWitness.Paired x d n S hn anchor)

/-- The very same PH05 Q/B retained mask is inside the literal GP03
surface domain. Thus no part of either original finite band is lost. -/
theorem paired_retained_surface (p : Completion.Surface d.disk)
    (hp : surfaceMap d.disk p ∈ P044Retained.retainedAmbient x d n hn S anchor paired) :
    p ∈ originalSurfacePortion x d S.completion := by
  obtain ⟨r,hr,_⟩ := hp
  change surfaceMap d.disk p ∈ capAttachmentOriginalPiece x d S.completion
  rw [← hr]
  exact r.property

#print axioms original_surface_signed_parameter_cover
#print axioms original_signed_parameter_injective
#print axioms original_core_positive_end_disjoint
#print axioms original_positive_ends_disjoint
#print axioms paired_retained_surface
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044OriginalCoverage
