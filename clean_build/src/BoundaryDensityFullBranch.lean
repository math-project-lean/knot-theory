import BoundaryDensityProjectionMeasure

/-! The original full metric on one actual sheet. The Jacobian is the
existing original metric pullback, with no new density hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def fullDensity (K : Representative) (s : Circle) (x : E3) : ℝ :=
  Real.sqrt (Matrix.det (fun i j => BoundaryFullChartMetric.tensor K s x
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))

theorem fullDensity_continuousOn (K : Representative) (s : Circle) :
    ContinuousOn (fullDensity K s) (fullChart s).target := by
  have hg : ContinuousOn (fun x => (fun i j => BoundaryFullChartMetric.tensor K s x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))
      (fullChart s).target := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (((BoundaryFullChartMetric.tensor_smooth K s).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ i))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ j))).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hg)

theorem fullRegular_Gram_jacobian (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (p : Complement K) (x : E3)
    (hx : x ∈ (fullRegularArrow K n hn s p).domain)
    (hi : BoundaryMetricCovariance.InnerAt K (.inl s) x) :
    fullDensity K s x = |((arrowDerivative (fullRegularArrow K n hn s p) x).toContinuousLinearMap).det| *
      regularDensity K (n : ℝ) p ((fullRegularArrow K n hn s p).toFun x) := by
  let a := fullRegularArrow K n hn s p
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hm : (fun i j => BoundaryFullChartMetric.tensor K s x (b i) (b j)) =
      (fun i j => BoundaryOriginalMetric.tensor K (n : ℝ) p (a.toFun x)
        (arrowDerivative a x (b i)) (arrowDerivative a x (b j))) := by
    funext i j
    exact (BoundaryMetricCovariance.toRegular_metric K n hn (.inl s) p x hx hi (b i) (b j)).symm
  unfold fullDensity
  rw [hm]
  exact continuous_gram_pullback_density b.toBasis
    (BoundaryOriginalMetric.tensor K (n : ℝ) p (a.toFun x))
    (arrowDerivative a x).toContinuousLinearMap

def branchRegular (K : Representative) (p : Complement K)
    (l : OpenPartialHomeomorph E3 S3) : OpenPartialHomeomorph E3 E3 :=
  l.trans (regularProjectionPartial K p).toOpenPartialHomeomorph.symm

theorem branchRegular_source (K : Representative) (p : Complement K)
    (l : OpenPartialHomeomorph E3 S3)
    (hTarget : l.target ⊆ (regularProjectionPartial K p).target) :
    (branchRegular K p l).source = l.source := by
  ext x
  change (x ∈ l.source ∧ l x ∈ (regularProjectionPartial K p).target) ↔ x ∈ l.source
  exact ⟨And.left, fun hx => ⟨hx,hTarget (l.map_source hx)⟩⟩

theorem branchRegular_target (K : Representative) (p : Complement K)
    (l : OpenPartialHomeomorph E3 S3)
    (hTarget : l.target ⊆ (regularProjectionPartial K p).target) :
    (branchRegular K p l).target = (regularProjectionPartial K p).symm '' l.target := by
  rw [← (branchRegular K p l).image_source_eq_target, branchRegular_source K p l hTarget]
  change ((regularProjectionPartial K p).symm ∘ l) '' l.source = _
  rw [Set.image_comp,l.image_source_eq_target]

theorem fullBranch_coordinates_map
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (s : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (l : OpenPartialHomeomorph E3 S3)
    (he : EqOn l (fullProjection (ASDGeometry.endKnot (K := K) side) n s) l.source)
    (hSource : l.source ⊆ nativeDomain S hS side s)
    (hAway : ∀ x ∈ l.source, (splitModel x).2 ≠ 0)
    (hTarget : l.target ⊆ (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target) :
    Measure.map (branchRegular _ p l)
      ((volume.withDensity (fun x => ENNReal.ofReal (fullDensity (ASDGeometry.endKnot (K := K) side) s x))).restrict l.source) =
      (volume.withDensity (fun x => ENNReal.ofReal (regularDensity (ASDGeometry.endKnot (K := K) side) (n : ℝ) p x))).restrict
        (branchRegular _ p l).target := by
  let K' := ASDGeometry.endKnot (K := K) side
  let a := fullRegularArrow K' n hS.metric.1.ne' s p
  let c := branchRegular K' p l
  have hxA (x : E3) (hx : x ∈ l.source) : x ∈ a.domain := by
    exact ⟨⟨nativeDomain_subset S hS side s (hSource hx), hAway x hx⟩,
      by
        change fullProjection (ASDGeometry.endKnot (K := K) side) n s x ∈
          (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target
        rw [← he hx]
        exact hTarget (l.map_source hx)⟩
  have heq : EqOn c a.toFun l.source := by
    intro x hx
    change (regularProjectionPartial K' p).symm (l x) =
      (regularProjectionPartial K' p).symm (fullProjection K' n s x)
    rw [he hx]
  have hderiv (x : E3) (hx : x ∈ l.source) :
      HasFDerivWithinAt c (arrowDerivative a x).toContinuousLinearMap l.source x := by
    have hd := (a.localDiffeomorph x (hxA x hx)).contMDiffAt.contDiffAt.differentiableAt (by simp)
    have ha := arrowDerivative_eq a x (hxA x hx)
    rw [fderivWithin_of_isOpen a.domain_open (hxA x hx)] at ha
    rw [ha]
    exact hd.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy => heq hy) (heq hx)
  have hJac (x : E3) (hx : x ∈ l.source) :
      fullDensity K' s x = |((arrowDerivative a x).toContinuousLinearMap).det| *
        regularDensity K' (n : ℝ) p (c x) := by
    rw [heq hx]
    exact fullRegular_Gram_jacobian K' n hS.metric.1.ne' s p x (hxA x hx)
      (nativeDomain_inner S hS side s (hSource hx)).le
  have hcs : c.source = l.source := branchRegular_source K' p l hTarget
  have hct : c.target ⊆ (regularChart K' p).target := by
    intro y hy
    rw [branchRegular_target K' p l hTarget] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    have hp := (regularProjectionPartial K' p).map_target (hTarget hz)
    rwa [regularProjectionPartial_source] at hp
  have hi : InjOn c l.source := by rw [← hcs]; exact c.injOn
  have hmap := density_map_of_jacobian l.source l.open_source.measurableSet c
    (fun x => (arrowDerivative a x).toContinuousLinearMap) hderiv hi
    (fullDensity K' s) (regularDensity K' (n : ℝ) p)
    (((fullDensity_continuousOn K' s).mono (fun x hx =>
      (nativeDomain_subset S hS side s (hSource hx)).1)).aemeasurable l.open_source.measurableSet)
    (by
      rw [← hcs, c.image_source_eq_target]
      exact ((regularDensity_continuousOn K' (n : ℝ) p).mono hct).aemeasurable c.open_target.measurableSet)
    hJac
  rw [← hcs,c.image_source_eq_target] at hmap
  rw [hcs] at hmap
  exact hmap

#print axioms fullRegular_Gram_jacobian
#print axioms fullBranch_coordinates_map
end P038.BoundaryDensity
