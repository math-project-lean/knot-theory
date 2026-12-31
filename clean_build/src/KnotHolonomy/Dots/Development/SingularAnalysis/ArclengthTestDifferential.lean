import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthCompactTest
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourcePrincipalSplit

/-! Exact actual principal-test transport through the true arclength chart,
with genuine derivatives and compact source extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry SU2HilbertTrace SU2OneForm SpatialHessian

/-- The same positive-divergence/cyclic-curl rows are the sum of the existing
physical Clifford maps in the ordered Spatial basis. -/
theorem cartesianRowVector_eq_sum_clifford (d : Fin 3 → RealForm) :
    cartesianRowVector (fun i j => d i j) =
      ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i) (d i) := by
  ext j
  fin_cases j <;> simp [cartesianRowVector,Fin.sum_univ_three,cliffordVector,
    EuclideanSpace.basisFun_apply] <;> module

/-- Genuine full-source differentiability identifies the four-component
principal derivative with the unchanged Clifford row expression. -/
theorem regularSourcePrincipal_sum (K : Representative) (F : Source → RealForm) (x : Source)
    (hF : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) F x) :
    regularSourceRows K 0 F x = ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (mvfderiv sourceModel F x (tubeCartesianSourceFrame K x i)) := by
  rw [regularSourceRows_zeroConnection]
  have hd (i : Fin 3) (j : Fin 4) :
      mvfderiv sourceModel (fun y => F y j) x (tubeCartesianSourceFrame K x i) =
      (mvfderiv sourceModel F x (tubeCartesianSourceFrame K x i)) j :=
    congrArg (fun L => L (tubeCartesianSourceFrame K x i))
      (clm_mvfderiv_comp sourceModel (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j) hF)
  simp_rw [hd]
  exact cartesianRowVector_eq_sum_clifford _

/-- The actual zero-extended test agrees with its ordinary Spatial original
on an open target neighborhood, so its genuine derivative also agrees. -/
theorem regularArclengthTest_fderiv (K : Representative) (c : Circle)
    (phi : Spatial → RealForm) (v : Spatial) (hv : v ∈ (tubeArclengthSpatialChart K c).target) :
    fderiv ℝ (regularArclengthTest K c phi ∘ (tubeArclengthSpatialChart K c).symm) v =
      fderiv ℝ phi v := by
  have he : (regularArclengthTest K c phi ∘ (tubeArclengthSpatialChart K c).symm) =ᶠ[𝓝 v] phi := by
    filter_upwards [(tubeArclengthSpatialChart K c).open_target.mem_nhds hv] with w hw
    exact regularArclengthTest_symm K c phi w hw
  exact he.fderiv_eq

/-- The actual native principal output is precisely the unchanged ordinary
Cartesian Clifford expression on the chart target, including its normal axis. -/
theorem regularArclengthTest_principal (K : Representative) (c : Circle)
    (phi : Spatial → RealForm) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target)
    (v : Spatial) (hv : v ∈ (tubeArclengthSpatialChart K c).target) :
    regularSourceRows K 0 (regularArclengthTest K c phi) ((tubeArclengthSpatialChart K c).symm v) =
      ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  have hF := (regularArclengthTest_contMDiff K c phi hphi hc ht).mdifferentiable (by simp)
    ((tubeArclengthSpatialChart K c).symm v)
  rw [regularSourcePrincipal_sum K _ _ hF]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [EuclideanSpace.basisFun_apply,← tubeArclengthSpatialChart_fderiv K c _ v hF i,
    regularArclengthTest_fderiv K c phi v hv]

/-- The compact test image lies in the genuine longitude arc. -/
theorem regularArclengthTest_tsupport_source (K : Representative) (c : Circle)
    (phi : Spatial → RealForm) (hc : HasCompactSupport phi)
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    tsupport (regularArclengthTest K c phi) ⊆ (tubeArclengthSpatialChart K c).source := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := regularArclengthTest_tsupport K c phi hc ht hx
  exact (tubeArclengthSpatialChart K c).mapsTo_symm (ht hv)

/-- A compact Spatial test inside the actual coordinate cylinder meets exactly
the source radius condition required by the native maximal weak theorem. -/
theorem regularArclengthTest_tsupport_radius (K : Representative) (c : Circle) (R : ℝ)
    (phi : Spatial → RealForm) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ tubeArclengthSpatialRegion K c R) :
    tsupport (regularArclengthTest K c phi) ⊆ {x : Source | ‖x.2‖ < R} := by
  have ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target := by
    intro v hv
    rw [tubeArclengthSpatialChart_target]
    exact (hs hv).1
  intro x hx
  obtain ⟨v,hv,rfl⟩ := regularArclengthTest_tsupport K c phi hc ht hx
  have hb := (hs hv).2
  change ‖((tubeArclengthSpatialChart K c).symm v).2‖ < R
  rw [tubeArclengthSpatialChart_symm_apply]
  simpa only [Metric.mem_ball,dist_zero_right,arclengthSpatialCoordinates_symm_apply] using hb

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
