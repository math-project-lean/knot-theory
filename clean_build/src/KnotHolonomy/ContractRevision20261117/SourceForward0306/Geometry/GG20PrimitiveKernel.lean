import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20TorusSplit
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open DifferentialGeometry.Topology

theorem actual_circle_positive_spans (x : H1 Circle) :
    x = circleH1CoordinatesZ x • positiveCircleClass := by
  apply circleH1CoordinatesZ.injective
  have h := map_zsmul circleH1CoordinatesZ.toAddEquiv.toAddMonoidHom (circleH1CoordinatesZ x) positiveCircleClass
  have hp : circleH1CoordinatesZ.toAddEquiv.toAddMonoidHom positiveCircleClass=1 := circleH1CoordinatesZ_positive
  have hh := congrArg (fun n : ℤ => circleH1CoordinatesZ x • n) hp
  have hs : circleH1CoordinatesZ x • (1:ℤ)=circleH1CoordinatesZ x := by simp
  exact (h.trans (hh.trans hs)).symm

theorem actual_kernel_fst_zero (K : Representative) (anchor : Circle) (D : GG19Data K anchor)
    (x : actualTorusTubeKernel K) : integralSingularHomologyMap 1 torusFst x.val=0 := by
  have h := actual_torus_tube_H1_map K anchor D.geometry
  have hx := congrArg (fun L => L x.val) h
  change (tubeH1EquivCircle K anchor D.geometry)
    (integralSingularHomologyMap 1 (overlapToTube K)
      (integralSingularHomologyMap 1 (torusInOverlap K) x.val)) =
    integralSingularHomologyMap 1 torusFst x.val at hx
  have hz : torusTubeMap K x.val=0 := x.property
  unfold torusTubeMap at hz
  rw [integralSingularHomologyMap_comp] at hz
  change integralSingularHomologyMap 1 (overlapToTube K)
    (integralSingularHomologyMap 1 (torusInOverlap K) x.val)=0 at hz
  exact hx.symm.trans (by rw [hz,map_zero])

theorem actual_kernel_positive_meridian_spans (K : Representative) (anchor : Circle) (D : GG19Data K anchor)
    (x : actualTorusTubeKernel K) :
    x.val = meridianIntegerCoordinate x.val • actualPositiveMeridianTorusClass anchor := by
  have h := actual_torus_H1_split anchor x.val
  rw [actual_kernel_fst_zero K anchor D x,map_zero,zero_add] at h
  have hc := congrArg (integralSingularHomologyMap 1 (meridianCircle anchor))
    (actual_circle_positive_spans (integralSingularHomologyMap 1 torusSnd x.val))
  have hm := map_zsmul (integralSingularHomologyMap 1 (meridianCircle anchor)).toAddMonoidHom
    (circleH1CoordinatesZ (integralSingularHomologyMap 1 torusSnd x.val)) positiveCircleClass
  exact h.trans (hc.trans hm)

def actualKernelInteger (K : Representative) : actualTorusTubeKernel K →+ ℤ where
  toFun x := meridianIntegerCoordinate x.val
  map_zero' := map_zero _
  map_add' x y := meridianIntegerCoordinate.map_add x.val y.val

theorem actualKernelInteger_bijective (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    Function.Bijective (actualKernelInteger K) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    rw [actual_kernel_positive_meridian_spans K anchor D x,
      actual_kernel_positive_meridian_spans K anchor D y]
    exact congrArg (fun n : ℤ => n • actualPositiveMeridianTorusClass anchor) hxy
  · intro n
    let mu : actualTorusTubeKernel K := ⟨actualPositiveMeridianTorusClass anchor,
      actualPositiveMeridian_in_kernel K anchor D⟩
    refine ⟨n • mu,?_⟩
    have hmu : actualKernelInteger K mu=1 := original_positive_meridian_coordinate anchor
    have h := map_zsmul (actualKernelInteger K) n mu
    rw [hmu] at h
    simpa using h

def actualKernelIntegerEquiv (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    actualTorusTubeKernel K ≃+ ℤ := AddEquiv.ofBijective (actualKernelInteger K)
      (actualKernelInteger_bijective K anchor D)

/-- Actual original exterior integer coordinate. No rank or primitive class is
assumed: the actual MV kernel and actual torus positive basis produce it. -/
def originalExteriorIntegerEquiv (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    H1 (ExteriorOpen K) ≃+ ℤ :=
  (originalExteriorAsActualTorusKernel K anchor D).toAddEquiv.trans (actualKernelIntegerEquiv K anchor D)

def originalExteriorPositiveMeridianClass (K : Representative) (anchor : Circle) : H1 (ExteriorOpen K) :=
  torusExteriorMap K (actualPositiveMeridianTorusClass anchor)

theorem originalExteriorInteger_positive_meridian (K : Representative) (anchor : Circle) (D : GG19Data K anchor) :
    originalExteriorIntegerEquiv K anchor D (originalExteriorPositiveMeridianClass K anchor)=1 := by
  let mu : actualTorusTubeKernel K := ⟨actualPositiveMeridianTorusClass anchor,
      actualPositiveMeridian_in_kernel K anchor D⟩
  have h : originalExteriorAsActualTorusKernel K anchor D
      (originalExteriorPositiveMeridianClass K anchor)=mu := by
    apply (originalExteriorAsActualTorusKernel K anchor D).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    rfl
  change actualKernelIntegerEquiv K anchor D
    (originalExteriorAsActualTorusKernel K anchor D (originalExteriorPositiveMeridianClass K anchor))=1
  rw [h]
  exact original_positive_meridian_coordinate anchor

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actual_kernel_positive_meridian_spans
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalExteriorIntegerEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalExteriorInteger_positive_meridian
