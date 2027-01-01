import KnotHolonomy.ContractRevision20261109.SourceSphereEquatorGeometry001
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The actual south-pole stereographic chart on the SAME sphere as the
original membrane. Its ordered plane is (e1,e2), with north=e0. The positive
factor 1/2 makes its equator exactly the literal complex unit circle. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module
open scoped InnerProductSpace Topology
namespace KnotHolonomy.ContractRevision20261109.SourceSpherePositiveChart001
open SourceSphereHemisphereCover001 SourceSphereEquatorGeometry001

abbrev NorthChartPlane : Submodule ℝ SphereVector :=
  (ℝ ∙ (TauCeti.Sphere2.south : SphereVector))ᗮ

theorem southVector_eq_neg_basis : (TauCeti.Sphere2.south : SphereVector)=
    -(EuclideanSpace.basisFun (Fin 3) ℝ 0) := by
  ext i
  fin_cases i <;> simp [TauCeti.Sphere2.south,EuclideanSpace.basisFun_apply]

theorem northChartPlane_mem (x:SphereVector) : x∈NorthChartPlane ↔ x 0=0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,southVector_eq_neg_basis,
    inner_neg_left,EuclideanSpace.basisFun_inner,neg_eq_zero]

def northChartVector (i:Fin 2) : NorthChartPlane :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ i.succ,
    (northChartPlane_mem _).mpr (by fin_cases i <;> simp [EuclideanSpace.basisFun_apply])⟩

theorem northChartVector_orthonormal : Orthonormal ℝ northChartVector := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.succ)
    (EuclideanSpace.basisFun (Fin 3) ℝ j.succ)=if i=j then 1 else 0
  rw [EuclideanSpace.basisFun_inner]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

theorem northChartVector_decomposition (x:NorthChartPlane) :
    x=(x:SphereVector) 1 • northChartVector 0 + (x:SphereVector) 2 • northChartVector 1 := by
  have hx:=(northChartPlane_mem (x:SphereVector)).mp x.property
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [northChartVector,EuclideanSpace.basisFun_apply,hx]

theorem northChartVector_spans : ⊤≤Submodule.span ℝ (range northChartVector) := by
  intro x _
  rw [northChartVector_decomposition x]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))

def northChartBasis : OrthonormalBasis (Fin 2) ℝ NorthChartPlane :=
  OrthonormalBasis.mk northChartVector_orthonormal northChartVector_spans

@[simp] theorem northChartBasis_apply (i:Fin 2) : northChartBasis i=northChartVector i :=
  congrFun (OrthonormalBasis.coe_mk northChartVector_orthonormal northChartVector_spans) i

def complexNorthChartPlane : ℂ≃ₗᵢ[ℝ]NorthChartPlane :=
  Complex.isometryOfOrthonormal northChartBasis

theorem complexNorthChartPlane_coordinates (z:ℂ) (i:Fin 3) :
    (complexNorthChartPlane z : SphereVector) i=![0,z.re,z.im] i := by
  rw [complexNorthChartPlane,Complex.isometryOfOrthonormal_apply,
    northChartBasis_apply,northChartBasis_apply]
  fin_cases i <;> simp [northChartVector,EuclideanSpace.basisFun_apply]

theorem complexNorthChartPlane_circle (z:Circle) :
    (complexNorthChartPlane (z:ℂ) : SphereVector)=circleVector z := by
  ext i
  exact complexNorthChartPlane_coordinates (z:ℂ) i

def northStereoHomeomorph : sphereNorthOpen ≃ₜ NorthChartPlane :=
  (stereographic (norm_eq_of_mem_sphere TauCeti.Sphere2.south)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)

theorem northStereoHomeomorph_circle (z:Circle) :
    northStereoHomeomorph (sphereEquatorNorthInclusion (equatorCircleInclusion z))=
      (2:ℝ) • complexNorthChartPlane (z:ℂ) := by
  change stereoToFun (TauCeti.Sphere2.south:SphereVector) (circleVector z)=_
  rw [←complexNorthChartPlane_circle,stereoToFun_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hi:inner ℝ (TauCeti.Sphere2.south:SphereVector)
      (complexNorthChartPlane (z:ℂ):SphereVector)=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (complexNorthChartPlane (z:ℂ)).property
  simp only [innerSL_apply_apply,hi,sub_zero,div_one]

def complexHalfHomeomorph : ℂ≃ₜℂ where
  toFun z:=(1/2:ℝ) • z
  invFun z:=(2:ℝ) • z
  left_inv z:=by simp [smul_smul]
  right_inv z:=by simp [smul_smul]
  continuous_toFun:=(continuous_const : Continuous (fun _:ℂ=>(1/2:ℝ))).smul continuous_id
  continuous_invFun:=(continuous_const : Continuous (fun _:ℂ=>(2:ℝ))).smul continuous_id

def northPositiveChart : sphereNorthOpen ≃ₜℂ :=
  (northStereoHomeomorph.trans complexNorthChartPlane.symm.toHomeomorph).trans complexHalfHomeomorph

theorem northPositiveChart_circle (z:Circle) :
    northPositiveChart (sphereEquatorNorthInclusion (equatorCircleInclusion z))=(z:ℂ) := by
  change (1/2:ℝ) • complexNorthChartPlane.symm
    (northStereoHomeomorph (sphereEquatorNorthInclusion (equatorCircleInclusion z)))=(z:ℂ)
  rw [northStereoHomeomorph_circle,map_smul,LinearIsometryEquiv.symm_apply_apply,smul_smul]
  norm_num

theorem northPositiveChart_north : northPositiveChart sphereNorthOpenPole=0 := by
  have hn:TauCeti.Sphere2.north= -TauCeti.Sphere2.south := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [TauCeti.Sphere2.north,TauCeti.Sphere2.south]
  have hs:northStereoHomeomorph sphereNorthOpenPole=0 := by
    change stereographic (norm_eq_of_mem_sphere TauCeti.Sphere2.south) TauCeti.Sphere2.north=0
    rw [hn,stereographic_apply_neg]
  change (1/2:ℝ) • complexNorthChartPlane.symm (northStereoHomeomorph sphereNorthOpenPole)=0
  rw [hs,map_zero,smul_zero]

#print axioms northPositiveChart_circle
#print axioms northPositiveChart_north
end KnotHolonomy.ContractRevision20261109.SourceSpherePositiveChart001
