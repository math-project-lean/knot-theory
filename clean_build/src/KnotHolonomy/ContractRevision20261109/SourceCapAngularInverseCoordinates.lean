import KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalDifferential
import KnotHolonomy.ContractRevision20261109.SourceNormedInverseDerivative

/-! Read the actual angular box through an internally supplied local inverse
of the SAME relative normal map. At the axis the normal readout derivative
is the literal positive SOURCE quotient map. No finite-circle degree or
prescribed branch of a root is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularInverseCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNormalComplement SourceActualCapRelativeNormalMap
open SourceActualCapInteriorLocalDiffeomorph SourceCapAngularNormalBox SourceCapAngularNormalDifferential
open SourceNormedInverseDerivative

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capSourceInteriorLocalDiffeo (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    PartialDiffeomorph CapNormalModel 𝓘(ℝ,E4) (CapSurface x×(ℝ×ℝ)) E4 ∞ :=
  (capRelativeNormalMap_interior_isLocalDiffeomorphAt x d p hp).choose

theorem capSourceInteriorLocalDiffeo_zero_source (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (p,0)∈(capSourceInteriorLocalDiffeo x d p hp).source :=
  (capRelativeNormalMap_interior_isLocalDiffeomorphAt x d p hp).choose_spec.1

theorem capSourceInteriorLocalDiffeo_actual (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (q : CapSurface x×(ℝ×ℝ)) (hq : q∈(capSourceInteriorLocalDiffeo x d p hp).source) :
    capRelativeNormalMap x d q.1 q.2=capSourceInteriorLocalDiffeo x d p hp q :=
  (capRelativeNormalMap_interior_isLocalDiffeomorphAt x d p hp).choose_spec.2 hq

theorem capSourceInteriorLocalDiffeo_axis (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capSourceInteriorLocalDiffeo x d p hp (p,0)=(sourceCap x d).map p := by
  rw [←capSourceInteriorLocalDiffeo_actual x d p hp (p,0)
    (capSourceInteriorLocalDiffeo_zero_source x d p hp),capRelativeNormalMap_axis]

theorem capSourceInteriorLocalDiffeo_zero_target (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (sourceCap x d).map p∈(capSourceInteriorLocalDiffeo x d p hp).target := by
  rw [←capSourceInteriorLocalDiffeo_axis x d p hp]
  exact (capSourceInteriorLocalDiffeo x d p hp).map_source
    (capSourceInteriorLocalDiffeo_zero_source x d p hp)

theorem capSourceInteriorLocalDiffeo_inverse_axis (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (capSourceInteriorLocalDiffeo x d p hp).symm ((sourceCap x d).map p)=(p,0) := by
  rw [←capSourceInteriorLocalDiffeo_axis x d p hp]
  exact (capSourceInteriorLocalDiffeo x d p hp).left_inv
    (capSourceInteriorLocalDiffeo_zero_source x d p hp)

theorem capSourceInteriorLocalDiffeo_inverse_smooth (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ContMDiffAt 𝓘(ℝ,E4) CapNormalModel ∞ (capSourceInteriorLocalDiffeo x d p hp).symm
      ((sourceCap x d).map p) :=
  ((capSourceInteriorLocalDiffeo x d p hp).contMDiffOn_invFun _
    (capSourceInteriorLocalDiffeo_zero_target x d p hp)).contMDiffAt
      ((capSourceInteriorLocalDiffeo x d p hp).open_target.mem_nhds
        (capSourceInteriorLocalDiffeo_zero_target x d p hp))

theorem capSourceInteriorLocalDiffeo_inverse_derivative (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) (v : E4) :
    (capRelativeTotalDerivative x d p)
      (mfderiv 𝓘(ℝ,E4) CapNormalModel (capSourceInteriorLocalDiffeo x d p hp).symm
        ((sourceCap x d).map p) v)=v := by
  let e:=capSourceInteriorLocalDiffeo x d p hp
  let y:=(sourceCap x d).map p
  have ht:e.target∈𝓝 y:=e.open_target.mem_nhds (capSourceInteriorLocalDiffeo_zero_target x d p hp)
  have he:(capRelativeNormalFunction x d ∘ e.symm)=ᶠ[𝓝 y] id:=by
    filter_upwards [ht] with z hz
    exact (capSourceInteriorLocalDiffeo_actual x d p hp (e.symm z) (e.map_target hz)).trans
      (e.right_inv hz)
  have hdi:MDifferentiableAt 𝓘(ℝ,E4) CapNormalModel e.symm y:=
    (capSourceInteriorLocalDiffeo_inverse_smooth x d p hp).mdifferentiableAt (by simp)
  have hdf:MDifferentiableAt CapNormalModel 𝓘(ℝ,E4) (capRelativeNormalFunction x d) (e.symm y):=
    (capRelativeNormalMap_smooth x d).mdifferentiableAt (by simp)
  have hchain:=normed_right_inverse_derivative CapNormalModel
    (capRelativeNormalFunction x d) e.symm y hdf hdi he v
  rw [capSourceInteriorLocalDiffeo_inverse_axis x d p hp] at hchain
  have hD:mvfderiv CapNormalModel (capRelativeNormalFunction x d) (p,0)=
      capRelativeTotalDerivative x d p:=by
    apply ContinuousLinearMap.ext
    intro w
    exact capRelativeNormalMap_mvfderiv_zero x d p w
  rw [hD] at hchain
  exact hchain

def capSourceNormalInverse (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) (y : E4) : ℝ×ℝ :=
  ((capSourceInteriorLocalDiffeo x d p hp).symm y).2

theorem capSourceNormalInverse_axis (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capSourceNormalInverse x d p hp ((sourceCap x d).map p)=0 :=
  congrArg Prod.snd (capSourceInteriorLocalDiffeo_inverse_axis x d p hp)

theorem capSourceNormalInverse_hasFDerivAt (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    HasFDerivAt (capSourceNormalInverse x d p hp) (capNormalCoordinates x d p) ((sourceCap x d).map p) := by
  let e:=capSourceInteriorLocalDiffeo x d p hp
  let y:=(sourceCap x d).map p
  have hs:=capSourceInteriorLocalDiffeo_inverse_smooth x d p hp
  have hsm:ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,ℝ×ℝ) ∞ (capSourceNormalInverse x d p hp) y:=hs.snd
  have hd:DifferentiableAt ℝ (capSourceNormalInverse x d p hp) y:=hsm.contDiffAt.differentiableAt (by simp)
  have hsnd:MDifferentiableAt CapNormalModel 𝓘(ℝ,ℝ×ℝ)
      (Prod.snd:CapSurface x×(ℝ×ℝ)→ℝ×ℝ) (e.symm y):=
    (contMDiffAt_snd : ContMDiffAt CapNormalModel 𝓘(ℝ,ℝ×ℝ) ∞
      (Prod.snd:CapSurface x×(ℝ×ℝ)→ℝ×ℝ) (e.symm y)).mdifferentiableAt (by simp)
  have hc:=mfderiv_comp y hsnd (hs.mdifferentiableAt (by simp))
  rw [mfderiv_snd,mfderiv_eq_fderiv] at hc
  have he:fderiv ℝ (capSourceNormalInverse x d p hp) y=capNormalCoordinates x d p:=by
    apply ContinuousLinearMap.ext
    intro v
    have h:=congrArg (capNormalCoordinates x d p)
      (capSourceInteriorLocalDiffeo_inverse_derivative x d p hp v)
    change capNormalCoordinates x d p
      (mvfderiv boundaryModel (sourceCap x d).map p _+
        capRelativeNormalDerivative x d p _)=_ at h
    rw [map_add,capNormalCoordinates_tangent,capRelativeNormalDerivative_quotient,zero_add] at h
    exact (congrArg (fun L:E4→L[ℝ](ℝ×ℝ)=>L v) hc).trans h
  exact he ▸ hd.hasFDerivAt

def capAngularInverseCoordinates (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) (w : ℝ×ℝ) : ℝ×ℝ :=
  capSourceNormalInverse x d p hp (capAngularNormalPoint x d p w)

theorem capAngularInverseCoordinates_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capAngularInverseCoordinates x d p hp 0=0 := by
  rw [capAngularInverseCoordinates,capAngularNormalPoint_axis,capSourceNormalInverse_axis]

theorem capAngularInverseCoordinates_hasFDerivAt (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    HasFDerivAt (capAngularInverseCoordinates x d p hp) (angularQuotientEquiv x d p).toContinuousLinearMap 0 := by
  have hi:HasFDerivAt (capSourceNormalInverse x d p hp) (capNormalCoordinates x d p)
      (capAngularNormalPoint x d p 0):=by
    rw [capAngularNormalPoint_axis]
    exact capSourceNormalInverse_hasFDerivAt x d p hp
  have h:=hi.comp (0:ℝ×ℝ) (angularNormalPoint_hasFDerivAt x d p)
  rw [angularNormalDerivative_quotient_equiv] at h
  exact h

#print axioms capSourceNormalInverse_hasFDerivAt
#print axioms capAngularInverseCoordinates_hasFDerivAt
end KnotHolonomy.ContractRevision20261109.SourceCapAngularInverseCoordinates
