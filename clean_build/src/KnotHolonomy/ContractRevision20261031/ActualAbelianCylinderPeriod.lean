import KnotHolonomy.ContractRevision20261031.FixedClosedCylinderPeriod
import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection

/-!
Only the cylinder pullback needed by the actual normal/end map. The
ORIGINAL boundary smoothness and Abelian flatness supply scalar smoothness
and closedness. Equality of the actual angular endpoint maps gives the
radial-coefficient endpoint equality by differentiating that SAME germ.
The radius-period equality then uses the existing rectangle theorem.
The actual normal/end map is supplied by the next concrete consumer;
no flat connection or period hypothesis is added to the original Raw.
SOURCE_ONLY until matching native/axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianCylinderPeriod
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature
open ActualAbelianBoundaryScalarConnection FixedClosedCylinderPeriod

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (side : Bool)

abbrev Boundary := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)

def boundaryCylinderScalarForm (f : Plane → Boundary (K := K) side) (z : Plane) : Plane →L[ℝ] ℝ :=
  matrixDiagonalImag.comp (coordinatePullback (𝓡 3) (S.boundary side).val f z)

theorem actualCoordinatePullback_contDiffOn
    (f : Plane → Boundary (K := K) side) (U : Set Plane) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f U) :
    ContDiffOn ℝ ∞ (coordinatePullback (𝓡 3) (S.boundary side).val f) U := by
  apply contDiffOn_clm_apply.mpr
  intro w
  let V : Plane → TangentBundle 𝓘(ℝ,Plane) Plane :=
    fun z => ⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w⟩
  have hV : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Plane).tangent ∞ V := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    change ContDiff ℝ ∞ (fun _ : Plane => w)
    exact contDiff_const
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hc := ht.comp hV.contMDiffOn (fun z hz => hz)
  have hh := (S.boundary side).property.2.comp_contMDiffOn hc
  apply hh.contDiffOn.congr
  intro z hz
  change (S.boundary side).val (f z)
      (mfderiv 𝓘(ℝ,Plane) (𝓡 3) f z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) =
    (S.boundary side).val (f z)
      (mfderivWithin 𝓘(ℝ,Plane) (𝓡 3) f U z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w))
  rw [mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn z hz)
    ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))]

theorem boundaryCylinderScalarForm_contDiffOn
    (f : Plane → Boundary (K := K) side) (U : Set Plane) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f U) :
    ContDiffOn ℝ ∞ (boundaryCylinderScalarForm S side f) U := by
  let L : (Plane →L[ℝ] Matrix2) →L[ℝ] (Plane →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ Plane Matrix2 ℝ matrixDiagonalImag
  exact L.contDiff.comp_contDiffOn (actualCoordinatePullback_contDiffOn S side f U hU hf)

/-- Closedness follows from the original actual curvature-zero supplier
and pointwise diagonal commutativity. No pullback PDE is an input. -/
theorem boundaryCylinderScalarForm_closed (hAb : AbelianBoundary S)
    (f : Plane → Boundary (K := K) side) (U : Set Plane) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f U)
    (z : Plane) (hz : z ∈ U) (v w : Plane) :
    fderiv ℝ (boundaryCylinderScalarForm S side f) z v w =
      fderiv ℝ (boundaryCylinderScalarForm S side f) z w v := by
  let B := coordinatePullback (𝓡 3) (S.boundary side).val f
  have hB : DifferentiableAt ℝ B z :=
    ((actualCoordinatePullback_contDiffOn S side f U hU hf).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdiag (a : Plane) : ∃ t : ℝ, B z a=t • H :=
    (hAb side).2 (f z)
      (mfderiv 𝓘(ℝ,Plane) (𝓡 3) f z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm a))
  obtain ⟨tv,hv⟩ := hdiag v
  obtain ⟨tw,hw⟩ := hdiag w
  have hcomm : B z v*B z w-B z w*B z v=0 := by
    rw [hv,hw]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm tv tw,sub_self]
  have hcurv := originalFlatBoundary_coordinatePullback_curvature
    (S.boundary side) (hAb side).1 f U hU hf z hz v w
  change fderiv ℝ B z v w-fderiv ℝ B z w v+(B z v*B z w-B z w*B z v)=0 at hcurv
  rw [hcomm,add_zero] at hcurv
  let L : (Plane →L[ℝ] Matrix2) →L[ℝ] (Plane →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ Plane Matrix2 ℝ matrixDiagonalImag
  have hd := (L.hasFDerivAt.comp z hB.hasFDerivAt).fderiv
  have hv' := congrArg (fun T : Plane →L[ℝ] (Plane →L[ℝ] ℝ) => T v w) hd
  have hw' := congrArg (fun T : Plane →L[ℝ] (Plane →L[ℝ] ℝ) => T w v) hd
  change fderiv ℝ (boundaryCylinderScalarForm S side f) z v w =
    matrixDiagonalImag (fderiv ℝ B z v w) at hv'
  change fderiv ℝ (boundaryCylinderScalarForm S side f) z w v =
    matrixDiagonalImag (fderiv ℝ B z w v) at hw'
  rw [hv',hw',sub_eq_zero.mp hcurv]

/-- Differentiate the actual endpoint-map germ only in the radial
variable. The angular period does not impose a separate derivative law. -/
theorem boundaryCylinderScalarForm_radial_periodic
    (f : Plane → Boundary (K := K) side) (R L : ℝ)
    (hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f (cylinderStrip R))
    (hperiodic : ∀ r : ℝ, 0<r → r<R → f (r,L)=f (r,0))
    (r : ℝ) (hr : 0<r) (hrR : r<R) :
    boundaryCylinderScalarForm S side f (r,L) (1,0)=
      boundaryCylinderScalarForm S side f (r,0) (1,0) := by
  have he : (fun x : ℝ => f (x,L)) =ᶠ[𝓝 r] (fun x : ℝ => f (x,0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hr,hrR⟩] with x hx
    exact hperiodic x hx.1 hx.2
  have hm := coordinatePullback_congr_of_eventuallyEq (𝓡 3) (S.boundary side).val he
  have hh := congrArg (fun T : ℝ →L[ℝ] Matrix2 => matrixDiagonalImag (T 1)) hm
  have hread (theta : ℝ) :
      matrixDiagonalImag (coordinatePullback (𝓡 3) (S.boundary side).val
        (fun x : ℝ => f (x,theta)) r 1) =
      boundaryCylinderScalarForm S side f (r,theta) (1,0) := by
    have hphi : HasFDerivAt (fun x : ℝ => (x,theta))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) r :=
      (hasFDerivAt_id r).prodMk (hasFDerivAt_const theta r)
    have hfp := (hf.contMDiffAt
      ((cylinderStrip_isOpen R).mem_nhds
        (show (r,theta) ∈ cylinderStrip R from ⟨hr,hrR⟩))).mdifferentiableAt (by simp)
    have hc := coordinatePullback_comp (𝓡 3) (S.boundary side).val f
      (fun x : ℝ => (x,theta)) r hfp hphi.differentiableAt
    calc
      _ = matrixDiagonalImag ((pullbackForm (fun x : ℝ => (x,theta))
          (coordinatePullback (𝓡 3) (S.boundary side).val f) r) 1) :=
        congrArg (fun T : ℝ →L[ℝ] Matrix2 => matrixDiagonalImag (T 1)) hc
      _ = _ := by
        rw [pullbackForm_apply,hphi.fderiv]
        rfl
  exact (hread L).symm.trans (hh.trans (hread 0))

/-- The actual flat boundary is used here; cylinder closedness and the
radial seam identity are both internally derived. -/
theorem actualBoundaryCylinder_period_eq (hAb : AbelianBoundary S)
    (f : Plane → Boundary (K := K) side) (R L : ℝ) (hL : 0≤L)
    (hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f (cylinderStrip R))
    (hperiodic : ∀ r : ℝ, 0<r → r<R → f (r,L)=f (r,0))
    (a b : ℝ) (ha : 0<a) (haR : a<R) (hb : 0<b) (hbR : b<R) :
    (∫ t in (0 : ℝ)..L, boundaryCylinderScalarForm S side f (a,t) (0,1)) =
      ∫ t in (0 : ℝ)..L, boundaryCylinderScalarForm S side f (b,t) (0,1) := by
  exact closedCylinder_period_eq (boundaryCylinderScalarForm S side f) R L hL
    (boundaryCylinderScalarForm_contDiffOn S side f _ (cylinderStrip_isOpen R) hf)
    (fun z hz => boundaryCylinderScalarForm_closed S side hAb f _
      (cylinderStrip_isOpen R) hf z hz (1,0) (0,1))
    (boundaryCylinderScalarForm_radial_periodic S side f R L hf hperiodic)
    a b ha haR hb hbR

#print axioms actualCoordinatePullback_contDiffOn
#print axioms boundaryCylinderScalarForm_contDiffOn
#print axioms boundaryCylinderScalarForm_closed
#print axioms boundaryCylinderScalarForm_radial_periodic
#print axioms actualBoundaryCylinder_period_eq
end KnotHolonomy.ContractRevision20261031.ActualAbelianCylinderPeriod
end
