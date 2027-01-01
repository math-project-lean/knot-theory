import KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveNormalCoordinates

/-!
The actual positive metric-normal coordinates are compared with the ORIGINAL
complex coordinate of the native knot tube. The resulting transition is
literal multiplication by one smooth unit complex scalar on the common
collar. Its winding is retained; no global n-th root is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeUnitaryTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapNativeBoundaryGerm SourceActualCapRelativeNormalMetric SourceActualCapNormalOrthonormalFrame
open SourceActualCapNativeNormalFrame SourceActualCapNativeNormalOrientation SourceActualCapPositiveNormalCoordinates

/-- This is the original normalComplexCLM, not a separately chosen complex
coordinate on the same underlying real plane. -/
theorem originalNormalComplex_coordinates (v : NormalE2) :
    normalComplexCLM v=(v 0 : ℂ)+(v 1 : ℂ)*Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capNativePositive_coordinates (q : CapNativeClosedCollar x d) :
    (capNativePositiveSecond x d q) 0=-(capNativeFrameFirst x d q) 1 ∧
      (capNativePositiveSecond x d q) 1=(capNativeFrameFirst x d q) 0 := by
  have hn := capNativeFrameFirst_inner x d q
  have ho := capNativePositive_orthogonal x d q
  have hd := capNativePositive_det x d q
  rw [nativeNormal_inner] at hn ho
  constructor
  · calc
      (capNativePositiveSecond x d q) 0=
          ((capNativeFrameFirst x d q) 0*(capNativeFrameFirst x d q) 0+
            (capNativeFrameFirst x d q) 1*(capNativeFrameFirst x d q) 1)*
            (capNativePositiveSecond x d q) 0 := by rw [hn];ring
      _=(capNativeFrameFirst x d q) 0*
          ((capNativeFrameFirst x d q) 0*(capNativePositiveSecond x d q) 0+
            (capNativeFrameFirst x d q) 1*(capNativePositiveSecond x d q) 1)-
          (capNativeFrameFirst x d q) 1*
          ((capNativeFrameFirst x d q) 0*(capNativePositiveSecond x d q) 1-
            (capNativeFrameFirst x d q) 1*(capNativePositiveSecond x d q) 0) := by ring
      _=-(capNativeFrameFirst x d q) 1 := by rw [ho,hd];ring
  · calc
      (capNativePositiveSecond x d q) 1=
          ((capNativeFrameFirst x d q) 0*(capNativeFrameFirst x d q) 0+
            (capNativeFrameFirst x d q) 1*(capNativeFrameFirst x d q) 1)*
            (capNativePositiveSecond x d q) 1 := by rw [hn];ring
      _=(capNativeFrameFirst x d q) 1*
          ((capNativeFrameFirst x d q) 0*(capNativePositiveSecond x d q) 0+
            (capNativeFrameFirst x d q) 1*(capNativePositiveSecond x d q) 1)+
          (capNativeFrameFirst x d q) 0*
          ((capNativeFrameFirst x d q) 0*(capNativePositiveSecond x d q) 1-
            (capNativeFrameFirst x d q) 1*(capNativePositiveSecond x d q) 0) := by ring
      _=(capNativeFrameFirst x d q) 0 := by rw [ho,hd];ring

def capNativeUnitaryScalarFull (q : CapCollarSource x d) : ℂ :=
  normalComplexCLM (capNativeBoundaryFirst x d q)

def capNativeUnitaryScalar (q : CapNativeClosedCollar x d) : ℂ :=
  normalComplexCLM (capNativeFrameFirst x d q)

theorem capNativeUnitaryScalarFull_smooth :
    ContMDiff CapCollarModel 𝓘(ℝ,ℂ) ∞ (capNativeUnitaryScalarFull x d) :=
  normalComplexCLM.contDiff.contMDiff.comp (capNativeBoundaryFirst_smooth x d)

theorem capNativeUnitaryScalar_continuous : Continuous (capNativeUnitaryScalar x d) :=
  normalComplexCLM.continuous.comp (capNativeFrameFirst_continuous x d)

theorem capNativeUnitaryScalar_norm (q : CapNativeClosedCollar x d) :
    ‖capNativeUnitaryScalar x d q‖=1 := by
  have h := capNativeFrameFirst_inner x d q
  rw [real_inner_self_eq_norm_sq] at h
  have hn : ‖capNativeFrameFirst x d q‖=1 := by
    nlinarith [norm_nonneg (capNativeFrameFirst x d q)]
  change ‖Complex.orthonormalBasisOneI.repr.symm (capNativeFrameFirst x d q)‖=1
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,hn]

theorem capNativePositive_complex (q : CapNativeClosedCollar x d) :
    normalComplexCLM (capNativePositiveSecond x d q)=Complex.I*capNativeUnitaryScalar x d q := by
  rw [originalNormalComplex_coordinates,capNativeUnitaryScalar,originalNormalComplex_coordinates,
    (capNativePositive_coordinates x d q).1,(capNativePositive_coordinates x d q).2]
  apply Complex.ext <;> simp <;> ring

/-- SAME A, SAME positive coordinate frame, SAME original native complex
readout: the whole fiber map is unitary multiplication by the generated α. -/
theorem capPositiveNormalFrame_original_complex (q : CapNativeClosedCollar x d) (z : ℝ × ℝ) :
    normalComplexCLM (capBoundaryNormalTransition x d
      (capCollarParameter x d (capNativeClosedCollarInclude x d q))
      (capPositiveNormalFrame x d
        (capCollarParameter x d (capNativeClosedCollarInclude x d q)) z))=
      capNativeUnitaryScalar x d q*((z.1 : ℂ)+(z.2 : ℂ)*Complex.I) := by
  rw [capPositiveNormalFrame_native,map_add,map_smul,map_smul,capNativePositive_complex]
  change (z.1 : ℂ)*capNativeUnitaryScalar x d q+
    (z.2 : ℂ)*(Complex.I*capNativeUnitaryScalar x d q)=_
  ring

/-- The scalar used on the common collar is the restriction of the actual
smooth full-collar function, without a separate regularity assumption. -/
theorem capNativeUnitaryScalar_full_readback (q : CapNativeClosedCollar x d) :
    capNativeUnitaryScalar x d q=
      capNativeUnitaryScalarFull x d (capNativeClosedCollarInclude x d q) := rfl

#print axioms originalNormalComplex_coordinates
#print axioms capNativeUnitaryScalar_norm
#print axioms capPositiveNormalFrame_original_complex
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeUnitaryTransition
