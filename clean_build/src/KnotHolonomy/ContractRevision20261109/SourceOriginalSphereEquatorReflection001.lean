import KnotHolonomy.ContractRevision20261109.SourceOriginalPlaneSquareEmbedding001

/-! The fixed reflected spatial projection followed by the ORIGINAL
sphere equator retraction is precisely inversion of the radial complex
clock on the same last square. The minus sign is geometric, not selected
by defining a homology generator through an inverse connecting map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology NormedSpace
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalSphereEquatorReflection001
open DifferentialGeometry.Topology
open SourceOriginalPlaneSquareEmbedding001 SourceSquareBoundaryPaths001
open SourceOriginalSpatialSphereChains001 SourceAmbientFourCover001
open SourceSphereEquatorGeometry001 SourcePuncturedComplexRadial SourceCapNormalClockWinding

theorem actual_circle_inverse_conjugate (z:Circle) :
    ((z⁻¹:Circle):ℂ)=(starRingEnd ℂ) (z:ℂ) := by
  have hn:Complex.normSq (z:ℂ)=1 := by
    have he:=Circle.norm_coe z
    rw [Complex.norm_def] at he
    have hs:=Real.sq_sqrt (Complex.normSq_nonneg (z:ℂ))
    rw [he] at hs
    simpa only [one_pow] using hs.symm
  rw [Circle.coe_inv]
  apply mul_left_cancel₀ (circle_ne_zero z)
  rw [mul_inv_cancel₀ (circle_ne_zero z),Complex.mul_conj,hn]
  rfl

def reflectedPlaneVector (z:ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1,z.re,-z.im]
def reflectedEquatorVector (z:ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0,z.re,-z.im]

theorem reflectedPlaneVector_ne (z:ℂ) : reflectedPlaneVector z≠0 := by
  intro h
  have h0:=congrArg (fun v:EuclideanSpace ℝ (Fin 3)=>v 0) h
  norm_num [reflectedPlaneVector] at h0

theorem reflectedEquator_complexPart (z:ℂ) :
    complexPart (reflectedEquatorVector z)=(starRingEnd ℂ) z := by
  apply Complex.ext <;> rfl

theorem planeSquare_equatorRaw (z:PuncturedComplex) :
    equatorRaw 1 (planeSquareSphereEquator z)=
      ‖reflectedPlaneVector z.val‖⁻¹ • reflectedEquatorVector z.val := by
  ext i
  fin_cases i
  · change (1-(1:ℝ)) * (‖reflectedPlaneVector z.val‖⁻¹ * (-1:ℝ))=
      ‖reflectedPlaneVector z.val‖⁻¹ * 0
    ring
  · rfl
  · rfl

theorem normalize_positive_scalar {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r:ℝ) (hr:0<r) (v:V) : normalize (r • v)=normalize v := by
  simp [NormedSpace.normalize,norm_smul,smul_smul,abs_of_pos hr,hr.ne']

theorem originalSphere_equator_plane_inverse (z:PuncturedComplex) :
    equatorCircleRetraction (planeSquareSphereEquator z)=inverseClock (puncturedRadial z) := by
  apply Subtype.ext
  change complexPart (normalize (equatorRaw 1 (planeSquareSphereEquator z)))=
    ((puncturedRadial z)⁻¹:Circle)
  rw [planeSquare_equatorRaw,normalize_positive_scalar _
    (inv_pos.mpr (norm_pos_iff.mpr (reflectedPlaneVector_ne z.val))),complexPart_normalize,
    ←complexPart_norm_of_first_zero (reflectedEquatorVector z.val) rfl,
    reflectedEquator_complexPart,Complex.norm_conj,actual_circle_inverse_conjugate]
  change ‖z.val‖⁻¹ • (starRingEnd ℂ) z.val=
    (starRingEnd ℂ) (z.val/(‖z.val‖:ℂ))
  rw [map_div₀,Complex.conj_ofReal]
  simp [Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm]

theorem originalSphere_equator_plane_comp :
    equatorCircleRetraction.comp planeSquareSphereEquator=inverseClock.comp puncturedRadial :=
  ContinuousMap.ext originalSphere_equator_plane_inverse

#print axioms originalSphere_equator_plane_comp
end KnotHolonomy.ContractRevision20261109.SourceOriginalSphereEquatorReflection001
