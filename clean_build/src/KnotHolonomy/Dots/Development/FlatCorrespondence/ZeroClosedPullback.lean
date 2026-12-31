import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalClosedFrames

/-! Literal scalar pullback of an original native closed one-form. Smoothness
and ordinary closedness are derived from the already constructed native local
primitives, using the actual map differential and tangent conversion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
  (f : E → Complement K)

/-- The literal diagonal coefficient after true native tangent pullback. -/
def zeroClosedScalarPullback (x : E) : E →L[ℝ] ℝ :=
  SU2Coordinates.diagonalProjection.comp ((B.val (f x)).comp
    ((mfderiv 𝓘(ℝ, E) (𝓡 3) f x).comp
      (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap))

/-- The existing native primitive composed with the genuine source map. -/
def zeroClosedPulledPrimitive (i : Complement K) (x : E) : ℝ :=
  SU2Coordinates.diagonalProjection (zeroClosedPrimitive K b p B i (f x))

theorem zeroClosedPulledPrimitive_contDiffAt (hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ f)
    (i : Complement K) {x : E}
    (hx : f x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContDiffAt ℝ ∞ (zeroClosedPulledPrimitive K b p B f i) x := by
  exact (SU2Coordinates.diagonalProjection.contDiff.contDiffAt.contMDiffAt.comp x
    ((zeroClosedPrimitive_contMDiffAt K b p B i hx).comp x (hf x))).contDiffAt

/-- Chain rule with the actual native tangent conversion, without identifying
the manifold and vector-space derivative definitionally. -/
theorem zeroClosedScalarPullback_eq_fderiv (hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ f)
    (i : Complement K) {x : E}
    (hx : f x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    zeroClosedScalarPullback K B f x = fderiv ℝ (zeroClosedPulledPrimitive K b p B f i) x := by
  have hq := (zeroClosedPrimitive_contMDiffAt K b p B i hx).mdifferentiableAt (by simp)
  have hqf := hq.comp x ((hf x).mdifferentiableAt (by simp))
  have hc := clm_mvfderiv_comp 𝓘(ℝ, E) SU2Coordinates.diagonalProjection hqf
  rw [mvfderiv_comp x hq ((hf x).mdifferentiableAt (by simp)),
    zeroClosedPrimitive_derivative K b p B i hx] at hc
  rw [mvfderiv_eq_fderiv] at hc
  ext u
  have he := DFunLike.congr_fun hc ((NormedSpace.fromTangentSpace x).symm u)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, zeroClosedScalarPullback, zeroClosedPulledPrimitive,
    Function.comp_def] using! he.symm

/-- The pullback coefficient is the derivative of the genuine local primitive
on a full neighborhood, not just at the chosen point. -/
theorem zeroClosedScalarPullback_eventuallyEq (hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ f)
    (i : Complement K) {x : E}
    (hx : f x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    zeroClosedScalarPullback K B f =ᶠ[𝓝 x] fderiv ℝ (zeroClosedPulledPrimitive K b p B f i) := by
  filter_upwards [((complementSimplyConnectedOpenCover K).isOpen_baseSet i).preimage
    hf.continuous |>.mem_nhds hx] with y hy
  exact zeroClosedScalarPullback_eq_fderiv K b p B f hf i hy

include b p in
/-- Native smooth closed input and an actual smooth source map imply smooth
ordinary pulled-back coefficients. No additional coordinate regularity input. -/
theorem zeroClosedScalarPullback_contDiff (hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ f) :
    ContDiff ℝ ∞ (zeroClosedScalarPullback K B f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let C := complementSimplyConnectedOpenCover K
  have hx := C.mem_baseSet_at (f x)
  have hq := zeroClosedPulledPrimitive_contDiffAt K b p B f hf (C.indexAt (f x)) hx
  exact (hq.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq
    (zeroClosedScalarPullback_eventuallyEq K b p B f hf (C.indexAt (f x)) hx)

include b p in
/-- Ordinary closedness follows from symmetry of the actual second derivative
of each constructed local primitive. -/
theorem zeroClosedScalarPullback_symmetric (hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ f)
    (x u v : E) :
    fderiv ℝ (zeroClosedScalarPullback K B f) x u v =
      fderiv ℝ (zeroClosedScalarPullback K B f) x v u := by
  let C := complementSimplyConnectedOpenCover K
  have hx := C.mem_baseSet_at (f x)
  have he := zeroClosedScalarPullback_eventuallyEq K b p B f hf (C.indexAt (f x)) hx
  rw [he.fderiv_eq]
  exact (zeroClosedPulledPrimitive_contDiffAt K b p B f hf (C.indexAt (f x)) hx).isSymmSndFDerivAt (by simp) |>.eq u v

include b p in
/-- Genuine deck periodicity of the source map gives periodicity of its literal
pulled-back covector, through the true derivative of the same local primitive. -/
theorem zeroClosedScalarPullback_period (hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ f)
    (d : E) (hperiod : ∀ x, f (x + d) = f x) (x : E) :
    zeroClosedScalarPullback K B f (x + d) = zeroClosedScalarPullback K B f x := by
  let C := complementSimplyConnectedOpenCover K
  let i := C.indexAt (f x)
  have hx : f x ∈ C.baseSet i := C.mem_baseSet_at (f x)
  have hxd : f (x + d) ∈ C.baseSet i := by simpa only [hperiod] using hx
  rw [zeroClosedScalarPullback_eq_fderiv K b p B f hf i hxd,
    zeroClosedScalarPullback_eq_fderiv K b p B f hf i hx,
    ← fderiv_comp_add_right d]
  congr 1
  funext y
  simp only [zeroClosedPulledPrimitive, hperiod]

end KnotHolonomy.Dots.Development.FlatCorrespondence
