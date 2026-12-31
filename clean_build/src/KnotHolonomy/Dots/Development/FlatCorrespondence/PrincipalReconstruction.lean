import KnotHolonomy.Dots.Development.FlatCorrespondence.TransportedLocalFrames
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleTransport

/-!
# Actual principal-bundle reconstruction for holonomy recovered from a connection

The source is the unchanged representationBundleCore on any existing simply
connected cover. Its native transition functions are proved to be the actual
transported-frame changes. Genuine local charts prove continuity of both explicit
inverse maps, giving a full SU2 principal bundle identification with the original
trivial principal bundle. This is only for the representation recovered from A.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle Function
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [LocallyPathConnectedSpace M]
  {ι κ : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
  (D : SimplyConnectedOpenCover M κ) {b : M}
  (p : (x : M) → Path.Homotopic.Quotient b x)

/-- The original full SU2 value of an actual point in the recovered representation bundle. -/
def reconstructedPrincipalValue
    (e : (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) : SU2 :=
  transportedLocalFrame C A U hU hPDE D p (D.indexAt e.proj) e.proj * (show SU2 from e.snd)

/-- The explicit global formula has its genuine smooth local-frame realization. -/
theorem reconstructedPrincipalValue_localTriv (i : κ)
    (e : (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) :
    reconstructedPrincipalValue C A U hU hPDE D p e =
      transportedLocalFrame C A U hU hPDE D p i e.proj *
        ((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv i e).2 := by
  change transportedLocalFrame C A U hU hPDE D p (D.indexAt e.proj) e.proj * (show SU2 from e.snd) =
    transportedLocalFrame C A U hU hPDE D p i e.proj *
      (representationTransition D p (parallelFrameHolonomy C A U hU hPDE b) (D.indexAt e.proj) i e.proj *
        (show SU2 from e.snd))
  rw [transportedLocalFrame_representationTransition]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The reconstructed value is genuinely continuous in the native principal bundle topology. -/
theorem reconstructedPrincipalValue_continuous : Continuous (reconstructedPrincipalValue C A U hU hPDE D p) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  let i := D.indexAt e.proj
  have hi : e.proj ∈ D.baseSet i := D.mem_baseSet_at e.proj
  have hf : ContinuousAt (transportedLocalFrame C A U hU hPDE D p i) e.proj :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p i hi).continuousAt
  have hc : ContinuousAt
      ((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv i) e :=
    ((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv i).continuousOn.continuousAt
      (((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv i).open_source.mem_nhds hi)
  have hp : ContinuousAt (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).proj e :=
    (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).continuous_proj.continuousAt
  have heq : reconstructedPrincipalValue C A U hU hPDE D p =
      (fun z => transportedLocalFrame C A U hU hPDE D p i z.proj *
        ((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv i z).2) :=
    funext (reconstructedPrincipalValue_localTriv C A U hU hPDE D p i)
  rw [heq]
  convert! (hf.comp hp).mul hc.snd using 1 <;> rfl

/-- The actual map to the original full trivial principal bundle. -/
def principalReconstructionToTrivial
    (e : (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) : M × SU2 :=
  (e.proj, reconstructedPrincipalValue C A U hU hPDE D p e)

/-- Its actual pointwise inverse, with no continuity premise on the distinguished frame. -/
def principalReconstructionFromTrivial (q : M × SU2) :
    (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace :=
  ⟨q.1, (transportedLocalFrame C A U hU hPDE D p (D.indexAt q.1) q.1)⁻¹ * q.2⟩

@[simp] theorem principalReconstruction_left_inv
    (e : (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) :
    principalReconstructionFromTrivial C A U hU hPDE D p
      (principalReconstructionToTrivial C A U hU hPDE D p e) = e := by
  rcases e with ⟨x, g⟩
  change (⟨x, (transportedLocalFrame C A U hU hPDE D p (D.indexAt x) x)⁻¹ *
    (transportedLocalFrame C A U hU hPDE D p (D.indexAt x) x * (show SU2 from g))⟩ :
    (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) = ⟨x, g⟩
  rw [inv_mul_cancel_left]

@[simp] theorem principalReconstruction_right_inv (q : M × SU2) :
    principalReconstructionToTrivial C A U hU hPDE D p
      (principalReconstructionFromTrivial C A U hU hPDE D p q) = q := by
  apply Prod.ext
  · rfl
  · exact mul_inv_cancel_left _ _

/-- The inverse map has its actual native local-trivialization formula. -/
theorem principalReconstructionFromTrivial_localTriv (i : κ) (q : M × SU2) :
    ((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv i
      (principalReconstructionFromTrivial C A U hU hPDE D p q)).2 =
      (transportedLocalFrame C A U hU hPDE D p i q.1)⁻¹ * q.2 := by
  change representationTransition D p (parallelFrameHolonomy C A U hU hPDE b)
    (D.indexAt q.1) i q.1 *
      ((transportedLocalFrame C A U hU hPDE D p (D.indexAt q.1) q.1)⁻¹ * q.2) = _
  rw [transportedLocalFrame_representationTransition]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Actual inverse continuity follows through native bundle charts, not from
continuity of the arbitrary distinguished global path frame. -/
theorem principalReconstructionFromTrivial_continuous :
    Continuous (principalReconstructionFromTrivial C A U hU hPDE D p) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  rw [FiberBundle.continuousAt_totalSpace SU2]
  constructor
  · exact continuous_fst.continuousAt
  · change ContinuousAt (fun z =>
      ((representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv (D.indexAt q.1)
        (principalReconstructionFromTrivial C A U hU hPDE D p z)).2) q
    simp_rw [principalReconstructionFromTrivial_localTriv]
    have hf : ContinuousAt (transportedLocalFrame C A U hU hPDE D p (D.indexAt q.1)) q.1 :=
      IsInducing.subtypeVal.continuousAt_iff.mpr
        (transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p (D.indexAt q.1)
          (D.mem_baseSet_at q.1)).continuousAt
    have hfi : ContinuousAt (fun x => (transportedLocalFrame C A U hU hPDE D p (D.indexAt q.1) x)⁻¹) q.1 :=
      IsInducing.subtypeVal.continuousAt_iff.mpr
        (su2Inverse_mdifferentiableAt 𝓘(ℝ, E) _
          (transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p (D.indexAt q.1)
            (D.mem_baseSet_at q.1))).continuousAt
    exact (hfi.comp continuous_fst.continuousAt).mul continuous_snd.continuousAt

/-- A genuine full principal-bundle homeomorphism for the representation recovered
from original A. This is not blanket triviality for arbitrary representations. -/
def principalReconstructionHomeomorph :
    (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace ≃ₜ M × SU2 where
  toFun := principalReconstructionToTrivial C A U hU hPDE D p
  invFun := principalReconstructionFromTrivial C A U hU hPDE D p
  left_inv := principalReconstruction_left_inv C A U hU hPDE D p
  right_inv := principalReconstruction_right_inv C A U hU hPDE D p
  continuous_toFun := (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).continuous_proj.prodMk
    (reconstructedPrincipalValue_continuous C A U hU hPDE D p)
  continuous_invFun := principalReconstructionFromTrivial_continuous C A U hU hPDE D p

/-- The actual reconstruction preserves the full principal right action. -/
theorem reconstructedPrincipalValue_right
    (e : (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) (g : SU2) :
    reconstructedPrincipalValue C A U hU hPDE D p
      (bundleRight D p (parallelFrameHolonomy C A U hU hPDE b) e g) =
      reconstructedPrincipalValue C A U hU hPDE D p e * g := by
  exact (mul_assoc _ _ _).symm

/-- The original representation's specified base frame maps to the actual identity
frame of the original trivial bundle, retaining full SU2 normalization. -/
theorem reconstructedPrincipalValue_baseFrame :
    reconstructedPrincipalValue C A U hU hPDE D p
      (⟨b, representationBaseFrame D p (parallelFrameHolonomy C A U hU hPDE b)⟩ :
        (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) = 1 := by
  change parallelFrameTransport C A U hU hPDE (bundlePathFrame D p b) *
    (parallelFrameTransport C A U hU hPDE (bundlePathFrame D p b))⁻¹ = 1
  exact mul_inv_cancel _

/-- The representation-derived and original full SU2 path transports are literally
intertwined by the actual principal reconstruction. This holds on actual path classes. -/
theorem reconstructedPrincipalValue_bundleCarry {x y : M}
    (γ : Path.Homotopic.Quotient x y)
    (g : (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) :
    reconstructedPrincipalValue C A U hU hPDE D p
      (⟨y, bundleCarry D p (parallelFrameHolonomy C A U hU hPDE b) γ g⟩ :
        (representationBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace) =
      parallelFrameTransport C A U hU hPDE γ *
        reconstructedPrincipalValue C A U hU hPDE D p ⟨x, g⟩ := by
  have ht : representationTransport (parallelFrameHolonomy C A U hU hPDE b) (bundlePathFrame D p) γ =
      (parallelFrameTransport C A U hU hPDE (bundlePathFrame D p y))⁻¹ *
        (parallelFrameTransport C A U hU hPDE γ *
          parallelFrameTransport C A U hU hPDE (bundlePathFrame D p x)) := by
    change parallelFrameTransport C A U hU hPDE
      (((bundlePathFrame D p x).trans γ).trans (bundlePathFrame D p y).symm) = _
    rw [parallelFrameTransport_trans, parallelFrameTransport_trans, parallelFrameTransport_symm]
  change parallelFrameTransport C A U hU hPDE (bundlePathFrame D p y) *
      (representationTransport (parallelFrameHolonomy C A U hU hPDE b) (bundlePathFrame D p) γ *
        (show SU2 from g)) =
    parallelFrameTransport C A U hU hPDE γ *
      (parallelFrameTransport C A U hU hPDE (bundlePathFrame D p x) * (show SU2 from g))
  rw [ht]
  simp only [mul_assoc, mul_inv_cancel_left]

end KnotHolonomy.Dots.Development.FlatCorrespondence
