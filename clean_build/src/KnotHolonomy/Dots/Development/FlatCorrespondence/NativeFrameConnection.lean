import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeLocalGaugeRegularity
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalFrame

/-! An actual original tangent connection descended from compatible genuine
local full-SU2 frames. Native smoothness and the local frame PDE are derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x) (ρ : FundamentalGroup M b →* SU2)
  (F : ι → M → SU2)

/-- Actual original matrix one-form defined in the cover's selected local
frame. Independence of that selection on overlap is a theorem below. -/
def nativeFrameConnection : TangentMatrixForm I (M := M) :=
  fun x => manifoldGaugeTransform I 0 (F (C.indexAt x)) x

variable (hF : ∀ i j y, F j y * representationTransition C p ρ i j y = F i y)
  (hd : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun y => (F i y : Matrix2)) x)

include hF hd in
/-- The actual original form equals the native gauge of zero by every valid
local frame, using the proved full-SU2 constant transition germs. -/
theorem nativeFrameConnection_eq_local (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    nativeFrameConnection I C F x = manifoldGaugeTransform I 0 (F i) x :=
  compatibleFrame_zeroGauge_eq I C p ρ F hF hd (C.indexAt x) i ⟨C.mem_baseSet_at x, hx⟩

include hF hd in
/-- Its actual local equality holds as a germ of whole native tangent forms. -/
theorem nativeFrameConnection_local_germ (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    ∀ᶠ y in 𝓝 x, nativeFrameConnection I C F y = manifoldGaugeTransform I 0 (F i) y := by
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact nativeFrameConnection_eq_local I C p ρ F hF hd i hy

include hd in
theorem nativeFrameConnection_mem_su2 (x : M) (v : TangentSpace I x) :
    nativeFrameConnection I C F x v ∈ su2 :=
  manifoldGaugeTransform_mem_su2 I 0 (F (C.indexAt x)) x v su2.zero_mem
    (hd (C.indexAt x) x (C.mem_baseSet_at x))

include hF hd in
/-- The actual local frame solves the original fundamental parallel PDE for
the descended connection; both multiplication order and sign are literal. -/
theorem nativeFrameConnection_frame_PDE (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => (F i y : Matrix2)) x v =
      -(nativeFrameConnection I C F x v * (F i x : Matrix2)) := by
  rw [nativeFrameConnection_eq_local I C p ρ F hF hd i hx, manifoldGaugeTransform_apply]
  have hi : (((F i x)⁻¹ : SU2) : Matrix2) * (F i x : Matrix2) = 1 := by
    change (((F i x)⁻¹ * F i x : SU2) : Matrix2) = 1
    simp
  simp only [Pi.zero_apply, zero_apply, mul_zero, zero_mul, zero_sub,
    neg_mul, neg_neg, mul_assoc, hi, mul_one]

variable [IsManifold I ∞ M]
  (hreg : ∀ i, ContMDiffOn I 𝓘(ℝ, Matrix2) ∞ (fun x => (F i x : Matrix2)) (C.baseSet i))

include hF hreg in
/-- The genuine native tangent evaluation is globally C∞, proved from the
actual local gauge formula and the cover's open sets. -/
theorem nativeFrameConnection_contMDiff :
    ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => nativeFrameConnection I C F z.proj z.2) := by
  have hd' : ∀ i x, x ∈ C.baseSet i →
      MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun y => (F i y : Matrix2)) x :=
    fun i x hx => ((hreg i x hx).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
  intro z
  let i := C.indexAt z.proj
  have hi : z.proj ∈ C.baseSet i := C.mem_baseSet_at z.proj
  have hg := nativeZeroGauge_contMDiffOn I (C.baseSet i) (C.isOpen_baseSet i) (F i) (hreg i)
  have hb : ContMDiff I.tangent I ∞ (fun w : TangentBundle I M => w.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have ho : IsOpen ((fun w : TangentBundle I M => w.proj) ⁻¹' C.baseSet i) :=
    (C.isOpen_baseSet i).preimage hb.continuous
  apply ((hg z hi).contMDiffAt (ho.mem_nhds hi)).congr_of_eventuallyEq
  have he := hb.continuous.continuousAt.eventually
    (nativeFrameConnection_local_germ I C p ρ F hF hd' i hi)
  filter_upwards [he] with w hw
  exact congrArg (fun L => L w.2) hw

end KnotHolonomy.Dots.Development.FlatCorrespondence
