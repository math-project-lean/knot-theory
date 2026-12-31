import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameTransitions
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiscreteBundleTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationBundle

/-!
# Native covering of genuine local full SU2 parallel frames

The existing tagged discrete fiber is reused with SU2 as its value type. The
original SU2 topology is untouched. Transition local constancy is derived from
the genuine supplied local frame PDEs; the actual flat-connection application
must supply those frames from the proved local existence construction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

/-- The actual native discrete full-group frame bundle, using the already existing
tagged fiber carrier. Native local trivializations and topology are constructed. -/
def parallelFrameCoverCore : FiberBundleCore ι M (DiscretePrimitiveFiber SU2) where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x g := ⟨parallelFrameChange (U i) (U j) x * g.value⟩
  coordChange_self i x _ g := by
    apply DiscretePrimitiveFiber.ext
    change parallelFrameChange (U i) (U i) x * g.value = g.value
    rw [parallelFrameChange_self, one_mul]
  coordChange_comp i j k x _ g := by
    apply DiscretePrimitiveFiber.ext
    change parallelFrameChange (U j) (U k) x * (parallelFrameChange (U i) (U j) x * g.value) = _
    rw [← mul_assoc, parallelFrameChange_comp (U i) (U j) (U k) x]
  continuousOn_coordChange i j := by
    have hc : IsLocallyConstant (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
        parallelFrameChange (U i) (U j) x.val) :=
      parallelFrameChange_locallyConstant (E := E) (M := M) A (U i) (U j)
      ((C.isOpen_baseSet i).inter (C.isOpen_baseSet j))
      (fun x hx => hU i x hx.1) (fun x hx => hU j x hx.2)
      (fun x hx => hPDE i x hx.1) (fun x hx => hPDE j x hx.2)
    change ContinuousOn (fun p : M × DiscretePrimitiveFiber SU2 =>
      (⟨parallelFrameChange (U i) (U j) p.1 * p.2.value⟩ : DiscretePrimitiveFiber SU2))
      ((C.baseSet i ∩ C.baseSet j) ×ˢ univ)
    apply (continuousOn_iff_continuous_domRestrict (f := fun p : M × DiscretePrimitiveFiber SU2 =>
      (⟨parallelFrameChange (U i) (U j) p.1 * p.2.value⟩ : DiscretePrimitiveFiber SU2))
      (s := (C.baseSet i ∩ C.baseSet j) ×ˢ univ)).mpr
    let S := (C.baseSet i ∩ C.baseSet j) ×ˢ (univ : Set (DiscretePrimitiveFiber SU2))
    have hp : Continuous (fun z : S => (⟨z.val.1, z.property.1⟩ : ↥(C.baseSet i ∩ C.baseSet j))) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have ht : IsLocallyConstant (fun z : S => parallelFrameChange (U i) (U j) z.val.1) :=
      IsLocallyConstant.comp_continuous (X := S) (Y := ↥(C.baseSet i ∩ C.baseSet j))
        (Z := SU2) (g := fun x => parallelFrameChange (U i) (U j) x.val)
        (f := fun z => ⟨z.val.1, z.property.1⟩) hc hp
    have hg : IsLocallyConstant (fun z : S => z.val.2) :=
      IsLocallyConstant.comp_continuous (X := S) (Y := DiscretePrimitiveFiber SU2)
        (Z := DiscretePrimitiveFiber SU2) (g := id) (f := fun z => z.val.2)
        (IsLocallyConstant.of_discrete _) (continuous_snd.comp continuous_subtype_val)
    exact ((ht.prodMk hg).comp (fun z : SU2 × DiscretePrimitiveFiber SU2 =>
      (⟨z.1 * z.2.value⟩ : DiscretePrimitiveFiber SU2))).continuous

/-- The frame bundle is an actual covering, so native homotopy lifting applies. -/
theorem parallelFrameCover_isCoveringMap :
    IsCoveringMap (parallelFrameCoverCore C A U hU hPDE).proj := FiberBundle.isCoveringMap

/-- The actual full-group interpretation of a frame-cover point in the original
trivial SU2 fiber. Its continuity will follow through actual local charts. -/
def parallelFrameCoverValue (e : (parallelFrameCoverCore C A U hU hPDE).TotalSpace) : SU2 :=
  U (C.indexAt e.proj) e.proj * discreteBundleValue (parallelFrameCoverCore C A U hU hPDE) e

/-- Every native local trivialization gives the same full physical SU2 frame. -/
theorem parallelFrameCoverValue_localTriv (i : ι)
    (e : (parallelFrameCoverCore C A U hU hPDE).TotalSpace) :
    parallelFrameCoverValue C A U hU hPDE e =
      U i e.proj * ((parallelFrameCoverCore C A U hU hPDE).localTriv i e).2.value := by
  change U (C.indexAt e.proj) e.proj * (show DiscretePrimitiveFiber SU2 from e.snd).value =
    U i e.proj * (((U i e.proj)⁻¹ * U (C.indexAt e.proj) e.proj) *
      (show DiscretePrimitiveFiber SU2 from e.snd).value)
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The actual covering-fiber point representing the identity in the original SU2 fiber. -/
def parallelFrameIdentityPoint (x : M) : (parallelFrameCoverCore C A U hU hPDE).proj ⁻¹' {x} :=
  discreteFiberPoint (parallelFrameCoverCore C A U hU hPDE) x (U (C.indexAt x) x)⁻¹

/-- The base normalization is the full original group identity, not an adjoint identity. -/
@[simp] theorem parallelFrameCoverValue_identityPoint (x : M) :
    parallelFrameCoverValue C A U hU hPDE (parallelFrameIdentityPoint C A U hU hPDE x).val = 1 := by
  change U (C.indexAt x) x * (U (C.indexAt x) x)⁻¹ = 1
  exact mul_inv_cancel _

end KnotHolonomy.Dots.Development.FlatCorrespondence
