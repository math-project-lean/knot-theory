import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointReconstructionSmooth
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential

/-! Actual native Hom(TM,su2) reconstruction on the existing bundle carriers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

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
  (hsmooth : ∀ j x, x ∈ C.baseSet j →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun y => (U j y : Matrix2)) x)

variable [FiniteDimensional ℝ E]
include hsmooth

/-- Literal tangent one-form transformation by the actual reconstructed fiber map. -/
def reconstructedAdjointForm
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] su2 :=
  (reconstructedAdjointMap C A U hU hPDE D p x).comp (B x)

/-- Literal inverse tangent one-form transformation. -/
def reconstructedAdjointInverseForm
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] su2) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x :=
  (reconstructedAdjointInverse C A U hU hPDE D p x).comp (B x)

/-- The actual native Hom-bundle smoothness is preserved in the forward direction. -/
theorem reconstructedAdjointForm_contMDiffAt
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) {x : M}
    (hB : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] su2)) ∞
      (fun y => (⟨y, B y⟩ : TotalSpace (E →L[ℝ] su2)
        (fun y => TangentSpace 𝓘(ℝ, E) y →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber y))) x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] su2)) ∞
      (fun y => (⟨y, reconstructedAdjointForm C A U hU hPDE D p B y⟩ :
        TotalSpace (E →L[ℝ] su2) (fun y => TangentSpace 𝓘(ℝ, E) y →L[ℝ] su2))) x := by
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] su2) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) su2
      (Bundle.Trivial M su2) x y x y (reconstructedAdjointForm C A U hU hPDE D p B y)) x
  apply contMDiffAt_clm_apply_iff.mpr
  intro v
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hv : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v⟩ : TotalSpace E (Bundle.Trivial M E))) x :=
    (contMDiffAt_trivial_section_iff 𝓘(ℝ, E) E (fun _ => v) x).mpr contMDiffAt_const
  have hf := (e.contMDiffAt_symmL (IB := 𝓘(ℝ, E)) (n := ∞) he).clm_bundle_apply hv
  have hsection := hB.clm_bundle_apply hf
  have ht := reconstructedAdjointSection_contMDiffAt C A U hU hPDE D p hsmooth
    (fun y => B y (e.symmL ℝ y v)) hsection
  unfold reconstructedAdjointSection at ht
  simp only [reconstructedAdjointForm,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply]
  convert! ht using 1

/-- The actual native Hom-bundle smoothness is preserved in the inverse direction. -/
theorem reconstructedAdjointInverseForm_contMDiffAt
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] su2) {x : M}
    (hB : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] su2)) ∞
      (fun y => (⟨y, B y⟩ : TotalSpace (E →L[ℝ] su2)
        (fun y => TangentSpace 𝓘(ℝ, E) y →L[ℝ] su2))) x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] su2)) ∞
      (fun y => (⟨y, reconstructedAdjointInverseForm C A U hU hPDE D p B y⟩ :
        TotalSpace (E →L[ℝ] su2) (fun y => TangentSpace 𝓘(ℝ, E) y →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber y))) x := by
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] su2) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) su2
      (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x y x y (reconstructedAdjointInverseForm C A U hU hPDE D p B y)) x
  apply contMDiffAt_clm_apply_iff.mpr
  intro v
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hv : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v⟩ : TotalSpace E (Bundle.Trivial M E))) x :=
    (contMDiffAt_trivial_section_iff 𝓘(ℝ, E) E (fun _ => v) x).mpr contMDiffAt_const
  have hf := (e.contMDiffAt_symmL (IB := 𝓘(ℝ, E)) (n := ∞) he).clm_bundle_apply hv
  have hsection := hB.clm_bundle_apply hf
  have hvalue : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, su2) ∞ (fun y => B y (e.symmL ℝ y v)) x :=
    (contMDiffAt_trivial_section_iff 𝓘(ℝ, E) su2 _ x).mp hsection
  have ht := reconstructedAdjointInverseSection_contMDiffAt C A U hU hPDE D p hsmooth
    (fun y => B y (e.symmL ℝ y v)) hvalue
  have hc := (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, E)) (E := (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber) x).mp ht
  apply hc.congr_of_eventuallyEq
  filter_upwards [((adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).isOpen_baseSet (D.indexAt x)).mem_nhds (D.mem_baseSet_at x)] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  change (trivializationAt su2 (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x).continuousLinearMapAt ℝ y
    (reconstructedAdjointInverse C A U hU hPDE D p y (B y (e.symmL ℝ y v))) = _
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    ((adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).localTriv (D.indexAt x)) hy _

/-- An actual real-linear equivalence of the original native smooth one-form carriers. -/
def reconstructedAdjointSmoothFormEquiv :
    ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] su2) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) ≃ₗ[ℝ]
    ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] su2) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] su2) where
  toFun B := ⟨reconstructedAdjointForm C A U hU hPDE D p B, fun x =>
    reconstructedAdjointForm_contMDiffAt C A U hU hPDE D p hsmooth B (B.contMDiff x)⟩
  invFun B := ⟨reconstructedAdjointInverseForm C A U hU hPDE D p B, fun x =>
    reconstructedAdjointInverseForm_contMDiffAt C A U hU hPDE D p hsmooth B (B.contMDiff x)⟩
  left_inv B := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact reconstructedAdjoint_left_inv C A U hU hPDE D p x (B x v)
  right_inv B := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact reconstructedAdjoint_right_inv C A U hU hPDE D p x (B x v)
  map_add' B T := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (reconstructedAdjointMap C A U hU hPDE D p x) (B x v) (T x v)
  map_smul' r B := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul (reconstructedAdjointMap C A U hU hPDE D p x) r (B x v)

end KnotHolonomy.Dots.Development.FlatCorrespondence
