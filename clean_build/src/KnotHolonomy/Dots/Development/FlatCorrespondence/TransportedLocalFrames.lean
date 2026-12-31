import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameLocalTransport

/-!
# Genuine original-connection frames on the canonical representation patches

Transport of the existing local path frames has locally the form of an actual
native parallel frame times a constant full SU2 element. Actual paths in small
overlap components prove this germ identity. Arbitrary global reference choices
are never declared continuous.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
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

/-- The existing actual local path frame transported by the recovered full SU2 transport. -/
def transportedLocalFrame (i : κ) (x : M) : SU2 :=
  parallelFrameTransport C A U hU hPDE (localFrameAt p (D.simplyConnected i) x)

/-- An actual constant-times-parallel-frame germ, proved using genuine overlap paths. -/
theorem transportedLocalFrame_local_germ (i : κ) (j : ι) {x : M}
    (hx : x ∈ D.baseSet i ∩ C.baseSet j) :
    (transportedLocalFrame C A U hU hPDE D p i) =ᶠ[𝓝 x]
      (fun y => U j y * ((U j x)⁻¹ * transportedLocalFrame C A U hU hPDE D p i x)) := by
  have hn : pathComponentIn (D.baseSet i ∩ C.baseSet j) x ∈ 𝓝 x :=
    (((D.isOpen_baseSet i).inter (C.isOpen_baseSet j)).pathComponentIn x).mem_nhds
      (mem_pathComponentIn_self hx)
  filter_upwards [hn] with y hy
  rcases hy with ⟨γ, hγ⟩
  have hyD : y ∈ D.baseSet i := by simpa using (hγ 1).1
  have hq : localFrameAt p (D.simplyConnected i) y =
      (localFrameAt p (D.simplyConnected i) x).trans ⟦γ⟧ := by
    rw [localFrameAt_of_mem p _ hyD, localFrameAt_of_mem p _ hx.1]
    exact localPathFrame_append p (D.simplyConnected i) hx.1 hyD γ (fun t => (hγ t).1)
  change parallelFrameTransport C A U hU hPDE (localFrameAt p (D.simplyConnected i) y) =
    U j y * ((U j x)⁻¹ * parallelFrameTransport C A U hU hPDE (localFrameAt p (D.simplyConnected i) x))
  rw [hq, parallelFrameTransport_trans,
    parallelFrameTransport_local C A U hU hPDE j γ (fun t => (hγ t).2), mul_assoc]

/-- Actual local matrix differentiability follows from the proved germ. -/
theorem transportedLocalFrame_mdifferentiableAt (i : κ) {x : M} (hx : x ∈ D.baseSet i) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2)
      (fun y => (transportedLocalFrame C A U hU hPDE D p i y : Matrix2)) x := by
  let j := C.indexAt x
  have hj : x ∈ C.baseSet j := C.mem_baseSet_at x
  have he := transportedLocalFrame_local_germ C A U hU hPDE D p i j ⟨hx, hj⟩
  have hm := matrix_mdifferentiableAt_mul 𝓘(ℝ, E) (hU j x hj)
    (mdifferentiableAt_const (c :=
      (((U j x)⁻¹ * transportedLocalFrame C A U hU hPDE D p i x : SU2) : Matrix2)))
  apply hm.congr_of_eventuallyEq
  exact he.mono (fun y hy => congrArg (fun g : SU2 => (g : Matrix2)) hy)

/-- Actual C∞ regularity on a canonical patch follows whenever the original local
parallel frames are genuinely C∞ there, as in the constructed Complement atlas. -/
theorem transportedLocalFrame_contMDiffAt
    (hsmooth : ∀ j x, x ∈ C.baseSet j →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun y => (U j y : Matrix2)) x)
    (i : κ) {x : M} (hx : x ∈ D.baseSet i) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞
      (fun y => (transportedLocalFrame C A U hU hPDE D p i y : Matrix2)) x := by
  let j := C.indexAt x
  have hj : x ∈ C.baseSet j := C.mem_baseSet_at x
  have he := transportedLocalFrame_local_germ C A U hU hPDE D p i j ⟨hx, hj⟩
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞
      (fun y => (U j y : Matrix2) *
        (((U j x)⁻¹ * transportedLocalFrame C A U hU hPDE D p i x : SU2) : Matrix2)) x := by
    exact (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contDiffAt.comp_contMDiffAt
      ((hsmooth j x hj).prodMk_space contMDiffAt_const)
  apply hp.congr_of_eventuallyEq
  exact he.mono (fun y hy => congrArg (fun g : SU2 => (g : Matrix2)) hy)

/-- The transported canonical-patch frame obeys the original native connection
PDE. The proof uses its proved constant-times-parallel-frame germ. -/
theorem transportedLocalFrame_mvfderiv (i : κ) {x : M} (hx : x ∈ D.baseSet i)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => (transportedLocalFrame C A U hU hPDE D p i y : Matrix2)) x v =
      -(A x v * (transportedLocalFrame C A U hU hPDE D p i x : Matrix2)) := by
  let j := C.indexAt x
  have hj : x ∈ C.baseSet j := C.mem_baseSet_at x
  let c : SU2 := (U j x)⁻¹ * transportedLocalFrame C A U hU hPDE D p i x
  have he := transportedLocalFrame_local_germ C A U hU hPDE D p i j ⟨hx, hj⟩
  have hgm : (fun y => (transportedLocalFrame C A U hU hPDE D p i y : Matrix2)) =ᶠ[𝓝 x]
      (fun y => (U j y : Matrix2) * (c : Matrix2)) :=
    he.mono (fun y hy => congrArg (fun g : SU2 => (g : Matrix2)) hy)
  have hval : (U j x : Matrix2) * (c : Matrix2) =
      (transportedLocalFrame C A U hU hPDE D p i x : Matrix2) :=
    congrArg (fun g : SU2 => (g : Matrix2)) (mul_inv_cancel_left (U j x) _)
  rw [mvfderiv_eq_of_eventuallyEq 𝓘(ℝ, E) hgm,
    matrix_mvfderiv_mul_apply 𝓘(ℝ, E) v (hU j x hj) mdifferentiableAt_const,
    mvfderiv_const, zero_apply, mul_zero, add_zero, hPDE j x hj,
    neg_mul, mul_assoc, hval]

/-- The recovered representation transition is exactly the full original-connection
frame change on the canonical representation atlas. -/
theorem transportedLocalFrame_representationTransition (i j : κ) (x : M) :
    representationTransition D p (parallelFrameHolonomy C A U hU hPDE b) i j x =
      (transportedLocalFrame C A U hU hPDE D p j x)⁻¹ *
        transportedLocalFrame C A U hU hPDE D p i x := by
  change parallelFrameTransport C A U hU hPDE
    ((localFrameAt p (D.simplyConnected i) x).trans (localFrameAt p (D.simplyConnected j) x).symm) = _
  rw [parallelFrameTransport_trans, parallelFrameTransport_symm]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
