import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalCoefficient
import KnotHolonomy.Dots.Development.FlatCorrespondence.IntervalPathSmooth
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation

/-! Constructed full-SU2 temporal endpoints for the actual native one-form on
an open signed interval. The Banach-path smoothness needed by the actual ODE
endpoint theorem is proved, rather than inferred from pointwise smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle NormedSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  (A : TangentMatrixForm 𝓘(ℝ, ℝ) (M := S))
  (hA : ∀ t u, A t u ∈ su2)
  (hreg : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle 𝓘(ℝ, ℝ) S => A z.proj z.2))

/-- The genuine native coefficient pulled back along the signed segment s*t. -/
def openIntervalTransportCoefficient (t : ℝ) : MatrixTimePath :=
  t • rescaledIntervalPath S hS h0 (openIntervalCoefficient S ⟨0, h0⟩ A)
    (openIntervalCoefficient_contDiffOn S ⟨0, h0⟩ A hreg).continuousOn t

theorem openIntervalTransportCoefficient_apply {t : ℝ} (ht : t ∈ S) (s : unitInterval) :
    openIntervalTransportCoefficient S hS h0 A hreg t s =
      t • A (openIntervalLift S ⟨0, h0⟩ ((s : ℝ) * t))
        (openIntervalUnitTangent S ⟨0, h0⟩ ((s : ℝ) * t)) := by
  simp only [openIntervalTransportCoefficient, ContinuousMap.smul_apply,
    rescaledIntervalPath_apply hS h0 _ _ ht, openIntervalCoefficient]

include hA in
theorem openIntervalTransportCoefficient_mem_su2 (t : ℝ) (s : unitInterval) :
    openIntervalTransportCoefficient S hS h0 A hreg t s ∈ su2 := by
  classical
  by_cases ht : t ∈ S
  · rw [openIntervalTransportCoefficient_apply S hS h0 A hreg ht]
    exact su2.smul_mem _ (hA _ _)
  · simp [openIntervalTransportCoefficient, rescaledIntervalPath, ht, su2.zero_mem]

theorem openIntervalTransportCoefficient_contDiffOn :
    ContDiffOn ℝ ∞ (openIntervalTransportCoefficient S hS h0 A hreg) S :=
  rescaledIntervalCoefficient_contDiffOn hS S.isOpen h0 _
    (openIntervalCoefficient_contDiffOn S ⟨0, h0⟩ A hreg)

/-- Actual full-SU2 endpoint supplied by proved global matrix ODE existence. -/
def openIntervalTransport (t : ℝ) : SU2 :=
  nonflatMatrixHolonomy (openIntervalTransportCoefficient S hS h0 A hreg t)
    (openIntervalTransportCoefficient_mem_su2 S hS h0 A hA hreg t)

/-- Genuine endpoint smoothness on both sides of zero, in the actual original
matrix carrier, via its genuine continuous coefficient-path norm. -/
theorem openIntervalTransport_contDiffOn :
    ContDiffOn ℝ ∞ (fun t => (openIntervalTransport S hS h0 A hA hreg t : Matrix2)) S := by
  intro t ht
  exact (nonflatMatrixHolonomy_contDiffAt _
    (openIntervalTransportCoefficient_mem_su2 S hS h0 A hA hreg)
    (((openIntervalTransportCoefficient_contDiffOn S hS h0 A hreg) t ht).contDiffAt
      (S.isOpen.mem_nhds ht))).contDiffWithinAt

/-- The zero-length segment has the identity full-SU2 endpoint. -/
theorem openIntervalTransport_initial : openIntervalTransport S hS h0 A hA hreg 0 = 1 := by
  have he : openIntervalTransportCoefficient S hS h0 A hreg 0 = 0 := by
    simp [openIntervalTransportCoefficient]
  have hu := nonflatMatrixTransport_unique
    (openIntervalTransportCoefficient S hS h0 A hreg 0)
    (openIntervalTransportCoefficient_mem_su2 S hS h0 A hA hreg 0)
    (fun _ => (1 : Matrix2)) rfl (fun t ht => by
      rw [he]
      simpa [matrixTimeExtend] using (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : Matrix2)))
    (t := 1) (by norm_num)
  exact Subtype.ext hu.symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
