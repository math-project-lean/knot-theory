import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyIntervalPaths
import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalTransportGauge

/-! Genuine smooth full-SU2 temporal endpoints of the representation family.
The native construction, path-norm smoothness and actual ODE covariance together
prove the precise overlap law used to identify the family with its zero slice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] (I : ModelWithCorners ℝ E H)

/-- The actual endpoint smoothness theorem extends through genuine native
source charts; its hypothesis is the original Banach coefficient-path map. -/
theorem nonflatMatrixHolonomy_contMDiffAt [I.Boundaryless]
    (coef : X → MatrixTimePath) (hsu : ∀ x t, coef x t ∈ su2) {x : X}
    (hd : ContMDiffAt I 𝓘(ℝ, MatrixTimePath) ∞ coef x) :
    ContMDiffAt I 𝓘(ℝ, Matrix2) ∞
      (fun y => (nonflatMatrixHolonomy (coef y) (hsu y) : Matrix2)) x := by
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at hd ⊢
  exact (nonflatMatrixHolonomy_contDiffAt (coef ∘ (extChartAt I x).symm)
    (fun y => hsu ((extChartAt I x).symm y)) hd.contDiffAt).contMDiffAt

variable [LocallyPathConnectedSpace X]
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : S → (FundamentalGroup X b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (φ : SmoothPartitionOfUnity ι I X univ)

/-- Actual identity-initial full-SU2 transport in each spatial family chart. -/
def familyTemporalTransport (i : ι) (z : X × S) : SU2 :=
  nonflatMatrixHolonomy (familyIntervalPath I S hS h0 C p ρ hsmooth φ i z)
    (familyIntervalPath_mem_su2 I S hS h0 C p ρ hsmooth φ i z)

/-- This is literally the native temporal ODE endpoint, with the form and
its proved native smoothness/range supplied by the constructed partition. -/
theorem familyTemporalTransport_eq_openInterval (i : ι) (z : X × S) :
    familyTemporalTransport I S hS h0 C p ρ hsmooth φ i z =
      openIntervalTransport S hS h0 (familyTemporalPartitionForm I 𝓘(ℝ, ℝ) C p ρ φ i z.1)
        (familyTemporalPartitionForm_mem_su2 I 𝓘(ℝ, ℝ) C p ρ φ
          (fun γ => (hsmooth γ).mdifferentiable (by simp)) i z.1)
        (familyTemporalPartitionForm_fixed_all_contMDiff I S C p ρ hsmooth φ i z.1) z.2 := rfl

/-- Actual joint matrix smoothness on every true spatial patch, including
the signed birth parameter; no pointwise-to-uniform regularity leap is used. -/
theorem familyTemporalTransport_contMDiffAt [I.Boundaryless]
    (hφ : φ.IsSubordinate C.baseSet) (i : ι) {z : X × S} (hz : z.1 ∈ C.baseSet i) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun w => (familyTemporalTransport I S hS h0 C p ρ hsmooth φ i w : Matrix2)) z :=
  nonflatMatrixHolonomy_contMDiffAt (I.prod 𝓘(ℝ, ℝ)) _
    (familyIntervalPath_mem_su2 I S hS h0 C p ρ hsmooth φ i)
    (familyIntervalPath_contMDiffAt I S hS h0 C p ρ hsmooth φ hφ i hz)

theorem familyTemporalTransport_initial (i : ι) (x : X) :
    familyTemporalTransport I S hS h0 C p ρ hsmooth φ i (x, ⟨0, h0⟩) = 1 := by
  rw [familyTemporalTransport_eq_openInterval]
  exact openIntervalTransport_initial ..

/-- The precise full-SU2 overlap law, retaining the initial transition and
the chronological left-parallel-column convention. -/
theorem familyTemporalTransport_overlap (i j : ι) (x : X) (t : S) :
    familyTemporalTransport I S hS h0 C p ρ hsmooth φ j (x, t) =
      familyRepresentationTransition C p ρ i j (x, t) *
        familyTemporalTransport I S hS h0 C p ρ hsmooth φ i (x, t) *
        (familyRepresentationTransition C p ρ i j (x, ⟨0, h0⟩))⁻¹ := by
  rw [familyTemporalTransport_eq_openInterval, familyTemporalTransport_eq_openInterval]
  exact openIntervalTransport_gauge S hS h0 _ _ _ _ _ _
    (fun s => familyRepresentationTransition C p ρ i j (x, s))
    (familyTransition_temporal_mdifferentiable C p ρ 𝓘(ℝ, ℝ)
      (fun γ => (hsmooth γ).mdifferentiable (by simp)) i j x)
    (familyTemporalPartitionForm_gauge I 𝓘(ℝ, ℝ) C p ρ φ
      (fun γ => (hsmooth γ).mdifferentiable (by simp)) i j x).symm t.property

end KnotHolonomy.Dots.Development.FlatCorrespondence
