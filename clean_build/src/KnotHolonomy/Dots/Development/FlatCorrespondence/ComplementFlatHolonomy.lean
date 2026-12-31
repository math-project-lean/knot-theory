import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFrameAtlas
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameSolutionComparison

/-!
# Actual full SU2 holonomy recovered from a genuine flat complement connection

Every atlas input is constructed from the original smooth su2 tangent form and
its literal complementCurvature equation. The resulting actual covering and
native path-class monodromy yield a genuine representation of the actual based
fundamental group. No presented-group or peripheral identification is supplied.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle TopologicalSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)

/-- The actual connection-dependent open frame domain at each complement point. -/
def complementParallelDomain (a : Complement K) : Opens (Complement K) :=
  (exists_complement_parallel_frame_patch K A hA hreg hflat a).choose

theorem complementParallelDomain_mem (a : Complement K) :
    a ∈ complementParallelDomain K A hA hreg hflat a :=
  (exists_complement_parallel_frame_patch K A hA hreg hflat a).choose_spec.1

theorem complementParallelDomain_simplyConnected (a : Complement K) :
    IsSimplyConnected (complementParallelDomain K A hA hreg hflat a : Set (Complement K)) :=
  (exists_complement_parallel_frame_patch K A hA hreg hflat a).choose_spec.2.1

/-- The actual full SU2 local frame, totalized only to fit the existing cover API. -/
def complementParallelFrame (a : Complement K) : Complement K → SU2 :=
  (exists_complement_parallel_frame_patch K A hA hreg hflat a).choose_spec.2.2.choose

/-- Actual matrix smoothness is asserted exactly on the constructed frame domain. -/
theorem complementParallelFrame_contMDiffOn (a : Complement K) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun p => (complementParallelFrame K A hA hreg hflat a p : Matrix2))
      (complementParallelDomain K A hA hreg hflat a : Set (Complement K)) :=
  (exists_complement_parallel_frame_patch K A hA hreg hflat a).choose_spec.2.2.choose_spec.1

/-- The genuine original native frame PDE, with no separate frame certificate. -/
theorem complementParallelFrame_mvfderiv (a p : Complement K)
    (hp : p ∈ complementParallelDomain K A hA hreg hflat a) (u : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q => (complementParallelFrame K A hA hreg hflat a q : Matrix2)) p u =
      -(A p u * (complementParallelFrame K A hA hreg hflat a p : Matrix2)) :=
  (exists_complement_parallel_frame_patch K A hA hreg hflat a).choose_spec.2.2.choose_spec.2 p hp u

/-- An actual simply connected open cover derived from the smooth flat original A. -/
def complementParallelCover : SimplyConnectedOpenCover (Complement K) (Complement K) where
  baseSet a := complementParallelDomain K A hA hreg hflat a
  isOpen_baseSet a := (complementParallelDomain K A hA hreg hflat a).isOpen
  simplyConnected := complementParallelDomain_simplyConnected K A hA hreg hflat
  indexAt := id
  mem_baseSet_at := complementParallelDomain_mem K A hA hreg hflat

/-- Actual differentiability needed by the generic native covering construction. -/
theorem complementParallelFrame_mdifferentiableAt (a p : Complement K)
    (hp : p ∈ (complementParallelCover K A hA hreg hflat).baseSet a) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun q => (complementParallelFrame K A hA hreg hflat a q : Matrix2)) p :=
  (((complementParallelFrame_contMDiffOn K A hA hreg hflat a) p hp).contMDiffAt
    ((complementParallelDomain K A hA hreg hflat a).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)

/-- The genuine full discrete frame covering constructed from the original flat form. -/
def complementFlatFrameCoverCore :
    FiberBundleCore (Complement K) (Complement K) (DiscretePrimitiveFiber SU2) :=
  parallelFrameCoverCore (E := ComplementCoordinates) (complementParallelCover K A hA hreg hflat)
    A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat)

/-- The original flat connection has an actual full-SU2 representation of the
actual based fundamental group. It is not identified with CPresentation here. -/
def complementFlatHolonomy (b : Complement K) : FundamentalGroup (Complement K) b →* SU2 :=
  parallelFrameHolonomy (E := ComplementCoordinates) (complementParallelCover K A hA hreg hflat)
    A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) b

/-- Actual native path-class transport of the original smooth flat connection. -/
def complementFlatTransport {a b : Complement K} (γ : Path.Homotopic.Quotient a b) : SU2 :=
  parallelFrameTransport (E := ComplementCoordinates) (complementParallelCover K A hA hreg hflat)
    A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) γ

/-- The recovered full transport agrees with every genuine identity-initial
matrix parallel solution along an actual differentiable real complement curve. -/
theorem complementFlatTransport_eq_parallelSolution (γ : C(ℝ, Complement K))
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ) (Q : ℝ → Matrix2)
    (hQ : ∀ t, HasDerivAt Q (-(A (γ t) (realCurveTangent (𝓡 3) γ t) * Q t)) t)
    (hinit : Q 0 = 1) :
    (complementFlatTransport K A hA hreg hflat ⟦frameRealCurvePath γ⟧ : Matrix2) = Q 1 :=
  parallelFrameTransport_eq_parallelSolution (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) hA γ hγ Q hQ hinit

end KnotHolonomy.Dots.Development.FlatCorrespondence
