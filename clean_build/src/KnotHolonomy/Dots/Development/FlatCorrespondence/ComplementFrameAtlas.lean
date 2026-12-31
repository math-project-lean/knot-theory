import KnotHolonomy.Dots.Development.GaugeGeometry.ComplementNativeFrame
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameHolonomy

/-!
# Actual native parallel-frame atlas of a smooth flat complement connection

The genuine radial/chart construction supplies every neighborhood and frame.
Totalization outside a frame's own open patch uses the group identity and carries
no off-domain smoothness claim. Actual local regularity and native parallelism
are proved through the true chart germ, then assembled into the existing cover.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle Metric TopologicalSpace ChartedSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- A full SU2 totalization of the actual local coordinate frame. Only the true
open frame neighborhood is subsequently used for differential assertions. -/
def complementFrameGlobalization (K : Representative) (a : Complement K) (r : ℝ)
    (V : ComplementCoordinates → Matrix2)
    (hV : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, V x ∈ SU2) : Complement K → SU2 := by
  classical
  exact fun p => if hp : p ∈ complementFrameNeighborhood K a r then
    ⟨V (extChartAt (𝓡 3) a p), hV _ hp.2⟩ else 1

@[simp] theorem complementFrameGlobalization_of_mem (K : Representative) (a p : Complement K)
    (r : ℝ) (V : ComplementCoordinates → Matrix2)
    (hV : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, V x ∈ SU2)
    (hp : p ∈ complementFrameNeighborhood K a r) :
    (complementFrameGlobalization K a r V hV p : Matrix2) = V (extChartAt (𝓡 3) a p) := by
  simp only [complementFrameGlobalization, dite_eq_left hp]

/-- The full-group totalization retains exactly the genuine local smoothness. -/
theorem complementFrameGlobalization_contMDiffOn (K : Representative) (a : Complement K)
    (r : ℝ) (V : ComplementCoordinates → Matrix2)
    (hV : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, V x ∈ SU2)
    (hreg : ContDiffOn ℝ ∞ V (ball (extChartAt (𝓡 3) a a) r)) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun p => (complementFrameGlobalization K a r V hV p : Matrix2))
      (complementFrameNeighborhood K a r : Set (Complement K)) := by
  have hc : ContMDiffOn (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞ (extChartAt (𝓡 3) a)
      (complementFrameNeighborhood K a r : Set (Complement K)) :=
    (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := a)).mono (fun _ hp => hp.1)
  have hv := hreg.contMDiffOn.comp hc (fun _ hp => hp.2)
  exact hv.congr (fun p hp => complementFrameGlobalization_of_mem K a p r V hV hp)

/-- Actual native parallelism for original A on the true open patch, derived
from the actual chart coefficient PDE and exact original tangent recovery. -/
theorem complementFrameGlobalization_mvfderiv (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K)
    (r : ℝ) (V : ComplementCoordinates → Matrix2)
    (hV : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, V x ∈ SU2)
    (hreg : ContDiffOn ℝ ∞ V (ball (extChartAt (𝓡 3) a a) r))
    (hPDE : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, ∀ u : ComplementCoordinates,
      fderiv ℝ V x u = -(complementChartForm K A a x u * V x))
    (p : Complement K) (hp : p ∈ complementFrameNeighborhood K a r) (u : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q => (complementFrameGlobalization K a r V hV q : Matrix2)) p u =
      -(A p u * (complementFrameGlobalization K a r V hV p : Matrix2)) := by
  have hVa : DifferentiableAt ℝ V (extChartAt (𝓡 3) a p) :=
    ((hreg _ hp.2).contDiffAt (isOpen_ball.mem_nhds hp.2)).differentiableAt (by simp)
  have hchart := (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) hp.1).mdifferentiableAt (by simp)
  have hcomp := congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] Matrix2 => L u)
    (mvfderiv_comp p hVa.mdifferentiableAt hchart)
  rw [mvfderiv_eq_fderiv] at hcomp
  change mvfderiv (𝓡 3) (fun q => V (extChartAt (𝓡 3) a q)) p u =
    fderiv ℝ V (extChartAt (𝓡 3) a p) (chartVelocity K a p u) at hcomp
  have he : (fun q => (complementFrameGlobalization K a r V hV q : Matrix2)) =ᶠ[𝓝 p]
      (fun q => V (extChartAt (𝓡 3) a q)) := by
    filter_upwards [(complementFrameNeighborhood K a r).isOpen.mem_nhds hp] with q hq
    exact complementFrameGlobalization_of_mem K a q r V hV hq
  rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) he, hcomp, hPDE (extChartAt (𝓡 3) a p) hp.2,
    complementChartForm_chartVelocity K A a p (by rw [extChartAt_source]; exact ((mem_complementFrameNeighborhood_iff K a p r).mp hp).1),
    complementFrameGlobalization_of_mem K a p r V hV hp]

/-- Every point has a genuine simply connected native parallel-frame patch.
All analytic and geometric input comes from the actual original flat connection. -/
theorem exists_complement_parallel_frame_patch (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (a : Complement K) :
    ∃ S : Opens (Complement K), a ∈ S ∧ IsSimplyConnected (S : Set (Complement K)) ∧
      ∃ g : Complement K → SU2,
        ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)) S ∧
        ∀ p ∈ S, ∀ u : TangentSpace (𝓡 3) p,
          mvfderiv (𝓡 3) (fun q => (g q : Matrix2)) p u = -(A p u * (g p : Matrix2)) := by
  obtain ⟨r, hr, hrTarget, V, hVreg, hV, hPDE⟩ :=
    exists_complementChart_smooth_SU2_matrixFrame K A hA hreg hflat a
  exact ⟨complementFrameNeighborhood K a r, mem_complementFrameNeighborhood K a r hr,
    complementFrameNeighborhood_simplyConnected K a r hr hrTarget,
    complementFrameGlobalization K a r V hV,
    complementFrameGlobalization_contMDiffOn K a r V hV hVreg,
    complementFrameGlobalization_mvfderiv K A a r V hV hVreg hPDE⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
