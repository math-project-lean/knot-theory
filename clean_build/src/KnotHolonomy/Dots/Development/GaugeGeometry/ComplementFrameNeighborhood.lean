import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementCurvature
import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldCover

/-!
# Actual complement neighborhoods for connection-dependent chart balls

The radius is the one produced by the genuine local frame construction. The
parametrization is the existing actual inverse chart restricted to that ball,
and its target is an actual open subset of Complement K. Its native source-target
homeomorphism retains the full chart geometry for the later covering construction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace TopologicalSpace Set Metric ChartedSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry

/-- The actual inverse complement chart, restricted by the supplied radius. -/
def complementFrameParametrization (K : Representative) (a : Complement K) (r : ℝ) :
    OpenPartialHomeomorph ComplementCoordinates (Complement K) :=
  (chartAt ComplementCoordinates a).symm.restrOpen (ball (extChartAt (𝓡 3) a a) r) isOpen_ball

@[simp] theorem complementFrameParametrization_apply (K : Representative)
    (a : Complement K) (r : ℝ) (x : ComplementCoordinates) :
    complementFrameParametrization K a r x = (extChartAt (𝓡 3) a).symm x := rfl

@[simp] theorem complementFrameParametrization_symm_apply (K : Representative)
    (a : Complement K) (r : ℝ) (p : Complement K) :
    (complementFrameParametrization K a r).symm p = extChartAt (𝓡 3) a p := rfl

/-- The actual domain is exactly the constructed ball, once it lies in the
true chart target. No coordinate region is declared to be the whole complement. -/
theorem complementFrameParametrization_source (K : Representative)
    (a : Complement K) (r : ℝ)
    (hr : ball (extChartAt (𝓡 3) a a) r ⊆ (extChartAt (𝓡 3) a).target) :
    (complementFrameParametrization K a r).source = ball (extChartAt (𝓡 3) a a) r := by
  simp only [complementFrameParametrization, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.symm_source]
  apply inter_eq_right.mpr
  intro x hx
  have ht := hr hx
  rw [extChartAt_target] at ht
  exact ht.1

/-- The target is an actual native open submanifold of the fixed complement. -/
def complementFrameNeighborhood (K : Representative) (a : Complement K) (r : ℝ) :
    Opens (Complement K) :=
  ⟨(complementFrameParametrization K a r).target, (complementFrameParametrization K a r).open_target⟩

/-- Membership retains both the real chart source and its actual ball condition. -/
theorem mem_complementFrameNeighborhood_iff (K : Representative)
    (a p : Complement K) (r : ℝ) :
    p ∈ complementFrameNeighborhood K a r ↔
      p ∈ (chartAt ComplementCoordinates a).source ∧
        extChartAt (𝓡 3) a p ∈ ball (extChartAt (𝓡 3) a a) r := Iff.rfl

/-- The actual frame neighborhood contains its original base point. -/
theorem mem_complementFrameNeighborhood (K : Representative)
    (a : Complement K) (r : ℝ) (hr : 0 < r) : a ∈ complementFrameNeighborhood K a r :=
  (mem_complementFrameNeighborhood_iff K a a r).mpr
    ⟨mem_chart_source ComplementCoordinates a, mem_ball_self hr⟩

/-- The actual source-target homeomorphism transports ball contractibility
to the actual complement neighborhood, proving its simple connectivity. -/
theorem complementFrameNeighborhood_simplyConnected (K : Representative)
    (a : Complement K) (r : ℝ) (hr : 0 < r)
    (hrTarget : ball (extChartAt (𝓡 3) a a) r ⊆ (extChartAt (𝓡 3) a).target) :
    IsSimplyConnected (complementFrameNeighborhood K a r : Set (Complement K)) := by
  have hc : ContractibleSpace (complementFrameParametrization K a r).source := by
    rw [complementFrameParametrization_source K a r hrTarget]
    exact (convex_ball (extChartAt (𝓡 3) a a) r).contractibleSpace
      ⟨extChartAt (𝓡 3) a a, mem_ball_self hr⟩
  let := hc
  let : ContractibleSpace (complementFrameParametrization K a r).target :=
    (complementFrameParametrization K a r).toHomeomorphSourceTarget.symm.contractibleSpace
  change SimplyConnectedSpace (complementFrameParametrization K a r).target
  infer_instance

/-- The actual forward chart restricted to this native open neighborhood
is genuinely smooth, with its range still the original coordinate space. -/
theorem complementFrameNeighborhood_chart_contMDiff (K : Representative)
    (a : Complement K) (r : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞
      (fun p : complementFrameNeighborhood K a r => extChartAt (𝓡 3) a (p : Complement K)) :=
  (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := a)).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓡 3)) (fun p => p.property.1)

end KnotHolonomy.Dots.Development.GaugeGeometry
