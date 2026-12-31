import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots

universe u

private abbrev JetBase := EuclideanSpace ℝ (Fin 3)

private abbrev JetValues := PiLp 2 (fun _ : Fin 4 => JetBase)

private abbrev JetLp (μ : Measure JetBase) := Lp JetValues 2 μ

private def readSlot {μ : Measure JetBase}
    (w : Fin 4 → JetLp μ) (p : JetBase) (i : Fin 4) (j : Fin 3) : Quaternion ℝ :=
  ⟨w 0 p i j, w 1 p i j, w 2 p i j, w 3 p i j⟩

private def insertRows {μ : Measure JetBase}
    (a : Fin 3 → JetLp μ) : Fin 4 → JetLp μ :=
  Fin.cases (motive := fun _ : Fin 4 => JetLp μ) 0 a

private def readPureSlot {μ : Measure JetBase}
    (a : Fin 3 → JetLp μ) (p : JetBase) (i : Fin 4) (j : Fin 3) : Quaternion ℝ :=
  ⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩

private def curvatureOfSlots (row : Fin 4 → Fin 3 → Quaternion ℝ) (i j : Fin 3) :
    Quaternion ℝ :=
  row i.succ j - row j.succ i + (row 0 i * row 0 j - row 0 j * row 0 i)

/-- One a.e. equality of representatives controls every coordinate of the inserted real row. -/
private theorem inserted_rows_read_pure {μ : Measure JetBase} (a : Fin 3 → JetLp μ) :
    ∀ᵐ p ∂μ, ∀ (i : Fin 4) (j : Fin 3),
      readSlot (insertRows a) p i j = readPureSlot a p i j := by
  filter_upwards [Lp.coeFn_zero JetValues 2 μ] with p hp
  intro i j
  have hcoord : (0 : JetLp μ) p i j = 0 :=
    congrArg (fun v : JetValues => v i j) hp
  change
    (⟨(0 : JetLp μ) p i j, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Quaternion ℝ) =
      ⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩
  rw [hcoord]

private theorem real_value_slot_zero {μ : Measure JetBase} (z : Fin 4 → JetLp μ)
    (h : ∀ᵐ p ∂μ, ∀ j : Fin 3, (readSlot z p 0 j).re = 0) :
    ∀ᵐ p ∂μ, z 0 p 0 = 0 := by
  filter_upwards [h] with p hp
  apply PiLp.ext
  intro j
  exact hp j

private theorem rows_eq_inserted_of_zero {μ : Measure JetBase} (z : Fin 4 → JetLp μ)
    (h : z 0 = 0) : z = insertRows (fun i => z i.succ) := by
  funext k
  exact Fin.cases (motive := fun k => z k = insertRows (fun i => z i.succ) k)
    h (fun _ => rfl) k

private theorem curvature_of_value_and_derivative
    (row : Fin 4 → Fin 3 → Quaternion ℝ)
    (value : Fin 3 → Quaternion ℝ)
    (derivative : Fin 3 → Fin 3 → Quaternion ℝ)
    (hvalue : ∀ j, row 0 j = value j)
    (hderivative : ∀ i j, row i.succ j = derivative i j)
    (i j : Fin 3) :
    curvatureOfSlots row i j =
      derivative i j - derivative j i + (value i * value j - value j * value i) := by
  simp only [curvatureOfSlots, hvalue, hderivative]


theorem the_actual_zeroth_row_vanishes_and_the_three_imaginary_jets_satisfy_the_ordered_curvature_equation :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    let inj := fun (a : Fin 3 → H) =>
      Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let im := fun (z : Fin 4 → H) (i : Fin 3) => z i.succ
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    (∀ z ∈ closure Z, (∀ᵐ p ∂μ, z p 0 = 0) → z = 0) →
    (let V₁ := Fin 3 → Quaternion ℝ
    let F := fun (A : V₁) (dA : Fin 3 → V₁) (i j : Fin 3) =>
      dA i j - dA j i + (A i * A j - A j * A i)
    let act₀ := fun (u : Quaternion ℝ) (du A : V₁) (i : Fin 3) =>
      (u * A i - du i) * star u
    ∀ (u : Quaternion ℝ) (du A : V₁) (ddu dA : Fin 3 → V₁),
      Quaternion.normSq u = 1 →
      (∀ i, (du i * star u).re = 0) →
      (∀ i, (A i).re = 0) →
      (∀ i j, ddu i j = ddu j i) →
      let a := act₀ u du A
      let da := fun i j =>
        (du i * A j + u * dA i j - ddu i j) * star u + (u * A j - du j) * star (du i)
      (∀ i, (a i).re = 0 ∧ du i = u * A i - a i * u) ∧
      (∀ i j, F a da i j * u = u * F A dA i j ∧
        F a da i j = u * F A dA i j * star u ∧
        Quaternion.normSq (F a da i j) = Quaternion.normSq (F A dA i j) ∧
        ‖F a da i j‖ = ‖F A dA i j‖)) →
    ∀ (x : Fin 4 → Y₀) (a : Fin 3 → H) (z : Fin 4 → H), z 0 ∈ closure Z →
      (∀ᵐ p ∂μ, Quaternion.normSq (val x p) = 1 ∧
        (∀ i, (dx x p i * star (val x p)).re = 0) ∧
        (∀ i j : Fin 3, slot (d x) p i.succ j = slot (d x) p j.succ i)) →
      (∀ᵐ p ∂μ, ∀ j : Fin 3,
        slot z p 0 j = (val x p * slot (inj a) p 0 j - dx x p j) * star (val x p) ∧
        ∀ i : Fin 3, slot z p i.succ j =
          (dx x p i * slot (inj a) p 0 j + val x p * slot (inj a) p i.succ j -
            slot (d x) p i.succ j) * star (val x p) +
          (val x p * slot (inj a) p 0 j - dx x p j) * star (dx x p i)) →
      z 0 = 0 ∧ z = inj (im z) ∧
      ∀ᵐ p ∂μ, ∀ j : Fin 3,
        A (im z) p 0 j = (val x p * A a p 0 j - dx x p j) * star (val x p) ∧
        dx x p j = val x p * A a p 0 j - A (im z) p 0 j * val x p ∧
        ∀ i : Fin 3, curv (im z) p i j = val x p * curv a p i j * star (val x p) ∧
          ‖curv (im z) p i j‖ = ‖curv a p i j‖ := by
  intro E e V jet B μ H K X ext Z Q₀ quat Y₀ val slot dx d inj im A curv
    faithful algebra x a z hz hunit hrows

  have hinput : ∀ᵐ p ∂μ, ∀ (i : Fin 4) (j : Fin 3),
      slot (inj a) p i j = A a p i j :=
    inserted_rows_read_pure a

  -- Apply the ordered pointwise law to the actual values and both derivative slots.
  have hpointwise : ∀ᵐ p ∂μ, ∀ j : Fin 3,
      (slot z p 0 j).re = 0 ∧
      slot z p 0 j = (val x p * A a p 0 j - dx x p j) * star (val x p) ∧
      dx x p j = val x p * A a p 0 j - slot z p 0 j * val x p ∧
      ∀ i : Fin 3,
        curvatureOfSlots (slot z p) i j = val x p * curv a p i j * star (val x p) ∧
        ‖curvatureOfSlots (slot z p) i j‖ = ‖curv a p i j‖ := by
    filter_upwards [hunit, hrows, hinput] with p hp hrow hread
    let value : Fin 3 → Quaternion ℝ := fun j =>
      (val x p * A a p 0 j - dx x p j) * star (val x p)
    let derivative : Fin 3 → Fin 3 → Quaternion ℝ := fun i j =>
      (dx x p i * A a p 0 j + val x p * A a p i.succ j - slot (d x) p i.succ j) *
        star (val x p) + (val x p * A a p 0 j - dx x p j) * star (dx x p i)

    have hvalue : ∀ j, slot z p 0 j = value j := by
      intro j
      simpa only [hread 0 j, value] using (hrow j).1
    have hderivative : ∀ i j, slot z p i.succ j = derivative i j := by
      intro i j
      simpa only [hread 0 j, hread i.succ j, derivative] using (hrow j).2 i
    obtain ⟨hvalues, hcurvatures⟩ :=
      algebra (val x p) (dx x p) (A a p 0)
        (fun i j => slot (d x) p i.succ j) (fun i j => A a p i.succ j)
        hp.1 hp.2.1 (fun _ => rfl) hp.2.2

    intro j
    refine ⟨?_, hvalue j, ?_, ?_⟩
    · rw [hvalue j]
      exact (hvalues j).1
    · rw [hvalue j]
      exact (hvalues j).2
    · intro i
      rw [curvature_of_value_and_derivative (slot z p) value derivative hvalue hderivative i j]
      exact ⟨(hcurvatures i j).2.1, (hcurvatures i j).2.2.2⟩

  -- Faithfulness turns the vanished value slot into equality of the full Lp jet.
  have hpure : ∀ᵐ p ∂μ, ∀ j : Fin 3, (slot z p 0 j).re = 0 :=
    hpointwise.mono fun p hp j => (hp j).1
  have hzero : z 0 = 0 :=
    faithful (z 0) hz (real_value_slot_zero z hpure)
  have hsplit : z = inj (im z) :=
    rows_eq_inserted_of_zero z hzero

  -- Read the same representative on both sides of the Lp row identity.
  have himaginary : ∀ᵐ p ∂μ, ∀ (i : Fin 4) (j : Fin 3),
      slot z p i j = A (im z) p i j := by
    have hread : ∀ᵐ p ∂μ, ∀ (i : Fin 4) (j : Fin 3),
        slot (inj (im z)) p i j = A (im z) p i j :=
      inserted_rows_read_pure (im z)
    filter_upwards [hread] with p hp
    intro i j
    exact (congrArg (fun w => slot w p i j) hsplit).trans (hp i j)

  refine ⟨hzero, hsplit, ?_⟩
  filter_upwards [hpointwise, himaginary] with p hp hread
  intro j
  obtain ⟨_, hvalue, htransport, hcurvature⟩ := hp j
  refine ⟨(hread 0 j).symm.trans hvalue, ?_, ?_⟩
  · rw [← hread 0 j]
    exact htransport
  · intro i
    have hcurvatureRead : curvatureOfSlots (slot z p) i j = curv (im z) p i j := by
      simp only [curvatureOfSlots, hread, curv]
    rw [← hcurvatureRead]
    exact hcurvature i

end KnotHolonomy.ProofExecution20261113.TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots

