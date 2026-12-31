import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualFlatClassesAreSeparatedOnEveryFiberOfOneDisk
import KnotHolonomy.ProofExecution20261113.OriginalAUniformDiskTraceGapForcesPhysicalRowSeparation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal NNReal
open KnotHolonomy.Dots.Interface KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (Gauge act)
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
open SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
open OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
open OriginalTheTwoActualFlatClassesAreSeparatedOnEveryFiberOfOneDisk
open OriginalAUniformDiskTraceGapForcesPhysicalRowSeparation

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

/-- The row norm used for the flat comparison takes a difference in the
physical coframe. The retained disk estimate instead reads a single form
on the affine line at parameter -1. -/
private theorem physical_subtraction
    {K : Representative} (ν : ℕ) (A B : SmoothConnection K) (y : Complement K) :
    formRows ν (nativeDifference A B) y = formRows ν A y - formRows ν B y := by
  apply WithLp.ofLp_injective
  funext i
  let v := patchedConeFrame K (ν : ℝ) 1 y i.1
  have heval : (nativeDifference A B).val y v = A.val y v - B.val y v := by
    change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => B.val)
      (fun _ => (-1 : ℝ)) y v = _
    rw [affineTangentForm_apply, Fin.sum_univ_one, neg_smul, one_smul, sub_eq_add_neg]
  change (Real.sqrt 2)⁻¹ • ((nativeDifference A B).val y v i.2.1 i.2.2) =
    (Real.sqrt 2)⁻¹ • (A.val y v i.2.1 i.2.2) -
    (Real.sqrt 2)⁻¹ • (B.val y v i.2.1 i.2.2)
  rw [heval, Matrix.sub_apply, smul_sub]

private theorem preserve_representative
    {K : Representative} (ν : ℕ) (A B : SmoothConnection K)
    (a : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)))
    (ha : ∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
      a y = formRows ν A y - formRows ν B y) :
    ∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
      a y = formRows ν (nativeDifference A B) y := by
  filter_upwards [ha] with y hy
  exact hy.trans (physical_subtraction ν A B y).symm

/-- Trace on one specific slot is invariant even when the two compared
connections use unrelated gauges. -/
private theorem conjugated_trace (q : SU2) (U : Matrix2) :
    Matrix.trace ((q : Matrix2) * U * ((q⁻¹ : SU2) : Matrix2)) = Matrix.trace U := by
  have hcancel : ((q⁻¹ : SU2) : Matrix2) * (q : Matrix2) = 1 := by
    change ((q⁻¹ * q : SU2) : Matrix2) = 1
    simp
  rw [Matrix.trace_mul_comm ((q : Matrix2) * U), ← Matrix.mul_assoc, hcancel,
    Matrix.one_mul]

private theorem read_gauged_slot
    {K : Representative} (G : IntrinsicGenerator K) (i : Fin G.arity)
    (J A₀ : FlatConnection K) (g : Gauge K) (hg : act g J.val = A₀.val)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (Matrix.trace (intrinsicHolonomyTuple G A₀.val z hz i : Matrix2)).re =
      (Matrix.trace (intrinsicHolonomyTuple G J.val z hz i : Matrix2)).re := by
  let i₀ : Fin G.arity := ⟨0, G.arity_pos⟩
  let q := g.val (G.tori.curve i₀ z 0)
  have hslot : intrinsicHolonomyTuple G A₀.val z hz i =
      q * intrinsicHolonomyTuple G J.val z hz i * q⁻¹ := by
    rw [← hg]
    exact congrFun
      (actual_intrinsic_tube_gauge_conjugates_by_one_shared_base G g J.val z hz) i
  rw [hslot]
  exact congrArg Complex.re (conjugated_trace q (intrinsicHolonomyTuple G J.val z hz i))

/-- The sign of the ordered difference depends on the order of the times.
Taking the absolute value recovers the same strictly positive number. -/
private theorem two_labels
    {X : Type*} (R F₀ J₁ J₂ : X)
    (h₁ : J₁ = R ∨ J₁ = F₀) (h₂ : J₂ = R ∨ J₂ = F₀)
    (hne : J₁ ≠ J₂)
    (u v r f : ℝ) (hpos : 0 < r - f)
    (hu : (J₁ = R → u = r) ∧ (J₁ = F₀ → u = f))
    (hv : (J₂ = R → v = r) ∧ (J₂ = F₀ → v = f)) :
    |u - v| = r - f := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hne (h₁.trans h₂.symm)).elim
  · rw [hu.1 h₁, hv.2 h₂, abs_of_pos hpos]
  · rw [abs_sub_comm, hv.1 h₂, hu.2 h₁, abs_of_pos hpos]
  · exact (hne (h₁.trans h₂.symm)).elim

/-- Supply the four matrix readings required by the disk comparison.
The first two gauges have already been applied to the flat connections,
so the remaining conjugations can all be identities. -/
private theorem four_slots
    {K : Representative} (G : IntrinsicGenerator K) (i : Fin G.arity)
    (A₁ A₀₁ A₂ A₀₂ : SmoothConnection K) (E : Set ℂ) (Δ : ℝ) (H : ℂ → ℝ)
    (hgap : ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
      |(Matrix.trace (intrinsicHolonomyTuple G A₀₁ z hz i : Matrix2)).re -
       (Matrix.trace (intrinsicHolonomyTuple G A₀₂ z hz i : Matrix2)).re| = Δ)
    (hmove : ∀ᵐ z ∂volume.restrict E, ∃ hz : ‖z‖ ≤ 1,
      |(Matrix.trace (intrinsicHolonomyTuple G A₁ z hz i : Matrix2)).re -
       (Matrix.trace (intrinsicHolonomyTuple G A₂ z hz i : Matrix2)).re| ≤ H z) :
    ∀ᵐ z ∂volume.restrict E,
      ∃ (hz : ‖z‖ ≤ 1) (j : Fin G.arity) (G₁ G₀₁ G₂ G₀₂ : SU2),
        let T := fun (A : SmoothConnection K) (q : SU2) =>
          (Matrix.trace ((q : Matrix2) * (intrinsicHolonomyTuple G A z hz j : Matrix2) *
            ((q⁻¹ : SU2) : Matrix2))).re
        Δ ≤ |T A₀₁ G₀₁ - T A₀₂ G₀₂| ∧ |T A₁ G₁ - T A₂ G₂| ≤ H z := by
  filter_upwards [hmove] with z hz
  obtain ⟨hd, hm⟩ := hz
  refine ⟨hd, i, 1, 1, 1, 1, ?_⟩
  constructor
  · simpa only [conjugated_trace] using (hgap z hd).ge
  · simpa only [conjugated_trace] using hm

private theorem disk_area :
    0 < volume.real (Metric.closedBall (0 : ℂ) (1/2)) := by
  have hp : 0 < volume (Metric.closedBall (0 : ℂ) (1/2)) :=
    Metric.measure_closedBall_pos (volume : Measure ℂ) 0 (by norm_num)
  have hf : volume (Metric.closedBall (0 : ℂ) (1/2)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  exact ENNReal.toReal_pos hp.ne' hf

/-- One probe for both labels, with the two gauges and both observations
quantified after the choice of the probe. The measured trace motion may
depend on the pair of observations. -/
theorem one_outgoing_disk_separates_both_actual_flat_gauge_orbits :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
    let E := Metric.closedBall (0 : ℂ) (1/2)
    0 < volume.real E ∧
    ∃ (G : IntrinsicGenerator K) (i : Fin G.arity) (b Δ : ℝ),
      0 < b ∧ 0 < Δ ∧ Δ = 2 - 2 * Real.cos β ∧
      (∀ (J A₀ : FlatConnection K) (g : Gauge K),
        act g J.val = A₀.val →
        ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
          let θ := (Matrix.trace (intrinsicHolonomyTuple G A₀.val z hz i : Matrix2)).re
          (J = R → θ = 2) ∧ (J = F₀ → θ = 2 * Real.cos β)) ∧
      ∀ A₁ A₂ : SmoothConnection K,
      ∀ (J₁ J₂ A₀₁ A₀₂ : FlatConnection K) (g₁ g₂ : Gauge K),
        (J₁ = R ∨ J₁ = F₀) → (J₂ = R ∨ J₂ = F₀) →
        act g₁ J₁.val = A₀₁.val → act g₂ J₂.val = A₀₂.val →
      ∀ a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₁ y = formRows ν A₁ y - formRows ν A₀₁.val y) →
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₂ y = formRows ν A₂ y - formRows ν A₀₂.val y) →
      ∀ H : ℂ → ℝ, IntegrableOn H E volume →
        (∀ᵐ z ∂volume.restrict E, ∃ hz : ‖z‖ ≤ 1,
          |(Matrix.trace (intrinsicHolonomyTuple G A₁ z hz i : Matrix2)).re -
           (Matrix.trace (intrinsicHolonomyTuple G A₂ z hz i : Matrix2)).re| ≤ H z) →
        J₁ ≠ J₂ →
          Δ * volume.real E ≤
            16 * b * Real.sqrt (volume.real E) * (‖a₁‖ + ‖a₂‖) + ∫ z in E, H z := by
  intro m hm x hx ν ell hν hell K R F₀ hR hF β E
  obtain ⟨_, hΔ, ε, _, _, a, T, hT⟩ :=
    the_two_actual_flat_classes_are_separated_on_every_fiber_of_one_disk
      m hm x hx ν ell hν hell
  let G := traceDiskTorus T actualConstantNormalizedDiskForm
  let i : Fin G.arity := (0 : Fin 1)
  let Δ := 2 - 2 * Real.cos β
  have hΔpos : 0 < Δ := hΔ
  obtain ⟨_, _, _, _, _, hread⟩ := hT
  obtain ⟨_, _, hflat⟩ := hread R F₀ hR hF
  have hbase (z : ℂ) (hz : ‖z‖ ≤ 1) :
      (Matrix.trace (intrinsicHolonomyTuple G R.val z hz i : Matrix2)).re = 2 ∧
      (Matrix.trace (intrinsicHolonomyTuple G F₀.val z hz i : Matrix2)).re =
        2 * Real.cos β := by
    obtain ⟨_, _, _, _, h₁, h₂, _⟩ := hflat z hz
    exact ⟨h₁, h₂⟩
  have hlabels (J A₀ : FlatConnection K) (g : Gauge K)
      (hg : act g J.val = A₀.val) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      let θ := (Matrix.trace (intrinsicHolonomyTuple G A₀.val z hz i : Matrix2)).re
      (J = R → θ = 2) ∧ (J = F₀ → θ = 2 * Real.cos β) := by
    intro θ
    have he := read_gauged_slot G i J A₀ g hg z hz
    constructor
    · intro hJ
      apply he.trans
      rw [hJ]
      exact (hbase z hz).1
    · intro hJ
      apply he.trans
      rw [hJ]
      exact (hbase z hz).2
  obtain ⟨b, hb, _, hphysical⟩ :=
    a_uniform_disk_trace_gap_forces_physical_row_separation K G ν hν
  refine ⟨disk_area, G, i, b, Δ, hb, hΔpos, rfl, hlabels, ?_⟩
  intro A₁ A₂ J₁ J₂ A₀₁ A₀₂ g₁ g₂ h₁ h₂ hg₁ hg₂ a₁ a₂ ha₁ ha₂ H hH hmove hne
  have hgap (z : ℂ) (hz : ‖z‖ ≤ 1) :
      |(Matrix.trace (intrinsicHolonomyTuple G A₀₁.val z hz i : Matrix2)).re -
       (Matrix.trace (intrinsicHolonomyTuple G A₀₂.val z hz i : Matrix2)).re| = Δ :=
    two_labels R F₀ J₁ J₂ h₁ h₂ hne _ _ 2 (2 * Real.cos β) hΔpos
      (hlabels J₁ A₀₁ g₁ hg₁ z hz) (hlabels J₂ A₀₂ g₂ hg₂ z hz)
  have hslots := four_slots G i A₁ A₀₁.val A₂ A₀₂.val E Δ H hgap hmove
  have ha₁' := preserve_representative ν A₁ A₀₁.val a₁ ha₁
  have ha₂' := preserve_representative ν A₂ A₀₂.val a₂ ha₂
  have hE : E ⊆ Metric.closedBall (0 : ℂ) 1 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  exact (hphysical A₁ A₀₁.val A₂ A₀₂.val a₁ a₂ ha₁' ha₂' E
    measurableSet_closedBall hE Δ H hΔpos.le hH hslots).1

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
    let E := Metric.closedBall (0 : ℂ) (1/2)
    0 < volume.real E ∧
    ∃ (G : IntrinsicGenerator K) (i : Fin G.arity) (b Δ : ℝ),
      0 < b ∧ 0 < Δ ∧ Δ = 2 - 2 * Real.cos β ∧
      (∀ (J A₀ : FlatConnection K) (g : Gauge K),
        act g J.val = A₀.val →
        ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
          let θ := (Matrix.trace (intrinsicHolonomyTuple G A₀.val z hz i : Matrix2)).re
          (J = R → θ = 2) ∧ (J = F₀ → θ = 2 * Real.cos β)) ∧
      ∀ A₁ A₂ : SmoothConnection K,
      ∀ (J₁ J₂ A₀₁ A₀₂ : FlatConnection K) (g₁ g₂ : Gauge K),
        (J₁ = R ∨ J₁ = F₀) → (J₂ = R ∨ J₂ = F₀) →
        act g₁ J₁.val = A₀₁.val → act g₂ J₂.val = A₀₂.val →
      ∀ a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₁ y = formRows ν A₁ y - formRows ν A₀₁.val y) →
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₂ y = formRows ν A₂ y - formRows ν A₀₂.val y) →
      ∀ H : ℂ → ℝ, IntegrableOn H E volume →
        (∀ᵐ z ∂volume.restrict E, ∃ hz : ‖z‖ ≤ 1,
          |(Matrix.trace (intrinsicHolonomyTuple G A₁ z hz i : Matrix2)).re -
           (Matrix.trace (intrinsicHolonomyTuple G A₂ z hz i : Matrix2)).re| ≤ H z) →
        J₁ ≠ J₂ →
          Δ * volume.real E ≤
            16 * b * Real.sqrt (volume.real E) * (‖a₁‖ + ‖a₂‖) + ∫ z in E, H z := one_outgoing_disk_separates_both_actual_flat_gauge_orbits

end KnotHolonomy.ProofExecution20261113.OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits
