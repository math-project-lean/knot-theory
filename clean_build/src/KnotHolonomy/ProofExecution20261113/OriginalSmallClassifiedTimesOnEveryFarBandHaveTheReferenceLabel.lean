import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyForcesTheSameOutgoingFlatClassAtEveryTwoGoodTimes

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

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
open OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

attribute [local instance] LieRing.ofAssociativeRing

open OriginalSmallEnergyForcesTheSameOutgoingFlatClassAtEveryTwoGoodTimes

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallClassifiedTimesOnEveryFarBandHaveTheReferenceLabel

universe u

section Propagation

variable {ι : Type*} {r : ℝ} {Mark : ℝ → ι → Prop}

/-- A comparison on ordered intervals also works in either order, including
two different presentations of a single marked time. -/
private theorem compare_nearby
    (step : ∀ l u : ℝ, r ≤ l → l ≤ u → u ≤ l + 2 →
      ∀ J H, Mark l J → Mark u H → J = H)
    (t z : ℝ) (ht : r ≤ t) (hz : r ≤ z) (hd : |z - t| ≤ 2)
    (J H : ι) (hj : Mark t J) (hh : Mark z H) :
    J = H := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hd
  rcases le_total t z with h | h
  · exact step t z ht h (by linarith) J H hj hh
  · exact (step z t hz h (by linarith) H J hh hj).symm

/-- The induction starts at the given marked time t. In the successor case
only the last unit interval of the old range needs a new witness. -/
private theorem compare_through_bands
    (step : ∀ l u : ℝ, r ≤ l → l ≤ u → u ≤ l + 2 →
      ∀ J H, Mark l J → Mark u H → J = H)
    (bands : ∀ s ≥ r, ∃ y ∈ Ioc s (s+1), ∃ I, Mark y I)
    (t : ℝ) (ht : r ≤ t) (J : ι) (hj : Mark t J) (n : ℕ) :
    ∀ z : ℝ, t ≤ z → z ≤ t + (n : ℝ) + 1 → ∀ H, Mark z H → J = H := by
  induction n with
  | zero =>
    intro z htz hz H hh
    rw [Nat.cast_zero] at hz
    exact step t z ht htz (by linarith) J H hj hh
  | succ n ih =>
    intro z htz hz H hh
    rw [Nat.cast_succ] at hz
    by_cases hshort : z ≤ t + (n : ℝ) + 1
    · exact ih z htz hshort H hh
    have ht₀ : t ≤ t + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    obtain ⟨y, hy, I, hi⟩ := bands (t + n) (ht.trans ht₀)
    obtain ⟨hy₁, hy₂⟩ := hy
    have hty := ht₀.trans hy₁.le
    have hJI := ih y hty hy₂ I hi
    have hIH := step y z (ht.trans hty) (hy₂.trans (lt_of_not_ge hshort).le)
      (by linarith) I H hi hh
    exact hJI.trans hIH

/-- This argument compares two arbitrary marked times, without needing a
sequence of chosen points, nor any reference label in the first band. -/
private theorem compare_forward
    (step : ∀ l u : ℝ, r ≤ l → l ≤ u → u ≤ l + 2 →
      ∀ J H, Mark l J → Mark u H → J = H)
    (bands : ∀ s ≥ r, ∃ y ∈ Ioc s (s+1), ∃ I, Mark y I)
    (t z : ℝ) (ht : r ≤ t) (htz : t ≤ z)
    (J H : ι) (hj : Mark t J) (hh : Mark z H) :
    J = H := by
  obtain ⟨n, hn⟩ := exists_nat_gt (z - t)
  exact compare_through_bands step bands t ht J hj n z htz (by linarith) H hh

/-- A cofinal family suffices. The reference witness is sought only after
the time at which one wants to determine the label. -/
private theorem return_to_reference
    (R : ι)
    (step : ∀ l u : ℝ, r ≤ l → l ≤ u → u ≤ l + 2 →
      ∀ J H, Mark l J → Mark u H → J = H)
    (bands : ∀ s ≥ r, ∃ y ∈ Ioc s (s+1), ∃ I, Mark y I)
    (far : ∀ s ≥ r, ∃ z ≥ s, Mark z R) :
    ∀ t ≥ r, ∀ J, Mark t J → J = R := by
  intro t ht J hj
  obtain ⟨z, htz, hh⟩ := far t ht
  exact compare_forward step bands t z ht htz J R hj hh

/-- Existence is asserted on each band. Uniqueness concerns the label,
never the gauge, the representative, or the time. -/
private theorem reference_on_subtails
    (R : ι)
    (bands : ∀ s ≥ r, ∃ y ∈ Ioc s (s+1), ∃ I, Mark y I)
    (allLabels : ∀ t ≥ r, ∀ J, Mark t J → J = R) :
    ∀ b ≥ r,
      (∀ t ≥ b, ∀ J, Mark t J → J = R) ∧
      (∀ s ≥ b, (∃ t ∈ Ioc s (s+1), Mark t R) ∧
        ∃! J, ∃ t ∈ Ioc s (s+1), Mark t J) := by
  intro b hb
  refine ⟨fun t ht => allLabels t (hb.trans ht), ?_⟩
  intro s hs
  have hrs := hb.trans hs
  obtain ⟨t, ht, J, hj⟩ := bands s hrs
  have he := allLabels t (hrs.trans ht.1.le) J hj
  have hR : Mark t R := he ▸ hj
  refine ⟨⟨t, ht, hR⟩, R, ⟨t, ht, hR⟩, ?_⟩
  rintro H ⟨z, hz, hh⟩
  exact allLabels z (hrs.trans hz.1.le) H hh

end Propagation

theorem small_classified_times_on_every_far_band_have_the_reference_label :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∃ ε : ℝ, 0 < ε ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      let Aout : ∀ t : ℝ, 1 < t → SmoothConnection K := fun t ht =>
        R₁.connection true ⟨t, zero_lt_one.trans ht⟩ ht
      ∀ r E : ℝ, 2 ≤ r → 0 < E → E < ε →
      let T : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
        {y | r ≤ y.2.val}
      let Tail := (∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure) ≤ ENNReal.ofReal E
      let Windows := (∀ (l u : ℝ), r ≤ l → l ≤ u → u ≤ l + 2 →
        let W : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
          {y | y.2.val ∈ Icc l u}
        (∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
          ∂S.measure) ≤ ENNReal.ofReal E)
      let μ := patchedConeMeasure K (ν : ℝ)
      let Mark := fun (t : ℝ) (J : FlatConnection K) =>
        ∃ ht : 1 < t, (J = R ∨ J = F₀) ∧
          ∃ (A₀ : FlatConnection K) (g : Gauge K), act g J.val = A₀.val ∧
          ∃ a' : Lp Triples 2 μ,
            (∀ᵐ y ∂μ, a' y = formRows ν (Aout t ht) y - formRows ν A₀.val y) ∧
            ‖a'‖ ≤ 1 * Real.sqrt E
      let Result :=
        (∀ t z : ℝ, r ≤ t → r ≤ z → |z - t| ≤ 2 →
          ∀ J H, Mark t J → Mark z H → J = H) ∧
        ((∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ J, Mark t J) →
         (∀ s ≥ r, ∃ t ≥ s, Mark t R) →
         (∀ t ≥ r, ∀ J, Mark t J → J = R) ∧
         ∀ b ≥ r,
           (∀ t ≥ b, ∀ J, Mark t J → J = R) ∧
           (∀ s ≥ b, (∃ t ∈ Ioc s (s+1), Mark t R) ∧
             ∃! J, ∃ t ∈ Ioc s (s+1), Mark t J))
      (Windows → Result) ∧ (Tail → Windows ∧ Result) := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  obtain ⟨c, hc, hL⟩ :=
    small_energy_forces_the_same_outgoing_flat_class_at_every_two_good_times
      m hm x hx ν ell hν hell R F₀ hR hF S hG
  obtain ⟨ε, hε, hpair⟩ := hL 1 zero_lt_one
  refine ⟨c, hc, ε, hε, ?_⟩
  intro a A F hProto R₁ Aout r E hr he hlt T Tail Windows μ Mark Result
  have fromWindows : Windows → Result := by
    intro hmass
    have step : ∀ l u : ℝ, r ≤ l → l ≤ u → u ≤ l + 2 →
        ∀ J H, Mark l J → Mark u H → J = H := by
      intro l u hl hlu hw J H hj hh
      obtain ⟨ht₁, hJ, A₀₁, g₁, hg₁, a₁, ha₁, hb₁⟩ := hj
      obtain ⟨ht₂, hH, A₀₂, g₂, hg₂, a₂, ha₂, hb₂⟩ := hh
      have hleft : l ∈ Icc l u := ⟨le_rfl, hlu⟩
      have hright : u ∈ Icc l u := ⟨hlu, le_rfl⟩
      exact hpair a A F hProto R₁ l u (hr.trans hl) hlu hw E he.le hlt
        (hmass l u hl hlu hw) l hleft u hright
        J H A₀₁ A₀₂ g₁ g₂ hJ hH hg₁ hg₂ a₁ a₂ ha₁ ha₂ hb₁ hb₂
    refine ⟨compare_nearby step, ?_⟩
    intro bands far
    have hall := return_to_reference R step bands far
    exact ⟨hall, reference_on_subtails R bands hall⟩
  refine ⟨fromWindows, ?_⟩
  intro htail
  have hmass : Windows := by
    intro l u hl _ _ W
    have inclusion : W ⊆ T := by
      rintro q ⟨y, hy, rfl⟩
      have htime : y.2.val ∈ Icc l u := hy
      exact ⟨y, hl.trans htime.1, rfl⟩
    calc
      _ ≤ ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
            ∂S.measure := lintegral_mono_set inclusion
      _ ≤ ENNReal.ofReal E := htail
  exact ⟨hmass, fromWindows hmass⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∃ ε : ℝ, 0 < ε ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      let Aout : ∀ t : ℝ, 1 < t → SmoothConnection K := fun t ht =>
        R₁.connection true ⟨t, zero_lt_one.trans ht⟩ ht
      ∀ r E : ℝ, 2 ≤ r → 0 < E → E < ε →
      let T : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
        {y | r ≤ y.2.val}
      let Tail := (∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure) ≤ ENNReal.ofReal E
      let Windows := (∀ (l u : ℝ), r ≤ l → l ≤ u → u ≤ l + 2 →
        let W : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
          {y | y.2.val ∈ Icc l u}
        (∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
          ∂S.measure) ≤ ENNReal.ofReal E)
      let μ := patchedConeMeasure K (ν : ℝ)
      let Mark := fun (t : ℝ) (J : FlatConnection K) =>
        ∃ ht : 1 < t, (J = R ∨ J = F₀) ∧
          ∃ (A₀ : FlatConnection K) (g : Gauge K), act g J.val = A₀.val ∧
          ∃ a' : Lp Triples 2 μ,
            (∀ᵐ y ∂μ, a' y = formRows ν (Aout t ht) y - formRows ν A₀.val y) ∧
            ‖a'‖ ≤ 1 * Real.sqrt E
      let Result :=
        (∀ t z : ℝ, r ≤ t → r ≤ z → |z - t| ≤ 2 →
          ∀ J H, Mark t J → Mark z H → J = H) ∧
        ((∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ J, Mark t J) →
         (∀ s ≥ r, ∃ t ≥ s, Mark t R) →
         (∀ t ≥ r, ∀ J, Mark t J → J = R) ∧
         ∀ b ≥ r,
           (∀ t ≥ b, ∀ J, Mark t J → J = R) ∧
           (∀ s ≥ b, (∃ t ∈ Ioc s (s+1), Mark t R) ∧
             ∃! J, ∃ t ∈ Ioc s (s+1), Mark t J))
      (Windows → Result) ∧ (Tail → Windows ∧ Result) := small_classified_times_on_every_far_band_have_the_reference_label.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmallClassifiedTimesOnEveryFarBandHaveTheReferenceLabel
