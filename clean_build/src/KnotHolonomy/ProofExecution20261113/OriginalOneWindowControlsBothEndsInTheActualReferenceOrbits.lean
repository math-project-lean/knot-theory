import KnotHolonomy.ProofExecution20261113.OriginalSmallHeightTailsFixAllOutgoingClassificationsAtOnce


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 680000000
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
set_option linter.style.haveILetI false

open OriginalSmallHeightTailsFixAllOutgoingClassificationsAtOnce

namespace KnotHolonomy.ProofExecution20261113.OriginalOneWindowControlsBothEndsInTheActualReferenceOrbits

universe u

private theorem square_of_actual_rows {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : X → V} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

/-- Nonnegative slice constants allow a zero constant at either end.
An enlarged constant is used only for choosing the common threshold. -/
private theorem bound_with_larger_constant
    {C D b : ℝ} (hC : 0 ≤ C) (hle : C ≤ D) (hb : 0 ≤ b) :
    (2 * C)^2 * b ≤ (2 * D)^2 * b := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hle' : 2 * C ≤ 2 * D := mul_le_mul_of_nonneg_left hle h2
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg h2 hC) hle' 2) hb

/-- The evaluated norm uses the original constant, including when either
factor in the upper bound vanishes. -/
private theorem actual_row_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (C : ℝ) (hC : 0 ≤ C) (U : Lp Triples 2 μ) (v : X → Triples)
    (hv : MemLp v 2 μ)
    (hcost : (∫ y, ‖v y‖^2 ∂μ) ≤ (2 * C)^2 * ‖U‖^2) :
    ∃ a' : Lp Triples 2 μ, (∀ᵐ y ∂μ, a' y = v y) ∧
      ‖a'‖^2 = (∫ y, ‖v y‖^2 ∂μ) ∧ ‖a'‖ ≤ 2 * C * ‖U‖ := by
  have hs := square_of_actual_rows hv
  refine ⟨hv.toLp v, hv.coeFn_toLp, hs, ?_⟩
  have hnonneg : 0 ≤ 2 * C * ‖U‖ :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (norm_nonneg _)
  have hsq : ‖hv.toLp v‖^2 ≤ (2 * C * ‖U‖)^2 := by
    rw [mul_pow]
    exact hs.le.trans hcost
  calc
    _ = Real.sqrt (‖hv.toLp v‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 * C * ‖U‖)^2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq hnonneg

private theorem reference_row_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E C η : ℝ} {U a' : Lp Triples 2 μ} {I : ℝ}
    (hbudget : (2 * C)^2 * η ≤ E)
    (hsmall : ‖U‖^2 ≤ η) (heq : ‖a'‖^2 = I)
    (hint : I ≤ (2 * C)^2 * ‖U‖^2) :
    ‖a'‖ ≤ Real.sqrt E := by
  have hsq : ‖a'‖^2 ≤ E := by
    calc
      _ = I := heq
      _ ≤ (2 * C)^2 * ‖U‖^2 := hint
      _ ≤ (2 * C)^2 * η := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ ≤ E := hbudget
  calc
    _ = Real.sqrt (‖a'‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt E := Real.sqrt_le_sqrt hsq

/-- The input classification retains the two spatial MemLp statements
and the original integral bound. Only the outgoing end has a choice of
two initial labels. Both gauges and both representatives are obtained
after the same time and the same pair of good slices have been fixed. -/
theorem one_window_controls_both_ends_in_the_actual_reference_orbits :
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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ E : ℝ, 0 < E → E < E₀ →
      ∀ C : Bool → ℝ, (∀ e, 0 ≤ C e) →
      ∀ ε : Bool → ℝ, (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
      ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      ∀ r : ℝ, 2 ≤ r →
      let f := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      Integrable f S.measure →
      let H := {q : P | r ≤ actualCompletedHeight d q.val}
      let L := ∫ q in H, f q ∂S.measure
      L < ζ →
      let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
        {x | r ≤ x.2.val}
      let ρ := fun e (x : ℝ × EndBase K e) => f (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      let energy := ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure
      energy ≤ ENNReal.ofReal η ∧ energy ≤ ENNReal.ofReal E ∧
      (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < η) ∧
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        B true = R →
      let β := fun e (q : ℝ × EndBase K e) =>
        if ht : 1 < q.1 then
          formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
            formRows ν (B e).val q.2
        else 0
      let μ := patchedConeMeasure K (ν : ℝ)
      let rows := fun e (t : ℝ) (ht : 1 < t)
          (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
        fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
          formRows ν A₀.val y
      let Cost := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e))
          (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
        MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
        (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2
      let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
          (A₀ J : FlatConnection K) (g : Gauge K) =>
        Cost true t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
      let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
        ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
          MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
          MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
            (endBaseVolume K ν e) ∧
          (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
          (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
            (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
            (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
              (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
      ∀ Good : ∀ e : Bool, ∀ t : ℝ, 1 < t → Lp Triples 2 (endBaseVolume K ν e) → Prop,
      (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
      (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
        let Dw := fun e (z : ℝ) =>
          ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
        ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
          ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
            ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
      (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows true t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost true t ht U A₀) ∧
      ∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
        ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
          (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
            ‖U e‖^2 ≤ cost s ∧ ‖U e‖^2 ≤ η) ∧
          ∃ (A₀ : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ e, act (g e) (B e).val = (A₀ e).val ∧ Cost e t ht (U e) (A₀ e) ∧
              MemLp (fun y => formRows ν (A₀ e).val y - formRows ν (B e).val y) 2
                (endBaseVolume K ν e) ∧
              (∀ᵐ y ∂endBaseVolume K ν e, a' e y = rows e t ht (A₀ e) y) ∧
              ‖a' e‖^2 = (∫ y, ‖rows e t ht (A₀ e) y‖^2 ∂endBaseVolume K ν e) ∧
              ‖a' e‖ ≤ 2 * C e * ‖U e‖) ∧
            (∃ J, Label t ht (U true) (A₀ true) J (g true) ∧ J = R ∧
              act (g true) R.val = (A₀ true).val) ∧
            ‖a' true‖ ≤ Real.sqrt E := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  refine fun c hc => ?_
  obtain ⟨E₀, hE₀, fixLabels⟩ :=
    small_height_tails_fix_all_outgoing_classifications_at_once
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc
  refine ⟨E₀, hE₀, ?_⟩
  intro E hE hlt C hC ε hε
  let C₁ := fun e => max (C e) 1
  have hpos : 0 < C₁ true := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hle : C true ≤ C₁ true := le_max_left _ _
  obtain ⟨η, hη, hηE, hlarge, ζ, hζ, hread⟩ :=
    fixLabels E hE hlt C₁ hpos ε hε
  have hbudget : (2 * C true)^2 * η ≤ E :=
    (bound_with_larger_constant (hC true) hle hη.le).trans hlarge
  refine ⟨η, hη, hηE, hbudget, ζ, hζ, ?_⟩
  intro a A F hProto R₁ r hr f hf H L hL T ρ D cost energy
  obtain ⟨htail, htailE, hbands, habstract⟩ := hread a A F hProto R₁ r hr hf hL
  refine ⟨htail, htailE, hbands, ?_⟩
  intro B hB β μ rows Cost Label Classified Good hclass select late
  -- Inspect the original outgoing classification without choosing
  -- any gauge or label uniformly in the connection or the time.
  have extract :
      ∀ t ht U, Classified true t ht U →
        ∃ (A₀ J : FlatConnection K) (g : Gauge K),
          Label t ht U A₀ J g ∧
          MemLp (fun y => formRows ν A₀.val y - formRows ν (B true).val y) 2 μ := by
    intro t ht U h
    obtain ⟨A₀, hmem, hdiff, hint, hact⟩ := h
    have actual :
        ∃ (J : FlatConnection K) (g : Gauge K),
          (J = B true ∨ J = F₀) ∧ act g J.val = A₀.val := hact
    obtain ⟨J, g, hJ, hg⟩ := actual
    have hJR : J = R ∨ J = F₀ :=
      hJ.imp (fun h => h.trans hB) (fun h => h)
    exact ⟨A₀, J, g, ⟨⟨hmem, hint⟩, hJR, hg⟩, hdiff⟩
  let Coarse := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
      (A₀ J : FlatConnection K) (g : Gauge K) =>
    (MemLp (rows true t ht A₀) 2 μ ∧
      (∫ y, ‖rows true t ht A₀ y‖^2 ∂μ) ≤ (2 * C₁ true)^2 * ‖U‖^2) ∧
    (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
  have enlarge : ∀ t ht U A₀ J g, Label t ht U A₀ J g → Coarse t ht U A₀ J g := by
    intro t ht U A₀ J g h
    obtain ⟨⟨hmem, hint⟩, hJ, hg⟩ := h
    have hb := bound_with_larger_constant (hC true) hle (sq_nonneg ‖U‖)
    exact ⟨⟨hmem, hint.trans hb⟩, hJ, hg⟩
  have project : ∀ t ht U, Classified true t ht U → ∃ A₀ J g, Coarse t ht U A₀ J g := by
    intro t ht U h
    obtain ⟨A₀, J, g, hlabel, _⟩ := extract t ht U h
    exact ⟨A₀, J, g, enlarge t ht U A₀ J g hlabel⟩
  obtain ⟨allLabels, windows⟩ :=
    habstract B hB Good Classified hclass project select late
  have identify :
      ∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost true t ht U A₀ := by
    intro t hrt ht U hu A₀ J g h
    obtain ⟨hJ, hg, _⟩ := allLabels t hrt ht U hu A₀ J g (enlarge t ht U A₀ J g h)
    exact ⟨hJ, hg, h.1⟩
  refine ⟨identify, ?_⟩
  intro s hs
  obtain ⟨t, hst, ht, U, hU, _⟩ := windows s hs
  refine ⟨t, hst, ht, U, hU, ?_⟩
  -- Reuse the label test on this particular outgoing witness to keep
  -- both MemLp facts and the sharper bound with the given C.
  obtain ⟨_, _, htrue, _, hut⟩ := hU true
  obtain ⟨At, J, gt, hlabel, hdiffT⟩ := extract t ht (U true) htrue
  obtain ⟨hJ, hgt, hcostT⟩ :=
    identify t (hs.trans hst.1.le) ht (U true) hut At J gt hlabel
  have hgtB : act gt (B true).val = At.val := by
    rw [hB]
    exact hgt
  obtain ⟨_, _, hfalse, _, _⟩ := hU false
  obtain ⟨Af, hmemF, hdiffF, hintF, horbitF⟩ := hfalse
  have incoming : ∃ g : Gauge unknotRepresentative, act g (B false).val = Af.val :=
    horbitF
  obtain ⟨gf, hgf⟩ := incoming
  let A₀ : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e) :=
    Bool.rec (motive := fun e => FlatConnection (ASDGeometry.endKnot (K := K) e)) Af At
  let g : ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e) :=
    Bool.rec (motive := fun e => Gauge (ASDGeometry.endKnot (K := K) e)) gf gt
  have paired : ∀ e, act (g e) (B e).val = (A₀ e).val ∧ Cost e t ht (U e) (A₀ e) ∧
      MemLp (fun y => formRows ν (A₀ e).val y - formRows ν (B e).val y) 2
        (endBaseVolume K ν e) := by
    intro e
    cases e with
    | false => exact ⟨hgf, ⟨hmemF, hintF⟩, hdiffF⟩
    | true => exact ⟨hgtB, hcostT, hdiffT⟩
  have realize : ∀ e, ∃ a' : Lp Triples 2 (endBaseVolume K ν e),
      (∀ᵐ y ∂endBaseVolume K ν e, a' y = rows e t ht (A₀ e) y) ∧
      ‖a'‖^2 = (∫ y, ‖rows e t ht (A₀ e) y‖^2 ∂endBaseVolume K ν e) ∧
      ‖a'‖ ≤ 2 * C e * ‖U e‖ := by
    intro e
    obtain ⟨hmem, hint⟩ := (paired e).2.1
    exact actual_row_bound (C e) (hC e) (U e) (rows e t ht (A₀ e)) hmem hint
  choose a' ha' using realize
  refine ⟨A₀, g, a', ?_, ⟨J, hlabel, hJ, hgt⟩, ?_⟩
  · intro e
    obtain ⟨hg, hcost, hdiff⟩ := paired e
    exact ⟨hg, hcost, hdiff, ha' e⟩
  · exact reference_row_bound hbudget hut (ha' true).2.1 hcostT.2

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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ E : ℝ, 0 < E → E < E₀ →
      ∀ C : Bool → ℝ, (∀ e, 0 ≤ C e) →
      ∀ ε : Bool → ℝ, (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
      ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      ∀ r : ℝ, 2 ≤ r →
      let f := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      Integrable f S.measure →
      let H := {q : P | r ≤ actualCompletedHeight d q.val}
      let L := ∫ q in H, f q ∂S.measure
      L < ζ →
      let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
        {x | r ≤ x.2.val}
      let ρ := fun e (x : ℝ × EndBase K e) => f (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      let energy := ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure
      energy ≤ ENNReal.ofReal η ∧ energy ≤ ENNReal.ofReal E ∧
      (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < η) ∧
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        B true = R →
      let β := fun e (q : ℝ × EndBase K e) =>
        if ht : 1 < q.1 then
          formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
            formRows ν (B e).val q.2
        else 0
      let μ := patchedConeMeasure K (ν : ℝ)
      let rows := fun e (t : ℝ) (ht : 1 < t)
          (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
        fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
          formRows ν A₀.val y
      let Cost := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e))
          (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
        MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
        (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2
      let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
          (A₀ J : FlatConnection K) (g : Gauge K) =>
        Cost true t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
      let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
        ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
          MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
          MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
            (endBaseVolume K ν e) ∧
          (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
          (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
            (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
            (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
              (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
      ∀ Good : ∀ e : Bool, ∀ t : ℝ, 1 < t → Lp Triples 2 (endBaseVolume K ν e) → Prop,
      (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
      (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
        let Dw := fun e (z : ℝ) =>
          ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
        ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
          ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
            ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
      (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows true t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost true t ht U A₀) ∧
      ∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
        ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
          (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
            ‖U e‖^2 ≤ cost s ∧ ‖U e‖^2 ≤ η) ∧
          ∃ (A₀ : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ e, act (g e) (B e).val = (A₀ e).val ∧ Cost e t ht (U e) (A₀ e) ∧
              MemLp (fun y => formRows ν (A₀ e).val y - formRows ν (B e).val y) 2
                (endBaseVolume K ν e) ∧
              (∀ᵐ y ∂endBaseVolume K ν e, a' e y = rows e t ht (A₀ e) y) ∧
              ‖a' e‖^2 = (∫ y, ‖rows e t ht (A₀ e) y‖^2 ∂endBaseVolume K ν e) ∧
              ‖a' e‖ ≤ 2 * C e * ‖U e‖) ∧
            (∃ J, Label t ht (U true) (A₀ true) J (g true) ∧ J = R ∧
              act (g true) R.val = (A₀ true).val) ∧
            ‖a' true‖ ≤ Real.sqrt E := one_window_controls_both_ends_in_the_actual_reference_orbits.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneWindowControlsBothEndsInTheActualReferenceOrbits
