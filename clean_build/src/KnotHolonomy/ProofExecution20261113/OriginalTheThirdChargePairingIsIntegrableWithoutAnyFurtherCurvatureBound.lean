import KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings
import KnotHolonomy.ProofExecution20261113.OriginalTwoSignedChargesOnDifferentAxesCancelInTheSameCompactTest

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private smooth_pair_for_slot transfer_slot from KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings
open KnotHolonomy.ProofExecution20261113.OriginalTwoSignedChargesOnDifferentAxesCancelInTheSameCompactTest

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThirdChargePairingIsIntegrableWithoutAnyFurtherCurvatureBound

universe u

/-- A single compact test agrees with the constant one on an open set.
The derivative vanishes everywhere on that set, including at the chosen point. -/
private theorem local_test
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    ∀ p : P, ∃ (U : Set P) (ψ : P → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      ∀ q ∈ U, ψ q = 1 ∧ mvfderiv (𝓡 4) ψ q = 0 := by
  intro P p
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  obtain ⟨A, hA, hpA, _, hAc⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := p)) isOpen_univ (subset_univ _)
  obtain ⟨U, hU, hpU, hUA, _⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hA hpA
  obtain ⟨ψ, hψ, _, hs, hone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓡 4) (n := (⊤ : ENat))
      hA isClosed_closure hUA
  have hc : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [tsupport, hs]
    exact hAc
  refine ⟨U, ψ, hU, hpU (mem_singleton p), hψ, hc, ?_⟩
  intro q hq
  have hg : ψ =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact (hone z).mp (subset_closure hz)
  refine ⟨hg.eq_of_nhds, ?_⟩
  have hmf := hg.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  unfold mvfderiv
  rw [hmf, mfderiv_const, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- Recover measurability from compact probes without assuming that the
individual readout maps are measurable. The probe can depend on the point. -/
private theorem measurable_from_tests
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (μ : Measure P) (f : P → ℝ),
      (∀ ψ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → HasCompactSupport ψ →
        ∃ b : P → ℝ, Integrable b μ ∧
          ∀ q, ψ q = 1 → mvfderiv (𝓡 4) ψ q = 0 → b q = f q) →
      AEStronglyMeasurable f μ := by
  intro P μ f htest
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  have hloc : LocallyIntegrable f μ := by
    intro p
    obtain ⟨U, ψ, hU, hp, hψ, hc, hjet⟩ := local_test W p
    obtain ⟨b, hb, he⟩ := htest ψ hψ hc
    refine ⟨U, hU.mem_nhds hp, ?_⟩
    refine hb.integrableOn.congr_fun ?_ hU.measurableSet
    intro q hq
    exact he q (hjet q hq).1 (hjet q hq).2
  exact hloc.aestronglyMeasurable

/-- Outside the constant jet the third pairing involves the transported
curvature itself. The upper bound keeps only the two original energies. -/
private theorem energy_majorant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x z : V) (r : ℝ) (hr : r = ‖x‖) :
    |⟪x - z, z⟫_ℝ| ≤ r ^ 2 + 2 * ‖z‖ ^ 2 := by
  rw [hr, inner_sub_left, real_inner_self_eq_norm_sq]
  calc
    _ ≤ |⟪x, z⟫_ℝ| + |‖z‖ ^ 2| := abs_sub _ _
    _ ≤ ‖x‖ * ‖z‖ + ‖z‖ ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg ‖z‖)]
      exact add_le_add (abs_real_inner_le_norm x z) le_rfl
    _ ≤ ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖z‖), sq_nonneg ‖x‖, sq_nonneg ‖z‖]

/-- One global probe suffices for domination once local probes have given
strong measurability. No measurability of the region split is used. -/
private theorem dominated_by_probe_and_energy
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (f b r s : P → ℝ)
    (hf : AEStronglyMeasurable f μ) (hb : Integrable b μ)
    (hr : Integrable (fun q => r q ^ 2) μ)
    (hs : Integrable (fun q => s q ^ 2) μ)
    (hcases : ∀ q, b q = f q ∨ |f q| ≤ r q ^ 2 + 2 * s q ^ 2) :
    Integrable f μ := by
  have hbound : Integrable (fun q => |b q| + (r q ^ 2 + 2 * s q ^ 2)) μ :=
    hb.abs.add (hr.add (hs.const_mul 2))
  apply hbound.mono' hf
  refine Eventually.of_forall fun q => ?_
  rw [Real.norm_eq_abs]
  rcases hcases q with he | hle
  · rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · exact hle.trans (le_add_of_nonneg_left (abs_nonneg _))

theorem the_third_charge_pairing_is_integrable_without_any_further_curvature_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (F Z C : Two) (n j : ASDAdjoint.CovariantTensor E 0)
      (τ : ∀ p : P, Tan p →L[ℝ] ℝ) (χ : P → ℝ),
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    (∀ q (v : Fin 2 → Tan q), ∃ a : ℝ, F q v = a • n q 0) →
    plus F = 0 → plus Z = 0 →
    Integrable (fun q => ‖read F q‖ ^ 2) μ →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    (∀ q : P, (χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0) →
      ∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0) →
      (∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (C - Z) q ![X q,Y q] = dw τ X Y q • j q 0) →
      (∀ χ' : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ' → HasCompactSupport χ' →
        ∃ Dχ : Two,
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ' q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ' q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ' q (Y q) * τ q (X q))) • j q 0) ∧
          Integrable (fun q => ⟪read Z q, read Dχ q⟫_ℝ) μ) →
    Integrable (fun q => ⟪read (C - Z) q, read Z q⟫_ℝ) μ := by
  intro K disk ν omega S W P μ E g Tan Two read plus dw
    F Z C n j τ χ hχ hK hunit G hline hplusF hplusZ hFin hZin hout hdiff htests
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ := originalFiberSmooth E
  let _ : MeasurableSpace P := borel P
  let J := S.adjoint
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let basis := ASDDomains.coefficientBasis
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q basis
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hlocal (q : P) (A B : Two) (he : A q = B q) :
      read A q = read B q := by
    rw [hread, hread, he]
  have hsub (q : P) (A B : Two) : read (A-B) q = read A q - read B q := by
    rw [hread, hread, hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap

  -- The zero pair gives the same coefficient on the two auxiliary slots.
  -- Using G as the comparison curvature makes the cover tautological.
  have hnorm (q : P) : ‖read F q‖ = ‖read G q‖ := by
    have hslots : ∀ p (v : Fin 2 → Tan p), ∃ a b : ℝ,
        F p v = a • n p 0 ∧ G p v = a • j p 0 ∧
        (0 : Two) p v = b • n p 0 ∧ (0 : Two) p v = b • j p 0 := by
      intro p v
      obtain ⟨a, ha⟩ := hline p v
      refine ⟨a, 0, ha, ?_, ?_, ?_⟩
      · exact transfer_slot (n p 0) (j p 0) (F p v) a (hunit p).1 ha
      · exact (zero_smul ℝ (n p 0)).symm
      · exact (zero_smul ℝ (j p 0)).symm
    have hh := @two_signed_charges_on_different_axes_cancel_in_the_same_compact_test
      K disk ν omega S F G G Z 0 0 n j hunit hplusF hplusZ hslots
      (fun _ => Or.inl rfl)
    exact (hh.2.1 q).1

  -- On the nonconstant jet locus, compare the two forms on the same
  -- smooth extensions of a given tangent pair at q.
  have hext (q : P) (hbad : χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0) :
      C q = G q := by
    apply ContinuousAlternatingMap.ext
    intro v
    obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
    rw [← hv, hout q hbad X Y hX hY]
    have hd : C q ![X q,Y q] - Z q ![X q,Y q] = dw τ X Y q • j q 0 :=
      hdiff X Y hX hY q
    rw [← hd, add_comm, sub_add_cancel]

  let f : P → ℝ := fun q => ⟪read (C-Z) q, read Z q⟫_ℝ
  have hprobe : ∀ ψ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → HasCompactSupport ψ →
      ∃ b : P → ℝ, Integrable b μ ∧
        ∀ q, ψ q = 1 → mvfderiv (𝓡 4) ψ q = 0 → b q = f q := by
    intro ψ hψ hc
    obtain ⟨D, hD, hInt⟩ := htests ψ hψ hc
    refine ⟨fun q => ⟪read Z q, read D q⟫_ℝ, hInt, ?_⟩
    intro q hone hzero
    have he : D q = (C-Z) q := by
      apply ContinuousAlternatingMap.ext
      intro v
      obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
      rw [← hv, hD X Y hX hY q, hdiff X Y hX hY q, hone, hzero]
      simp
    change ⟪read Z q, read D q⟫_ℝ = ⟪read (C-Z) q, read Z q⟫_ℝ
    rw [hlocal q D (C-Z) he, real_inner_comm]

  have hmeas := measurable_from_tests W μ f hprobe
  obtain ⟨b, hb, hagree⟩ := hprobe χ hχ hK
  apply dominated_by_probe_and_energy μ f b
    (fun q => ‖read F q‖) (fun q => ‖read Z q‖) hmeas hb hFin hZin
  intro q
  by_cases hbad : χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0
  · right
    change |⟪read (C-Z) q, read Z q⟫_ℝ| ≤ ‖read F q‖ ^ 2 + 2 * ‖read Z q‖ ^ 2
    rw [hsub, hlocal q C G (hext q hbad)]
    exact energy_majorant (read G q) (read Z q) (‖read F q‖) (hnorm q)
  · left
    exact hagree q (Classical.byContradiction (fun h => hbad (Or.inl h)))
      (Classical.byContradiction (fun h => hbad (Or.inr h)))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (F Z C : Two) (n j : ASDAdjoint.CovariantTensor E 0)
      (τ : ∀ p : P, Tan p →L[ℝ] ℝ) (χ : P → ℝ),
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    (∀ q (v : Fin 2 → Tan q), ∃ a : ℝ, F q v = a • n q 0) →
    plus F = 0 → plus Z = 0 →
    Integrable (fun q => ‖read F q‖ ^ 2) μ →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    (∀ q : P, (χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0) →
      ∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0) →
      (∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (C - Z) q ![X q,Y q] = dw τ X Y q • j q 0) →
      (∀ χ' : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ' → HasCompactSupport χ' →
        ∃ Dχ : Two,
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ' q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ' q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ' q (Y q) * τ q (X q))) • j q 0) ∧
          Integrable (fun q => ⟪read Z q, read Dχ q⟫_ℝ) μ) →
    Integrable (fun q => ⟪read (C - Z) q, read Z q⟫_ℝ) μ := the_third_charge_pairing_is_integrable_without_any_further_curvature_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThirdChargePairingIsIntegrableWithoutAnyFurtherCurvatureBound
