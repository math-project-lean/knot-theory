import KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphHasItsActualCompactGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCurlHasItsActualSymmetricGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open SingularAnalysis SphereIntegration

open private pairedRepresentative
  from KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphHasItsActualCompactGreenIdentity
open private evaluation_frame_sum scalar_jet_in_fields scalarJet
  from KnotHolonomy.ProofExecution20261113.OriginalEndScalarCurlHasItsActualSymmetricGreenPairing
open private rankOne_frame_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
open private actual_jet_row_continuous
  from KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen

set_option linter.unusedVariables false in
def ExpectedWholeB2394 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let A := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) => (![
      v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let div := fun (v : V) => -(∑ i : Fin 3, v (i,i))
    let grad := fun (f : P → ℝ) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (e q i)) : L)
    let inGraph := fun a : Core => (⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩ : X)
    ∃ Q : X →L[ℝ] WithLp 2 W,
      (∀ x : X, ∀ᵐ q ∂μ,
        (∀ i : Fin 3, (WithLp.ofLp (Q x)).1 q i = curl (A x q) i) ∧
          (WithLp.ofLp (Q x)).2 q = div (A x q)) ∧
      (∀ x : X, ‖Q x‖ ^ 2 ≤ 4 * ‖A x‖ ^ 2) ∧
      (∀ x : X, ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (Q x)).1 q‖ ^ 2 +
        ((WithLp.ofLp (Q x)).2 q) ^ 2 ∂μ) ∧
      (∀ x : X, Q x = 0 ↔ ∀ᵐ q ∂μ, (∀ i : Fin 3, curl (A x q) i = 0) ∧ div (A x q) = 0) ∧
      (∀ (f : P → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        MemLp (grad f) 2 μ →
        let zeroRead := fun (x : X) => (WithLp.ofLp x.val).1
        let δ := fun (x : X) => (WithLp.ofLp (Q x)).2
        MemLp f 2 μ ∧
        ∀ x : X,
          Integrable (fun q => ⟪zeroRead x q, grad f q⟫_ℝ) μ ∧
          Integrable (fun q => f q * δ x q) μ ∧
          (∫ q, ⟪zeroRead x q, grad f q⟫_ℝ ∂μ) = (∫ q, f q * δ x q ∂μ)) ∧
      (∀ (p₀ : S3) (a : Core), Q (inGraph a) = 0 →
        (∀ q : P, a.val q = 0) ∧ inGraph a = 0) ∧
      (∀ b : F, CovariantSobolev.SmoothTensor ℝ (T b) →
        (∀ i : Fin 3, HasCompactSupport (fun q : P => b q (e q i))) →
        let value := fun x : X => (WithLp.ofLp x.val).1
        let curlQ := fun x : X => (WithLp.ofLp (Q x)).1
        let readCurl := fun q : P => (WithLp.toLp 2 (curl (readJet b q)) : L)
        MemLp (readZero b) 2 μ ∧ MemLp readCurl 2 μ ∧
        (∀ x : X,
          Integrable (fun q => ⟪value x q, readCurl q⟫_ℝ) μ ∧
          Integrable (fun q => ⟪curlQ x q, readZero b q⟫_ℝ) μ ∧
          (∫ q, ⟪value x q, readCurl q⟫_ℝ ∂μ) =
            (∫ q, ⟪curlQ x q, readZero b q⟫_ℝ ∂μ)) ∧
        ∀ x : X, Q x = 0 → (∫ q, ⟪value x q, readCurl q⟫_ℝ ∂μ) = 0) ∧
      ∀ Q' : X →L[ℝ] WithLp 2 W,
        (∀ x : X, ∀ᵐ q ∂μ,
          (∀ i : Fin 3, (WithLp.ofLp (Q' x)).1 q i = curl (A x q) i) ∧
            (WithLp.ofLp (Q' x)).2 q = div (A x q)) → Q' = Q

private abbrev Space (K : Representative) := Complement K
private abbrev Three := EuclideanSpace ℝ (Fin 3)
private abbrev Covector (K : Representative) := (q : Space K) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

private def rankOne {K : Representative} (a : Covector K) (q : Space K) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)

private def readValue (K : Representative) (n : ℕ) (b : Covector K) (q : Space K) : Three :=
  WithLp.toLp 2 (fun i => b q (patchedConeFrame K (n : ℝ) 1 q i))

private def readCurl (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (b : Covector K) (q : Space K) : Three :=
  let e := patchedConeFrame K (n : ℝ) 1 q
  let J := fun i j : Fin 3 => scalarJet K n hn b q (e i) (e j)
  WithLp.toLp 2 (![J 1 2 - J 2 1, J 2 0 - J 0 2, J 0 1 - J 1 0] : Fin 3 → ℝ)

private theorem compact_test_memLp (K : Representative) (n : ℕ) (hn : 0 < n) (hnR : (n : ℝ) ≠ 0)
    (b : Covector K) (hb : SmoothTensor ℝ (rankOne b))
    (hSupport : ∀ i : Fin 3, HasCompactSupport (fun q : Space K => b q (patchedConeFrame K (n : ℝ) 1 q i))) :
    MemLp (readValue K n b) 2 (patchedConeMeasure K (n : ℝ)) ∧
      MemLp (readCurl K n hnR b) 2 (patchedConeMeasure K (n : ℝ)) := by
  classical
  let e := patchedConeFrame K (n : ℝ) 1
  let C : Set (Space K) := ⋃ i : Fin 3, tsupport (fun q : Space K => b q (e q i))
  have hC : IsCompact C := isCompact_iUnion hSupport
  have hZero (q : Space K) (hq : q ∉ C) : b q = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [evaluation_frame_sum K n hnR b q v]
    apply Finset.sum_eq_zero
    intro i _
    have hi : q ∉ tsupport (fun q : Space K => b q (e q i)) :=
      fun hi => hq (mem_iUnion.mpr ⟨i,hi⟩)
    have hEval : b q (e q i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y : Space K => b y (e y i)) hi
    rw [hEval, mul_zero]
  have hJetZero (q : Space K) (hq : q ∉ C) (i j : Fin 3) :
      scalarJet K n hnR b q (e q i) (e q j) = 0 := by
    have hNear : ∀ᶠ y in 𝓝 q, y ∉ C := hC.isClosed.isOpen_compl.mem_nhds hq
    have hGerm : (fun y => b y (e y j)) =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
      filter_upwards [hNear] with y hy
      rw [hZero y hy, zero_apply]
    have hDer : mvfderiv (𝓡 3) (fun y => b y (e y j)) q = 0 := by
      unfold mvfderiv
      rw [hGerm.mfderiv_eq, mfderiv_const]
      exact ContinuousLinearMap.comp_zero _
    rw [scalar_jet_in_fields K n hnR b hb (fun p => e p i) (fun p => e p j) q
      (patchedConeFrame_contMDiff K hnR 1 i).contMDiffAt
      (patchedConeFrame_contMDiff K hnR 1 j).contMDiffAt, hDer, hZero q hq]
    simp
  have hReadContin : Continuous (readValue K n b) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    exact (rankOne_frame_smooth K n hnR b hb i).continuous
  have hJ (i j : Fin 3) : Continuous (fun q => scalarJet K n hnR b q (e q i) (e q j)) :=
    actual_jet_row_continuous K n hnR (rankOne b) hb i j
  have hCurlContin : Continuous (readCurl K n hnR b) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (hJ 1 2).sub (hJ 2 1)
    · exact (hJ 2 0).sub (hJ 0 2)
    · exact (hJ 0 1).sub (hJ 1 0)
  have hReadSupport : HasCompactSupport (readValue K n b) := by
    apply HasCompactSupport.of_support_subset_isCompact hC
    intro q hq
    by_contra hOutside
    apply hq
    ext i
    change b q (e q i) = 0
    rw [hZero q hOutside, zero_apply]
  have hCurlSupport : HasCompactSupport (readCurl K n hnR b) := by
    apply HasCompactSupport.of_support_subset_isCompact hC
    intro q hq
    by_contra hOutside
    apply hq
    ext i
    fin_cases i
    · change scalarJet K n hnR b q (e q 1) (e q 2) - scalarJet K n hnR b q (e q 2) (e q 1) = 0
      rw [hJetZero q hOutside, hJetZero q hOutside, sub_zero]
    · change scalarJet K n hnR b q (e q 2) (e q 0) - scalarJet K n hnR b q (e q 0) (e q 2) = 0
      rw [hJetZero q hOutside, hJetZero q hOutside, sub_zero]
    · change scalarJet K n hnR b q (e q 0) (e q 1) - scalarJet K n hnR b q (e q 1) (e q 0) = 0
      rw [hJetZero q hOutside, hJetZero q hOutside, sub_zero]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  let : IsFiniteMeasure (patchedConeMeasure K (n : ℝ)) := patchedConeMeasure_isFinite K hnReal
  exact ⟨hReadContin.memLp_of_hasCompactSupport hReadSupport,
    hCurlContin.memLp_of_hasCompactSupport hCurlSupport⟩

/-- The curl test extends from the original smooth core to the same closed graph
and its original graph-row map. -/
theorem the_same_original_end_closed_scalar_graph_has_its_actual_compact_curl_green :
    ExpectedWholeB2394 := by
  classical
  intro K n hn hnu P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X
    A curl div grad inGraph
  obtain ⟨Q, hRows, hBound, hEnergy, hZeroRows, hOldGreen, hCoreZero⟩ :=
    OriginalEndScalarGraphHasItsActualCompactGreenIdentity.the_same_original_end_scalar_graph_has_its_actual_compact_green_identity
      K n hn hnu
  have hDense : DenseRange inGraph :=
    (OriginalEndScalarOneFormGraphHasItsActualLinearCore.the_original_end_scalar_one_form_graph_has_its_actual_linear_core
      K n hn hnu).2.2.2.2.1
  let valueX : X →L[ℝ] H :=
    ((ContinuousLinearMap.fst ℝ H H₁).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H₁).toContinuousLinearMap).comp X.subtypeL
  let curlX : X →L[ℝ] H :=
    ((ContinuousLinearMap.fst ℝ H (Lp ℝ 2 μ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H (Lp ℝ 2 μ)).toContinuousLinearMap).comp Q
  refine ⟨Q, hRows, hBound, hEnergy, hZeroRows, hOldGreen, hCoreZero, ?_, ?_⟩
  · intro b hb hSupport
    let bCurl (p : P) : L := WithLp.toLp 2 (curl (readJet b p))
    obtain ⟨hReadValue, hReadCurl⟩ := compact_test_memLp K n hn hnu b hb hSupport
    have hValue : MemLp (readZero b) 2 μ := hReadValue
    have hCurl : MemLp bCurl 2 μ := hReadCurl
    let left : X →L[ℝ] ℝ := (innerSL ℝ (hCurl.toLp bCurl)).comp valueX
    let right : X →L[ℝ] ℝ := (innerSL ℝ (hValue.toLp (readZero b))).comp curlX
    have hLeft (x : X) :
        Integrable (fun q => ⟪valueX x q, bCurl q⟫_ℝ) μ ∧
        left x = ∫ q, ⟪valueX x q, bCurl q⟫_ℝ ∂μ := by
      have h := pairedRepresentative (valueX x) hCurl
      exact ⟨h.1, (real_inner_comm _ _).trans h.2⟩
    have hRight (x : X) :
        Integrable (fun q => ⟪curlX x q, readZero b q⟫_ℝ) μ ∧
        right x = ∫ q, ⟪curlX x q, readZero b q⟫_ℝ ∂μ := by
      have h := pairedRepresentative (curlX x) hValue
      exact ⟨h.1, (real_inner_comm _ _).trans h.2⟩
    have hCore (a : Core) : left (inGraph a) = right (inGraph a) := by
      let aCurl (p : P) : L := WithLp.toLp 2 (curl (readJet a.val p))
      have hA : (valueX (inGraph a) : P → L) =ᵐ[μ] readZero a.val :=
        a.property.2.2.1.coeFn_toLp
      have hJ : (A (inGraph a) : P → V) =ᵐ[μ] readJet a.val :=
        a.property.2.2.2.coeFn_toLp
      have hQ : (curlX (inGraph a) : P → L) =ᵐ[μ] aCurl := by
        filter_upwards [hRows (inGraph a), hJ] with q hRow hJet
        ext i
        change (WithLp.ofLp (Q (inGraph a))).1 q i = curl (readJet a.val q) i
        rw [hRow.1 i, hJet]
      have hGreen :=
        (OriginalEndScalarCurlHasItsActualSymmetricGreenPairing.the_original_end_scalar_curl_has_its_actual_symmetric_green_pairing
          K n hn hnu b a.val hb a.property.1 hSupport).2.2
      change (∫ q, ⟪readZero b q, aCurl q⟫_ℝ ∂μ) = ∫ q, ⟪readZero a.val q, bCurl q⟫_ℝ ∂μ at hGreen
      calc
        left (inGraph a) = ∫ q, ⟪valueX (inGraph a) q, bCurl q⟫_ℝ ∂μ := (hLeft _).2
        _ = ∫ q, ⟪readZero a.val q, bCurl q⟫_ℝ ∂μ :=
          integral_congr_ae (hA.mono fun q hq => congrArg (fun v : L => ⟪v,bCurl q⟫_ℝ) hq)
        _ = ∫ q, ⟪readZero b q, aCurl q⟫_ℝ ∂μ := hGreen.symm
        _ = ∫ q, ⟪aCurl q, readZero b q⟫_ℝ ∂μ :=
          integral_congr_ae (Eventually.of_forall fun q => real_inner_comm _ _)
        _ = ∫ q, ⟪curlX (inGraph a) q, readZero b q⟫_ℝ ∂μ :=
          integral_congr_ae (hQ.mono fun q hq => congrArg (fun v : L => ⟪v, readZero b q⟫_ℝ) hq.symm)
        _ = right (inGraph a) := (hRight _).2.symm
    have hClosed : IsClosed {x : X | left x = right x} := isClosed_eq left.continuous right.continuous
    have hClosedEq (x : X) : left x = right x := by
      have hSubset : range inGraph ⊆ {x : X | left x = right x} := by
        rintro _ ⟨a,rfl⟩
        exact hCore a
      exact closure_minimal hSubset hClosed (hDense x)
    have hIntegral (x : X) :
        (∫ q, ⟪valueX x q, bCurl q⟫_ℝ ∂μ) = ∫ q, ⟪curlX x q, readZero b q⟫_ℝ ∂μ :=
      (hLeft x).2.symm.trans ((hClosedEq x).trans (hRight x).2)
    refine ⟨hValue, hCurl, fun x => ⟨(hLeft x).1, (hRight x).1, hIntegral x⟩, ?_⟩
    intro x hx
    have hz : curlX x = 0 := by
      change (WithLp.ofLp (Q x)).1 = 0
      rw [hx]
      rfl
    have hzAE : (curlX x : P → L) =ᵐ[μ] 0 := by
      rw [hz]
      exact Lp.coeFn_zero L 2 μ
    calc
      (∫ q, ⟪valueX x q, bCurl q⟫_ℝ ∂μ) = ∫ q, ⟪curlX x q, readZero b q⟫_ℝ ∂μ := hIntegral x
      _ = ∫ _q : P, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hzAE] with q hq
        rw [show curlX x q = 0 from hq, inner_zero_left]
      _ = 0 := integral_zero _ _
  · intro Q' hQ'
    apply ContinuousLinearMap.ext
    intro x
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ H (Lp ℝ 2 μ)).injective
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [hQ' x, hRows x] with q hnew hold
      ext i
      exact (hnew.1 i).trans (hold.1 i).symm
    · apply Lp.ext
      filter_upwards [hQ' x, hRows x] with q hnew hold
      exact hnew.2.trans hold.2.symm

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen

