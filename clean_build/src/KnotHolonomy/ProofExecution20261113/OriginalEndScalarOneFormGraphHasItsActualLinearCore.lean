import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreLiftsOnItsActualCommonTubeCharts
import KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
import KnotHolonomy.FullContracts20261013.CovariantSobolevZero

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore

def ExpectedWholeB2373 : Prop :=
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
    let inGraph := fun a : Core => (⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩ : X)
    let value := fun (x : X) => (WithLp.ofLp x.val).1
    let jet := fun (x : X) => (WithLp.ofLp x.val).2
    (∃ a : Core, a.val = 0 ∧ graph a = 0) ∧
    (∀ a b : Core, ∃ c : Core, c.val = a.val + b.val ∧ graph c = graph a + graph b) ∧
    (∀ (s : ℝ) (a : Core), ∃ b : Core, b.val = s • a.val ∧ graph b = s • graph a) ∧
    ((Submodule.span ℝ (range graph) : Set (WithLp 2 (H × H₁))) = range graph) ∧
    DenseRange inGraph ∧
    (∀ x : X, ∃ a : ℕ → Core, Tendsto (fun j => graph (a j)) atTop (𝓝 x.val)) ∧
    ∀ (Q : X →L[ℝ] WithLp 2 W) (C : ℝ),
      (∀ a : Core, ‖jet (inGraph a)‖ ≤ C * (‖Q (inGraph a)‖ + ‖value (inGraph a)‖)) →
      ∀ x : X, ‖jet x‖ ≤ C * (‖Q x‖ + ‖value x‖)

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreLiftsOnItsActualCommonTubeCharts
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness (smoothNativeTensor)
open CovariantSobolev

open private actual_tube_image_regular from
  KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

private abbrev ScalarForm (K : Representative) :=
  (q : Complement K) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

private def rankOne (K : Representative) (a : ScalarForm K) :
    CovariantSobolev.Tensor (n := 3) (V := Bundle.Trivial (Complement K) ℝ) 1 :=
  fun q => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ 0 (a q)

private theorem rankOne_frame_smooth (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a)) (j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => a q (patchedConeFrame K (n : ℝ) 1 q j)) := by
  have h := SmoothFirstCovariantTensor.tensorEvaluation_contMDiffOn ℝ (rankOne K a) ha
    univ isOpen_univ (fun _ q => patchedConeFrame K (n : ℝ) 1 q j)
    (fun _ => (patchedConeFrame_contMDiff K hn 1 j).contMDiffOn)
  exact (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp (contMDiffOn_univ.mp h)

private def frameJet (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (a : ScalarForm K)
    (q : Complement K) (i j : Fin 3) : ℝ :=
  let e := patchedConeFrame K (n : ℝ) 1
  jetAt ℝ (BoundaryConeMetric.metric K (n : ℝ) hn)
    (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ)
    (rankOne K a) 1 q ![e q i,e q j]

private theorem frameJet_formula (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a))
    (q : Complement K) (i j : Fin 3) :
    let e := patchedConeFrame K (n : ℝ) 1
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    frameJet K n hn a q i j =
      mvfderiv (𝓡 3) (fun p => a p (e p j)) q (e q i) -
        a q (leviCivitaFormula g (fun p => e p j) (fun p => e p i) q) := by
  intro e g
  let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
  let X : VectorField (n := 3) (M := Complement K) := fun p => e p i
  let Y : VectorField (n := 3) (M := Complement K) := fun p => e p j
  let Z : Fin 2 → VectorField (n := 3) (M := Complement K) := ![X,Y]
  have hZ (k : Fin 2) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, Z k p⟩ : TangentBundle (𝓡 3) (Complement K))) q := by
    fin_cases k
    · exact (patchedConeFrame_contMDiff K hn 1 i).contMDiffAt
    · exact (patchedConeFrame_contMDiff K hn 1 j).contMDiffAt
  have ht := (FirstCovariantTensor.covariantStep_eq_firstTensor ℝ g D (rankOne K a) ha q Z hZ).trans
    (congrFun (FirstCovariantTensor.firstTensor_full_value ℝ g D (rankOne K a) ha q)
      (fun k => Z k q))
  have hv : (fun k => Z k q) = ![X q,Y q] := by
    funext k
    fin_cases k <;> rfl
  rw [hv] at ht
  change _ = frameJet K n hn a q i j at ht
  rw [← ht]
  dsimp only [covariantStep]
  rw [Fin.sum_univ_one]
  rfl

private theorem frameJet_add (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a b : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a)) (hb : SmoothTensor ℝ (rankOne K b))
    (hab : SmoothTensor ℝ (rankOne K (a + b))) (q : Complement K) (i j : Fin 3) :
    frameJet K n hn (a + b) q i j = frameJet K n hn a q i j + frameJet K n hn b q i j := by
  let e := patchedConeFrame K (n : ℝ) 1
  let v := leviCivitaFormula (BoundaryConeMetric.metric K (n : ℝ) hn) (fun p => e p j) (fun p => e p i) q
  have hd₁ := (rankOne_frame_smooth K n hn a ha j).mdifferentiableAt (by simp) (x := q)
  have hd₂ := (rankOne_frame_smooth K n hn b hb j).mdifferentiableAt (by simp) (x := q)
  rw [frameJet_formula K n hn (a + b) hab, frameJet_formula K n hn a ha, frameJet_formula K n hn b hb]
  change mvfderiv (𝓡 3) (fun p => a p (e p j) + b p (e p j)) q (e q i) - (a q v + b q v) =
    (mvfderiv (𝓡 3) (fun p => a p (e p j)) q (e q i) - a q v) +
    (mvfderiv (𝓡 3) (fun p => b p (e p j)) q (e q i) - b q v)
  rw [mvfderiv_fun_add hd₁ hd₂, add_apply]
  abel

private theorem frameJet_smul (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a)) (c : ℝ)
    (hc : SmoothTensor ℝ (rankOne K (c • a))) (q : Complement K) (i j : Fin 3) :
    frameJet K n hn (c • a) q i j = c • frameJet K n hn a q i j := by
  let e := patchedConeFrame K (n : ℝ) 1
  let v := leviCivitaFormula (BoundaryConeMetric.metric K (n : ℝ) hn) (fun p => e p j) (fun p => e p i) q
  have hd := (rankOne_frame_smooth K n hn a ha j).mdifferentiableAt (by simp) (x := q)
  rw [frameJet_formula K n hn (c • a) hc, frameJet_formula K n hn a ha]
  change mvfderiv (𝓡 3) (fun p => c • a p (e p j)) q (e q i) - c • a q v =
    c • (mvfderiv (𝓡 3) (fun p => a p (e p j)) q (e q i) - a q v)
  rw [mvfderiv_fun_smul (mdifferentiableAt_const (c := c)) hd, mvfderiv_const]
  simp only [ContinuousLinearMap.zero_smulRight, add_zero, smul_apply, smul_sub]
  rfl

private theorem toLp_of_pointwise_eq {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    {μ : Measure P} {f g : P → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (he : f = g) :
    hf.toLp f = hg.toLp g :=
  hf.toLp_congr hg (Eventually.of_forall (congrFun he))

/-- The literal scalar form graph has a linear smooth core and all of its points are strong graph limits. -/
theorem the_original_end_scalar_one_form_graph_has_its_actual_linear_core : ExpectedWholeB2373 := by
  classical
  intro K n hn hnu P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X inGraph value jet
  let Smooth := smoothNativeTensor (n := 3) (M := P) (p := 1) ℝ
  have hTzero : T (0 : F) = 0 := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hTadd (a b : F) : T (a + b) = T a + T b := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hTsmul (c : ℝ) (a : F) : T (c • a) = c • T a := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hSmoothZero : SmoothTensor ℝ (T (0 : F)) := by
    rw [hTzero]
    exact SmoothTensor_zero ℝ 1
  have hSmoothAdd (a b : F) (ha : SmoothTensor ℝ (T a)) (hb : SmoothTensor ℝ (T b)) :
      SmoothTensor ℝ (T (a + b)) := by
    rw [hTadd]
    exact Smooth.add_mem ha hb
  have hSmoothSmul (c : ℝ) (a : F) (ha : SmoothTensor ℝ (T a)) :
      SmoothTensor ℝ (T (c • a)) := by
    rw [hTsmul]
    exact Smooth.smul_mem c ha
  have hAxis := the_same_original_end_scalar_core_lifts_on_its_actual_common_tube_charts K n hn
  have hLiftZero : liftOnAxis (0 : F) := by
    intro s
    refine ⟨tubeRadius K, tubeRadius_pos K, le_rfl, (fun _ => 0),
      contDiffOn_const, fun _ _ _ _ => rfl, ?_⟩
    intro x hx hx'
    let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) (tubeRadius K)
    have hmem : Φ s x ∈ (Φ s '' U) ∩ (range K)ᶜ := by
      rw [← actual_tube_image_regular K n s (le_rfl : tubeRadius K ≤ tubeRadius K)]
      exact ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hmem.2, fun _ => rfl⟩
  have hLiftAdd (a b : Core) : liftOnAxis (a.val + b.val) := by
    intro s
    obtain ⟨α, hα, _⟩ := hAxis.2 a.val a.property.1 a.property.2.1 s
      (tubeRadius K) (tubeRadius_pos K) le_rfl
    obtain ⟨β, hβ, _⟩ := hAxis.2 b.val b.property.1 b.property.2.1 s
      (tubeRadius K) (tubeRadius_pos K) le_rfl
    exact ⟨tubeRadius K, tubeRadius_pos K, le_rfl, α + β,
      (hAxis.1 s (tubeRadius K) a.val b.val α β 1 hα hβ).1⟩
  have hLiftSmul (c : ℝ) (a : Core) : liftOnAxis (c • a.val) := by
    intro s
    obtain ⟨α, hα, _⟩ := hAxis.2 a.val a.property.1 a.property.2.1 s
      (tubeRadius K) (tubeRadius_pos K) le_rfl
    exact ⟨tubeRadius K, tubeRadius_pos K, le_rfl, c • α,
      (hAxis.1 s (tubeRadius K) a.val a.val α α c hα hα).2⟩
  have hReadZeroZero : readZero (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hReadZeroAdd (a b : F) : readZero (a + b) = readZero a + readZero b := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hReadZeroSmul (c : ℝ) (a : F) : readZero (c • a) = c • readZero a := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hReadJetZero : readJet (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext ij
    change jetAt ℝ g Dref (T 0) 1 q ![e q ij.1,e q ij.2] = 0
    rw [hTzero]
    exact jetAt_zero ℝ g Dref 1 1 q _
  have hReadJetAdd (a b : Core) : readJet (a.val + b.val) = readJet a.val + readJet b.val := by
    funext q
    apply WithLp.ofLp_injective 2
    funext ij
    exact frameJet_add K n hnu a.val b.val a.property.1 b.property.1
      (hSmoothAdd a.val b.val a.property.1 b.property.1) q ij.1 ij.2
  have hReadJetSmul (c : ℝ) (a : Core) : readJet (c • a.val) = c • readJet a.val := by
    funext q
    apply WithLp.ofLp_injective 2
    funext ij
    exact frameJet_smul K n hnu a.val a.property.1 c (hSmoothSmul c a.val a.property.1)
      q ij.1 ij.2
  let zeroCore : Core := ⟨0, hSmoothZero, hLiftZero,
    hReadZeroZero.symm ▸ MemLp.zero, hReadJetZero.symm ▸ MemLp.zero⟩
  let addCore (a b : Core) : Core := ⟨a.val + b.val,
    hSmoothAdd a.val b.val a.property.1 b.property.1, hLiftAdd a b,
    (hReadZeroAdd a.val b.val).symm ▸ a.property.2.2.1.add b.property.2.2.1,
    (hReadJetAdd a b).symm ▸ a.property.2.2.2.add b.property.2.2.2⟩
  let smulCore (c : ℝ) (a : Core) : Core := ⟨c • a.val, hSmoothSmul c a.val a.property.1, hLiftSmul c a,
    (hReadZeroSmul c a.val).symm ▸ a.property.2.2.1.const_smul c,
    (hReadJetSmul c a).symm ▸ a.property.2.2.2.const_smul c⟩
  have hGraphZero : graph zeroCore = 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (toLp_of_pointwise_eq zeroCore.property.2.2.1 MemLp.zero hReadZeroZero).trans (MemLp.toLp_zero _)
    · exact (toLp_of_pointwise_eq zeroCore.property.2.2.2 MemLp.zero hReadJetZero).trans (MemLp.toLp_zero _)
  have hGraphAdd (a b : Core) : graph (addCore a b) = graph a + graph b := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (toLp_of_pointwise_eq (addCore a b).property.2.2.1
        (a.property.2.2.1.add b.property.2.2.1) (hReadZeroAdd a.val b.val)).trans
        (MemLp.toLp_add a.property.2.2.1 b.property.2.2.1)
    · exact (toLp_of_pointwise_eq (addCore a b).property.2.2.2
        (a.property.2.2.2.add b.property.2.2.2) (hReadJetAdd a b)).trans
        (MemLp.toLp_add a.property.2.2.2 b.property.2.2.2)
  have hGraphSmul (c : ℝ) (a : Core) : graph (smulCore c a) = c • graph a := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (toLp_of_pointwise_eq (smulCore c a).property.2.2.1
        (a.property.2.2.1.const_smul c) (hReadZeroSmul c a.val)).trans
        (MemLp.toLp_const_smul c a.property.2.2.1)
    · exact (toLp_of_pointwise_eq (smulCore c a).property.2.2.2
        (a.property.2.2.2.const_smul c) (hReadJetSmul c a)).trans
        (MemLp.toLp_const_smul c a.property.2.2.2)
  let coreRange : Submodule ℝ (WithLp 2 (H × H₁)) :=
    { carrier := range graph
      zero_mem' := ⟨zeroCore, hGraphZero⟩
      add_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨addCore a b, hGraphAdd a b⟩
      smul_mem' := by
        rintro c _ ⟨a,rfl⟩
        exact ⟨smulCore c a, hGraphSmul c a⟩ }
  have hSpan : Submodule.span ℝ (range graph) = coreRange := Submodule.span_eq coreRange
  have hClosure : (X : Set (WithLp 2 (H × H₁))) = closure (range graph) := by
    change ((Submodule.span ℝ (range graph)).topologicalClosure : Set (WithLp 2 (H × H₁))) =
      closure (range graph)
    rw [hSpan, Submodule.topologicalClosure_coe]
    rfl
  have hSeq (x : X) : ∃ a : ℕ → Core, Tendsto (fun j => graph (a j)) atTop (𝓝 x.val) := by
    have hx : x.val ∈ closure (range graph) := hClosure ▸ x.property
    obtain ⟨y, hy, hLim⟩ := mem_closure_iff_seq_limit.mp hx
    choose a hA using hy
    exact ⟨a, by simpa only [hA] using hLim⟩
  have hDense : DenseRange inGraph := by
    intro x
    obtain ⟨a, hLim⟩ := hSeq x
    have hLimX : Tendsto (fun j => inGraph (a j)) atTop (𝓝 x) := tendsto_subtype_rng.mpr hLim
    exact mem_closure_of_tendsto hLimX (Eventually.of_forall (fun j => mem_range_self (a j)))
  refine ⟨⟨zeroCore,rfl,hGraphZero⟩, fun a b => ⟨addCore a b,rfl,hGraphAdd a b⟩,
    fun c a => ⟨smulCore c a,rfl,hGraphSmul c a⟩,
    congrArg (fun Y : Submodule ℝ (WithLp 2 (H × H₁)) => (Y : Set (WithLp 2 (H × H₁)))) hSpan,
    hDense, hSeq, ?_⟩
  intro Q C hQ x
  have hVal : Continuous value := (WithLp.continuous_fst 2 H H₁).comp continuous_subtype_val
  have hJet : Continuous jet := (WithLp.continuous_snd 2 H H₁).comp continuous_subtype_val
  have hClosed : IsClosed {y : X | ‖jet y‖ ≤ C * (‖Q y‖ + ‖value y‖)} :=
    isClosed_le hJet.norm (continuous_const.mul (Q.continuous.norm.add hVal.norm))
  have hRange : range inGraph ⊆ {y : X | ‖jet y‖ ≤ C * (‖Q y‖ + ‖value y‖)} := by
    rintro _ ⟨a,rfl⟩
    exact hQ a
  exact closure_minimal hRange hClosed (hDense x)

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
