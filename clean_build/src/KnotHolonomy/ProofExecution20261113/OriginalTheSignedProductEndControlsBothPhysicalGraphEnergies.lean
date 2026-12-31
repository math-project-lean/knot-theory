import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndScalarEnergiesObeyTheActualAxialCoercivityEstimates
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedProductEndSuppliesOneTraceAndGreenSet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice (AxialLength ClosedNativeRadius closedRadius)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone ASDSectors
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (curlRows)
open OriginalSignedEndScalarEnergiesObeyTheActualAxialCoercivityEstimates
open OriginalTheActualSignedProductEndSuppliesOneTraceAndGreenSet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedProductEndControlsBothPhysicalGraphEnergies

universe u

/-- Both arguments of the Green pairing must be taken from the same
full-measure set. In particular the second argument need not equal the
first argument at the time where the trace is evaluated. -/
private theorem recover_green_tests
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U R : Fin 3 → Lp H 2 AxialLength) (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength)
    (W : Lp H 2 AxialLength) (T : Fin 3 → ClosedNativeRadius → H)
    (D δ : ℝ)
    (h : ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      (∀ t, good t → 1 < t ∧
        (∀ i, T i (closedRadius t) = U i t) ∧
        δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∧
        (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
          D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪T i (closedRadius t), R i s⟫_ℝ) =
          ∑ i, ⟪T i (closedRadius s), R i t⟫_ℝ) :
    (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) ∧
    (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) ∧
    (∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
    (∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) := by
  obtain ⟨good,hgood,hdata,hpair⟩ := h
  have hrep (i : Fin 3) : ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t := by
    filter_upwards [hgood] with t ht
    exact (hdata t ht).2.1 i
  have hgap : ∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 := by
    filter_upwards [hgood] with t ht
    exact (hdata t ht).2.2.1
  have hjet : ∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) := by
    filter_upwards [hgood] with t ht
    exact (hdata t ht).2.2.2
  refine ⟨hrep,⟨good,hgood,?_⟩,hgap,hjet⟩
  intro t s ht hs
  have ht' := (hdata t ht).2.1
  have hs' := (hdata s hs).2.1
  calc
    (∑ i, ⟪U i t, R i s⟫_ℝ) =
        ∑ i, ⟪T i (closedRadius t), R i s⟫_ℝ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [ht' i]
    _ = ∑ i, ⟪T i (closedRadius s), R i t⟫_ℝ := hpair t s ht hs
    _ = ∑ i, ⟪U i s, R i t⟫_ℝ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hs' i]

/-- Pass from estimates for the three separate integrals to the energy
of the physical pair and its square root. No division by the residual
energy is needed, so this includes zero residual. -/
private theorem control_integrals
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (z a : Ω → ℝ) (B C δ : ℝ) (hC : 0 ≤ C)
    (hz : Integrable z m) (ha : Integrable a m)
    (hz₀ : 0 ≤ ∫ w, z w ∂m)
    (hδ : δ * (∫ w, z w ∂m) ≤ 2 * B)
    (hboth : 2 * (∫ w, z w ∂m) + (∫ w, a w ∂m) ≤ C * B) :
    let Z := ∫ w, z w ∂m
    let A := ∫ w, a w ∂m
    δ / 2 * Z ≤ B ∧
    A ≤ C * B ∧
    Z + A ≤ C * B ∧
    (∫ w, z w + a w ∂m) ≤ C * B ∧
    (∫ w, 2 * z w + a w ∂m) ≤ C * B ∧
    Real.sqrt (Z + A) ≤ Real.sqrt C * Real.sqrt B := by
  intro Z A
  have hgap : δ / 2 * Z ≤ B := by
    change δ * Z ≤ 2 * B at hδ
    linarith only [hδ]
  have hsum : Z + A ≤ C * B := by
    change 0 ≤ Z at hz₀
    change 2 * Z + A ≤ C * B at hboth
    linarith only [hz₀,hboth]
  have hjet : A ≤ C * B := (le_add_of_nonneg_left hz₀).trans hsum
  have hpair : (∫ w, z w + a w ∂m) ≤ C * B := by
    rw [integral_add hz ha]
    exact hsum
  have hweighted : (∫ w, 2 * z w + a w ∂m) ≤ C * B := by
    rw [integral_add (hz.const_mul 2) ha,integral_const_mul]
    exact hboth
  have hsqrt : Real.sqrt (Z + A) ≤ Real.sqrt C * Real.sqrt B := by
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hsum
  exact ⟨hgap,hjet,hsum,hpair,hweighted,hsqrt⟩

/-- The factor two in the zeroth row and four in the first row are
different. Keeping both is what makes the weighted physical bound a
single bound for all the actual product representatives. -/
private theorem product_energy
    {H E : Type*} [NormedAddCommGroup H] [NormedAddCommGroup E]
    (U J : Fin 3 → H) (Y : Fin 3 × Fin 3 → H)
    (P₀ P₁ : Fin 3 → E) (PY : Fin 3 → Fin 3 → E)
    (Z A B C : ℝ)
    (hU : ∀ i, ‖U i‖ = ‖P₀ i‖)
    (hJ : ∀ i, ‖J i‖ = ‖P₁ i‖)
    (hY : ∀ k i, ‖Y (k,i)‖ = ‖PY k i‖)
    (hZ : Z = 2 * (∑ i, ‖U i‖ ^ 2))
    (hA : A = 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2))
    (hboth : 2 * Z + A ≤ C * B) :
    Z = 2 * (∑ i, ‖P₀ i‖ ^ 2) ∧
    A = 4 * ((∑ i, ‖P₁ i‖ ^ 2) + ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ∧
    4 * ((∑ i, ‖P₀ i‖ ^ 2) + (∑ i, ‖P₁ i‖ ^ 2) +
      ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ≤ C * B := by
  have hpair : (∑ ij, ‖Y ij‖ ^ 2) =
      ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2 := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨k,i⟩ _
    exact congrArg (fun r : ℝ => r ^ 2) (hY k i)
  have hz : Z = 2 * (∑ i, ‖P₀ i‖ ^ 2) := by
    simpa only [hU] using hZ
  have ha : A = 4 * ((∑ i, ‖P₁ i‖ ^ 2) +
      ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) := by
    simpa only [hJ,hpair] using hA
  refine ⟨hz,ha,?_⟩
  calc
    _ = 2 * Z + A := by rw [hz,ha]; ring
    _ ≤ C * B := hboth

/-- A zero physical residual forces every product representative to
vanish in L². This implication is independent of any pointwise choice
of representatives on the axis. -/
private theorem product_vanishes
    {E : Type*} [NormedAddCommGroup E]
    (P₀ P₁ : Fin 3 → E) (PY : Fin 3 → Fin 3 → E)
    (B C : ℝ)
    (h : 4 * ((∑ i, ‖P₀ i‖ ^ 2) + (∑ i, ‖P₁ i‖ ^ 2) +
      ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ≤ C * B) (hb : B = 0) :
    (∀ i, P₀ i = 0) ∧ (∀ i, P₁ i = 0) ∧ (∀ k i, PY k i = 0) := by
  have single {ι : Type} [Fintype ι] (v : ι → E)
      (hv : (∑ i, ‖v i‖ ^ 2) ≤ 0) (i : ι) : v i = 0 := by
    have hi : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hi₀ : ‖v i‖ ^ 2 = 0 :=
      le_antisymm (hi.trans hv) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi₀)
  let Y := fun ij : Fin 3 × Fin 3 => PY ij.1 ij.2
  have h₀ : 0 ≤ ∑ i, ‖P₀ i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ : 0 ≤ ∑ i, ‖P₁ i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hY : 0 ≤ ∑ ij, ‖Y ij‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hb,mul_zero] at h
  change 4 * ((∑ i, ‖P₀ i‖ ^ 2) + (∑ i, ‖P₁ i‖ ^ 2) +
    ∑ ij, ‖Y ij‖ ^ 2) ≤ 0 at h
  have hz : (∑ i, ‖P₀ i‖ ^ 2) ≤ 0 := by linarith only [h,h₁,hY]
  have hj : (∑ i, ‖P₁ i‖ ^ 2) ≤ 0 := by linarith only [h,h₀,hY]
  have hy : (∑ ij, ‖Y ij‖ ^ 2) ≤ 0 := by linarith only [h,h₀,h₁]
  exact ⟨single P₀ hz,single P₁ hj,fun k i => single Y hy (k,i)⟩

/-- Uniform coercivity on one signed end for a smooth self-dual field
with a full axis lift. The only end-dependent constants are chosen
before any of the physical product representatives are introduced. -/
theorem the_signed_product_end_controls_both_physical_graph_energies :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool),
    ∃ gap C : ℝ, 0 < gap ∧ 0 < C ∧
    ∀ (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) →
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource S.completion ν chart
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
            lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
              (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
          ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν k z)
              (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v j)) = lift z v) →
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (q (t,y)) = 0) →
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 m)
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 m),
        (∀ i, ∀ᵐ w ∂m, P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂m, P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂m, PY k i w = d k i w.1 w.2) →
        Integrable z m → Integrable a m → Integrable b m →
        let Z := ∫ w, z w ∂m
        let A := ∫ w, a w ∂m
        let B := ∫ w, b w ∂m
        gap * Z ≤ B ∧
        A ≤ C * B ∧
        2 * Z + A ≤ C * B ∧
        Z + A ≤ C * B ∧
        (∫ w, z w + a w ∂m) ≤ C * B ∧
        (∫ w, 2 * z w + a w ∂m) ≤ C * B ∧
        Real.sqrt (Z + A) ≤ Real.sqrt C * Real.sqrt B ∧
        (B = 0 → Z = 0 ∧ A = 0) ∧
        Z = 2 * (∑ i, ‖P₀ i‖ ^ 2) ∧
        A = 4 * ((∑ i, ‖P₁ i‖ ^ 2) + ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ∧
        4 * ((∑ i, ‖P₀ i‖ ^ 2) + (∑ i, ‖P₁ i‖ ^ 2) +
          ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ≤ C * B ∧
        (B = 0 → (∀ i, P₀ i = 0) ∧ (∀ i, P₁ i = 0) ∧ (∀ k i, PY k i = 0)) := by
  intro K disk ν omega S hG side
  obtain ⟨D,δ,_hD,hδ,huniform⟩ :=
    the_actual_signed_product_end_supplies_one_trace_and_green_set S hG side
  let C : ℝ := 4 * max 1 (D ^ 2)
  have hC : 0 < C :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨δ / 2,C,half_pos hδ,hC,?_⟩
  intro c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g F e Dref tensor readZero readOne frame hFrame β hSmooth hSelf
    hCompact hLift μ m p q f L j d hZero δstock z a b P₀ P₁ PY hf hj hd
    hz ha hb Z A B
  -- The constants have been chosen before the end chart, frame and field.
  obtain ⟨U,J,Y,T,hT,hinc,_hrep,_hgreen,_hsign,_hV,_hgap,_hjet,
    hU,hJ,hY,hR,hW,_hVel,_hCont,_hInit,_hRead,hUNorm,hJNorm,hYNorm,
    _hZI,_hAI,_hLI,_hHI,_hδAll,_hDAll,_hinner,_hspatial,hTimes⟩ :=
    huniform c frame hFrame β hSmooth hSelf hCompact hLift hZero
      P₀ P₁ PY hf hj hd
  let Kb := ASDGeometry.endKnot (K := K) side
  let R := curlRows Kb ν (fun k i => Y (k,i))
  let W := -(∑ i : Fin 3, Y (i,i))
  obtain ⟨htrace,hsym,hpoint,hcontrol⟩ :=
    recover_green_tests U R Y W T D δ hTimes
  -- All five readings use the same rows and the same sign.
  obtain ⟨hZ,hA,_hB,hδZ,_hAweak,_hsplit,_hcross,hboth,_hsum,
    _hsqrt,hvanish,_hcuts⟩ :=
    signed_end_scalar_energies_obey_the_actual_axial_coercivity_estimates
      S hG side c frame hFrame β hSmooth hSelf U J Y hU hJ hY hR hW hz ha hb
      T δ D hT hinc htrace hsym hpoint hcontrol
  have hz₀ : 0 ≤ Z := by
    exact integral_nonneg (fun w => sq_nonneg ‖readZero β (q w)‖)
  obtain ⟨hgap,hjet,hsum,hpair,hweighted,hsqrt⟩ :=
    control_integrals m z a B C δ hC.le hz ha hz₀ hδZ hboth
  have hrows := product_energy U J Y P₀ P₁ PY Z A B C
    hUNorm hJNorm hYNorm hZ hA hboth
  have hzeroRows := product_vanishes P₀ P₁ PY B C hrows.2.2
  exact ⟨hgap,hjet,hboth,hsum,hpair,hweighted,hsqrt,hvanish,
    hrows.1,hrows.2.1,hrows.2.2,hzeroRows⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool),
    ∃ gap C : ℝ, 0 < gap ∧ 0 < C ∧
    ∀ (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) →
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource S.completion ν chart
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
            lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
              (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
          ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν k z)
              (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v j)) = lift z v) →
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (q (t,y)) = 0) →
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 m)
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 m),
        (∀ i, ∀ᵐ w ∂m, P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂m, P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂m, PY k i w = d k i w.1 w.2) →
        Integrable z m → Integrable a m → Integrable b m →
        let Z := ∫ w, z w ∂m
        let A := ∫ w, a w ∂m
        let B := ∫ w, b w ∂m
        gap * Z ≤ B ∧
        A ≤ C * B ∧
        2 * Z + A ≤ C * B ∧
        Z + A ≤ C * B ∧
        (∫ w, z w + a w ∂m) ≤ C * B ∧
        (∫ w, 2 * z w + a w ∂m) ≤ C * B ∧
        Real.sqrt (Z + A) ≤ Real.sqrt C * Real.sqrt B ∧
        (B = 0 → Z = 0 ∧ A = 0) ∧
        Z = 2 * (∑ i, ‖P₀ i‖ ^ 2) ∧
        A = 4 * ((∑ i, ‖P₁ i‖ ^ 2) + ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ∧
        4 * ((∑ i, ‖P₀ i‖ ^ 2) + (∑ i, ‖P₁ i‖ ^ 2) +
          ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ≤ C * B ∧
        (B = 0 → (∀ i, P₀ i = 0) ∧ (∀ i, P₁ i = 0) ∧ (∀ k i, PY k i = 0)) := the_signed_product_end_controls_both_physical_graph_energies.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedProductEndControlsBothPhysicalGraphEnergies
