import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows
import KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice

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
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice (AxialLength)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone ASDSectors
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
open OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedBoundedSpatialFamilyReadsEveryIteratedEndJet

universe u

/-- Contracting the signed spatial array uses the same sign for curl
and negative trace, including the cyclic slot with first index two. -/
private theorem contract_spatial_array
    (σ : ℝ) (d : Fin 3 → Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3))
    (h : ∀ k i, d k i = σ * v (k,i)) :
    let c : Fin 3 → ℝ := ![d 1 2 - d 2 1,d 2 0 - d 0 2,d 0 1 - d 1 0]
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
      (![v (1,2) - v (2,1),v (2,0) - v (0,2),v (0,1) - v (1,0)] : Fin 3 → ℝ)
    (∀ i, c i = σ * r i) ∧
      -(∑ i : Fin 3, d i i) = σ * -(∑ i : Fin 3, v (i,i)) := by
  intro c r
  constructor
  · intro i
    fin_cases i
    · change d 1 2 - d 2 1 = σ * (v (1,2) - v (2,1))
      rw [h, h, mul_sub]
    · change d 2 0 - d 0 2 = σ * (v (2,0) - v (0,2))
      rw [h, h, mul_sub]
    · change d 0 1 - d 1 0 = σ * (v (0,1) - v (1,0))
      rw [h, h, mul_sub]
  · rw [mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => h i i)

/-- The common exceptional set can be discarded before projecting to
coordinates. In particular the signed jet uses the ordered pair (k,i). -/
private theorem read_iterated_spatial_array
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (σ : ℝ) (f j : Fin 3 → ℝ → Q → ℝ) (d : Fin 3 → Fin 3 → ℝ → Q → ℝ)
    (u : ℝ → Q → EuclideanSpace ℝ (Fin 3))
    (v : ℝ → Q → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (hf : ∀ t : ℝ, 1 < t → ∀ q i, f i t q = σ * u t q i)
    (hd : ∀ t : ℝ, 1 < t → ∀ q k i, d k i t q = σ * v t q (k,i))
    (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 → Fin 3 → AxialSlice μ)
    (hAll : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
      (∀ i, U i t q = f i t q) ∧
      (∀ i, J i t q = j i t q) ∧
      (∀ k i, Y k i t q = d k i t q)) :
    (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = σ * u t q i) ∧
    (∀ ij : Fin 3 × Fin 3, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
      Y ij.1 ij.2 t q = σ * v t q ij) ∧
    (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = f i t q) ∧
    (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, J i t q = j i t q) ∧
    (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y k i t q = d k i t q) := by
  have ht : ∀ᵐ t ∂AxialLength, 1 < t := ae_restrict_mem measurableSet_Ioi
  have hu (i : Fin 3) : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = f i t q := by
    filter_upwards [hAll] with t h
    filter_upwards [h] with q hq
    exact hq.1 i
  have hj (i : Fin 3) : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, J i t q = j i t q := by
    filter_upwards [hAll] with t h
    filter_upwards [h] with q hq
    exact hq.2.1 i
  have hy (k i : Fin 3) : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y k i t q = d k i t q := by
    filter_upwards [hAll] with t h
    filter_upwards [h] with q hq
    exact hq.2.2 k i
  refine ⟨?_,?_,hu,hj,hy⟩
  · intro i
    filter_upwards [ht,hu i] with t ht' h
    filter_upwards [h] with q hq
    exact hq.trans (hf t ht' q i)
  · rintro ⟨k,i⟩
    filter_upwards [ht,hy k i] with t ht' h
    filter_upwards [h] with q hq
    exact hq.trans (hd t ht' q k i)

/-- The retraction is the identity on the time domain of integration.
Outside it the fixed positive time one gives a well-typed extension even
if the underlying space of fields has no chosen default. -/
private theorem extend_spatial_family
    {Q F : Type*}
    (a : Completion.PositiveTime → F) (B : ℝ) (smooth : F → Prop)
    (u : F → Q → EuclideanSpace ℝ (Fin 3))
    (v : F → Q → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (σ : ℝ) (f : Fin 3 → ℝ → Q → ℝ) (d : Fin 3 → Fin 3 → ℝ → Q → ℝ)
    (ha : ∀ t, smooth (a t))
    (h : ∀ (t : ℝ) (ht : 1 < t) (q : Q),
      let τ : Completion.PositiveTime := ⟨t,zero_lt_one.trans ht⟩
      ‖u (a τ) q‖ ≤ B ∧
      (∀ i, f i t q = σ * u (a τ) q i) ∧
      (∀ k i, d k i t q = σ * v (a τ) q (k,i))) :
    ∃ b : ℝ → F,
      (∀ t : ℝ, 1 < t → smooth (b t)) ∧
      (∀ t : ℝ, 1 < t → ∀ q, ‖u (b t) q‖ ≤ B) ∧
      (∀ t : ℝ, 1 < t → ∀ q i, f i t q = σ * u (b t) q i) ∧
      (∀ t : ℝ, 1 < t → ∀ q k i, d k i t q = σ * v (b t) q (k,i)) := by
  let time : ℝ → Completion.PositiveTime := fun t =>
    if ht : 1 < t then ⟨t,zero_lt_one.trans ht⟩ else ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩
  let b : ℝ → F := fun t => a (time t)
  have agree (t : ℝ) (ht : 1 < t) :
      b t = a ⟨t,zero_lt_one.trans ht⟩ := by
    simp only [b,time,dite_eq_left ht]
  have actual (t : ℝ) (ht : 1 < t) (q : Q) :
      ‖u (b t) q‖ ≤ B ∧
      (∀ i, f i t q = σ * u (b t) q i) ∧
      (∀ k i, d k i t q = σ * v (b t) q (k,i)) := by
    rw [agree t ht]
    exact h t ht q
  exact ⟨b, fun t _ => ha (time t),
    fun t ht q => (actual t ht q).1,
    fun t ht q => (actual t ht q).2.1,
    fun t ht q => (actual t ht q).2.2⟩

/-- An orthogonal sign disappears from the Euclidean energy of an
ordered row. This works equally for the three and the nine entries. -/
private theorem signed_row_norm
    {ι : Type} [Fintype ι] (σ : ℝ) (hσ : |σ| = 1)
    (x : ι → ℝ) (v : EuclideanSpace ℝ ι)
    (hx : ∀ i, x i = σ * v i) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = ‖v‖ := by
  have he : (WithLp.toLp 2 x : EuclideanSpace ℝ ι) = σ • v := by
    ext i
    exact hx i
  rw [he,norm_smul,Real.norm_eq_abs,hσ,one_mul]

private theorem physical_energy_reads
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (σ : ℝ) (hσ : |σ| = 1) (B : ℝ)
    (f : Fin 3 → Q → ℝ) (d : Fin 3 → Fin 3 → Q → ℝ)
    (c : Q → Fin 3 → ℝ) (w : Q → ℝ)
    (u : Q → EuclideanSpace ℝ (Fin 3))
    (v : Q → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (r : Q → EuclideanSpace ℝ (Fin 3)) (b : Q → ℝ)
    (hb : ∀ q, ‖u q‖ ≤ B)
    (h : ∀ q, (∀ i, f i q = σ * u q i) ∧
      (∀ k i, d k i q = σ * v q (k,i)) ∧
      (∀ i, c q i = σ * r q i) ∧ w q = σ * b q) :
    let z := fun q => (WithLp.toLp 2 (fun i => f i q) : EuclideanSpace ℝ (Fin 3))
    let a := fun q => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2 q) :
      EuclideanSpace ℝ (Fin 3 × Fin 3))
    let l := fun q => (WithLp.toLp 2 (c q) : EuclideanSpace ℝ (Fin 3))
    (∀ q, ‖z q‖ ≤ B) ∧
    (∫ q, ‖z q‖ ^ 2 ∂μ) = (∫ q, ‖u q‖ ^ 2 ∂μ) ∧
    (∫ q, ‖a q‖ ^ 2 ∂μ) = (∫ q, ‖v q‖ ^ 2 ∂μ) ∧
    (∫ q, ‖l q‖ ^ 2 ∂μ) = (∫ q, ‖r q‖ ^ 2 ∂μ) ∧
    (∫ q, w q ^ 2 ∂μ) = (∫ q, b q ^ 2 ∂μ) := by
  intro z a l
  have hz (q : Q) : ‖z q‖ = ‖u q‖ :=
    signed_row_norm σ hσ (fun i => f i q) (u q) (h q).1
  have ha (q : Q) : ‖a q‖ = ‖v q‖ :=
    signed_row_norm σ hσ (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2 q)
      (v q) (fun ij => (h q).2.1 ij.1 ij.2)
  have hl (q : Q) : ‖l q‖ = ‖r q‖ :=
    signed_row_norm σ hσ (c q) (r q) (h q).2.2.1
  have hw (q : Q) : w q ^ 2 = b q ^ 2 := by
    rw [(h q).2.2.2,mul_pow,← sq_abs σ,hσ,one_pow,one_mul]
  refine ⟨fun q => (hz q).trans_le (hb q),?_,?_,?_,?_⟩
  · exact integral_congr_ae (Eventually.of_forall fun q => congrArg (· ^ 2) (hz q))
  · exact integral_congr_ae (Eventually.of_forall fun q => congrArg (· ^ 2) (ha q))
  · exact integral_congr_ae (Eventually.of_forall fun q => congrArg (· ^ 2) (hl q))
  · exact integral_congr_ae (Eventually.of_forall hw)

/-- Choose the smooth family and its uniform bound before an iterated
representative is supplied. The pointwise coefficient identities also
identify the physical energies on every genuine slice, including curl
and the negative trace, without assuming
that the selected frame gives measurable coefficients at every time. -/
theorem the_selected_bounded_spatial_family_reads_every_iterated_end_jet :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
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
      let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let f := fun (i : Fin 3) r y =>
        β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let j := fun (i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let Kb := ASDGeometry.endKnot (K := K) side
      let d := fun (k i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) k.succ,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let curl := fun r y =>
        ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG.metric.1)
      let e := patchedConeFrame Kb (ν : ℝ) 1
      let gb := BoundaryConeMetric.metric Kb (ν : ℝ) hn
      let Db := trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ
      let F := ∀ q : EndBase K side, TangentSpace (𝓡 3) q →L[ℝ] ℝ
      let A := fun (a : F) (q : EndBase K side) =>
        ContinuousMultilinearMap.ofSubsingleton ℝ
          (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      let readZero := fun (a : F) (q : EndBase K side) =>
        (WithLp.toLp 2 (fun i => a q (e q i)) : EuclideanSpace ℝ (Fin 3))
      let readJet := fun (a : F) (q : EndBase K side) =>
        (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
          jetAt ℝ gb Db (A a) 1 q ![e q ij.1,e q ij.2]) :
          EuclideanSpace ℝ (Fin 3 × Fin 3))
      let rot := fun (a : F) (q : EndBase K side) =>
        let v := readJet a q
        (WithLp.toLp 2 (![v (1,2) - v (2,1),v (2,0) - v (0,2),v (0,1) - v (1,0)] :
          Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3))
      let negTrace := fun (a : F) (q : EndBase K side) => -(∑ i : Fin 3, readJet a q (i,i))
      ∃ (a : ℝ → F) (B : ℝ),
        0 ≤ B ∧
        (∀ t : ℝ, 1 < t → SmoothTensor ℝ (A (a t))) ∧
        (∀ t : ℝ, 1 < t → ∀ q, ‖readZero (a t) q‖ ≤ B) ∧
        (∀ t : ℝ, 1 < t → ∀ q,
          (∀ i, f i t q = σ * readZero (a t) q i) ∧
          (∀ k i, d k i t q = σ * readJet (a t) q (k,i)) ∧
          (∀ i, curl t q i = σ * rot (a t) q i) ∧
          div t q = σ * negTrace (a t) q) ∧
        (∀ t : ℝ, 1 < t →
          let u := fun q => (WithLp.toLp 2 (fun i => f i t q) : EuclideanSpace ℝ (Fin 3))
          let v := fun q => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2 t q) :
            EuclideanSpace ℝ (Fin 3 × Fin 3))
          let l := fun q => (WithLp.toLp 2 (curl t q) : EuclideanSpace ℝ (Fin 3))
          (∀ q, ‖u q‖ ≤ B) ∧
          (∫ q, ‖u q‖ ^ 2 ∂μ) = (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) ∧
          (∫ q, ‖v q‖ ^ 2 ∂μ) = (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) ∧
          (∫ q, ‖l q‖ ^ 2 ∂μ) = (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) ∧
          (∫ q, div t q ^ 2 ∂μ) = (∫ q, negTrace (a t) q ^ 2 ∂μ)) ∧
        ∀ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 → Fin 3 → AxialSlice μ),
          (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
            (∀ i, U i t q = f i t q) ∧
            (∀ i, J i t q = j i t q) ∧
            (∀ k i, Y k i t q = d k i t q)) →
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = σ * readZero (a t) q i) ∧
          (∀ ij : Fin 3 × Fin 3, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
            Y ij.1 ij.2 t q = σ * readJet (a t) q ij) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = f i t q) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, J i t q = j i t q) ∧
          (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y k i t q = d k i t q) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ σ frame hFrame β hSmooth hSelf hCompact hLift z f j Kb d curl div
    hn e gb Db F A readZero readJet rot negTrace
  obtain ⟨a₀,B,hB,hSmooth₀,hRows⟩ :=
    the_same_original_supported_sample_has_bounded_actual_spatial_value_and_every_signed_jet
      S hG side c frame hFrame β hSmooth hSelf hCompact hLift
  obtain ⟨a,ha,hBound,hf,hd⟩ :=
    extend_spatial_family a₀ B (fun w : F => SmoothTensor ℝ (A w))
      readZero readJet σ f d hSmooth₀ hRows
  have hActual (t : ℝ) (ht : 1 < t) (q : EndBase K side) :
      (∀ i, f i t q = σ * readZero (a t) q i) ∧
      (∀ k i, d k i t q = σ * readJet (a t) q (k,i)) ∧
      (∀ i, curl t q i = σ * rot (a t) q i) ∧
      div t q = σ * negTrace (a t) q := by
    have hSpatial : ∀ k i, d k i t q = σ * readJet (a t) q (k,i) :=
      hd t ht q
    have hContract :=
      contract_spatial_array σ (fun k i => d k i t q) (readJet (a t) q) hSpatial
    exact ⟨hf t ht q,hSpatial,hContract.1,hContract.2⟩
  refine ⟨a,B,hB,ha,hBound,hActual,?_,?_⟩
  · intro t ht
    have hσ : |σ| = 1 := by cases side <;> norm_num [σ, ASDGeometry.endTimeSign]
    exact physical_energy_reads μ σ hσ B
      (fun i => f i t) (fun k i => d k i t) (curl t) (div t)
      (readZero (a t)) (readJet (a t)) (rot (a t)) (negTrace (a t))
      (hBound t ht) (hActual t ht)
  · intro U J Y hAll
    exact read_iterated_spatial_array μ σ f j d
      (fun t => readZero (a t)) (fun t => readJet (a t))
      hf hd U J Y hAll

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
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
      let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let f := fun (i : Fin 3) r y =>
        β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let j := fun (i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let Kb := ASDGeometry.endKnot (K := K) side
      let d := fun (k i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) k.succ,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let curl := fun r y =>
        ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG.metric.1)
      let e := patchedConeFrame Kb (ν : ℝ) 1
      let gb := BoundaryConeMetric.metric Kb (ν : ℝ) hn
      let Db := trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ
      let F := ∀ q : EndBase K side, TangentSpace (𝓡 3) q →L[ℝ] ℝ
      let A := fun (a : F) (q : EndBase K side) =>
        ContinuousMultilinearMap.ofSubsingleton ℝ
          (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      let readZero := fun (a : F) (q : EndBase K side) =>
        (WithLp.toLp 2 (fun i => a q (e q i)) : EuclideanSpace ℝ (Fin 3))
      let readJet := fun (a : F) (q : EndBase K side) =>
        (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
          jetAt ℝ gb Db (A a) 1 q ![e q ij.1,e q ij.2]) :
          EuclideanSpace ℝ (Fin 3 × Fin 3))
      let rot := fun (a : F) (q : EndBase K side) =>
        let v := readJet a q
        (WithLp.toLp 2 (![v (1,2) - v (2,1),v (2,0) - v (0,2),v (0,1) - v (1,0)] :
          Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3))
      let negTrace := fun (a : F) (q : EndBase K side) => -(∑ i : Fin 3, readJet a q (i,i))
      ∃ (a : ℝ → F) (B : ℝ),
        0 ≤ B ∧
        (∀ t : ℝ, 1 < t → SmoothTensor ℝ (A (a t))) ∧
        (∀ t : ℝ, 1 < t → ∀ q, ‖readZero (a t) q‖ ≤ B) ∧
        (∀ t : ℝ, 1 < t → ∀ q,
          (∀ i, f i t q = σ * readZero (a t) q i) ∧
          (∀ k i, d k i t q = σ * readJet (a t) q (k,i)) ∧
          (∀ i, curl t q i = σ * rot (a t) q i) ∧
          div t q = σ * negTrace (a t) q) ∧
        (∀ t : ℝ, 1 < t →
          let u := fun q => (WithLp.toLp 2 (fun i => f i t q) : EuclideanSpace ℝ (Fin 3))
          let v := fun q => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2 t q) :
            EuclideanSpace ℝ (Fin 3 × Fin 3))
          let l := fun q => (WithLp.toLp 2 (curl t q) : EuclideanSpace ℝ (Fin 3))
          (∀ q, ‖u q‖ ≤ B) ∧
          (∫ q, ‖u q‖ ^ 2 ∂μ) = (∫ q, ‖readZero (a t) q‖ ^ 2 ∂μ) ∧
          (∫ q, ‖v q‖ ^ 2 ∂μ) = (∫ q, ‖readJet (a t) q‖ ^ 2 ∂μ) ∧
          (∫ q, ‖l q‖ ^ 2 ∂μ) = (∫ q, ‖rot (a t) q‖ ^ 2 ∂μ) ∧
          (∫ q, div t q ^ 2 ∂μ) = (∫ q, negTrace (a t) q ^ 2 ∂μ)) ∧
        ∀ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 → Fin 3 → AxialSlice μ),
          (∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
            (∀ i, U i t q = f i t q) ∧
            (∀ i, J i t q = j i t q) ∧
            (∀ k i, Y k i t q = d k i t q)) →
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = σ * readZero (a t) q i) ∧
          (∀ ij : Fin 3 × Fin 3, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
            Y ij.1 ij.2 t q = σ * readJet (a t) q ij) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, U i t q = f i t q) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, J i t q = j i t q) ∧
          (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ, Y k i t q = d k i t q) := the_selected_bounded_spatial_family_reads_every_iterated_end_jet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedBoundedSpatialFamilyReadsEveryIteratedEndJet
