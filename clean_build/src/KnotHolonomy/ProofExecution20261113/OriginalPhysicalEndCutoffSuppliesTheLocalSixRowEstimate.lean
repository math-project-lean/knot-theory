import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open KnotHolonomy.Dots.Development
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (Core valueRead jetRead)
open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
open OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
open OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
open OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffSuppliesTheLocalSixRowEstimate

universe u

private abbrev V3 := EuclideanSpace ℝ (Fin 3)
private abbrev V4 := EuclideanSpace ℝ (Fin 4)
private abbrev V6 := EuclideanSpace ℝ (Fin 6)

private def pack (x y : V3) : V6 :=
  WithLp.toLp 2 ![x 0,x 1,x 2,y 0,y 1,y 2]

private theorem pack_zero : pack 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Keep the graph error in the graph norm for integration, but turn
the exterior read into the four real squares used in the chart estimate. -/
private theorem density
    (row a curl : V3) (δ : V4) (d ρ D : ℝ)
    (hrow : row = a) (hd : d ∈ Icc (0 : ℝ) 1)
    (hD : D = 2 * (d ^ 2 * ‖δ‖ ^ 2 + ‖ρ • (row - curl)‖ ^ 2)) :
    D = 2 * (d ^ 2 * (∑ j : Fin 4, (δ j) ^ 2) + ‖ρ • (a - curl)‖ ^ 2) ∧
    0 ≤ D ∧ D ≤ 2 * ‖δ‖ ^ 2 + 2 * ‖ρ • (row - curl)‖ ^ 2 := by
  have hδ : ‖δ‖ ^ 2 = ∑ j : Fin 4, (δ j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.norm_eq_abs, sq_abs]
  have hs : d ^ 2 ≤ 1 := by
    calc
      d ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hd.1 hd.2 2
      _ = 1 := one_pow _
  have hm : d ^ 2 * ‖δ‖ ^ 2 ≤ ‖δ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖δ‖)).trans_eq (one_mul _)
  refine ⟨?_,?_,?_⟩
  · rw [hD, hrow, hδ]
  · rw [hD]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  · rw [hD, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl

/-- At the two closed ends the derivative vanishes. The lower end
therefore has the original six coordinates and the upper end has zero
density even when the uncut exterior read is nonzero. -/
private theorem constant_regions
    (row value curl : V3) (δ : V4) (u : V6) (D σ t : ℝ)
    (χ χ' : ℝ → ℝ)
    (hlo : ∀ s ≤ (5 : ℝ) / 4, χ s = 0 ∧ χ' s = 0)
    (hhi : ∀ s ≥ (7 : ℝ) / 4, χ s = 1 ∧ χ' s = 0)
    (hu : u = pack ((1 - χ t) • row - (σ * χ' t) • value) ((1 - χ t) • row))
    (hD : D = 2 * ((1 - χ t) ^ 2 * ‖δ‖ ^ 2 + ‖χ' t • (row - curl)‖ ^ 2)) :
    (t ≤ 5 / 4 → u = pack row row ∧ D = 2 * ‖δ‖ ^ 2) ∧
    (7 / 4 ≤ t → u = 0 ∧ D = 0) := by
  constructor
  · intro ht
    obtain ⟨hχ,hr⟩ := hlo t ht
    constructor
    · rw [hu,hχ,hr,sub_zero,mul_zero,zero_smul,sub_zero,one_smul]
    · rw [hD,hχ,hr,sub_zero,one_pow,one_mul,zero_smul,norm_zero]
      ring
  · intro ht
    obtain ⟨hχ,hr⟩ := hhi t ht
    constructor
    · simp only [hu,hχ,hr,sub_self,mul_zero,zero_smul,pack_zero]
    · rw [hD,hχ,hr,sub_self,zero_smul,norm_zero]
      ring

/-- Exchanging the two blocks implements the same complementary-pair
permutation as the pairing on the end. -/
private theorem packed_pairing (x y : V3) :
    let e := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V6 ≃ₗᵢ[ℝ] V6 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    inner ℝ (pack x y) (J (pack x y)) = 2 * inner ℝ x y := by
  intro e J
  have hswap : J (pack x y) = pack y x := by
    ext i
    fin_cases i <;> rfl
  have hblocks : inner ℝ (pack x y) (pack y x) =
      inner ℝ x y + inner ℝ y x := by
    simp only [PiLp.inner_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, add_assoc]
    rfl
  rw [hswap,hblocks,real_inner_comm y x,two_mul]

/-- The two three-component blocks are disjoint. Use their actual
Euclidean norms so no normalization of the six-vector is implicit. -/
private theorem packed_norm (x y : V3) :
    ‖pack x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change ‖x 0‖ ^ 2 + (‖x 1‖ ^ 2 + (‖x 2‖ ^ 2 +
      (‖y 0‖ ^ 2 + (‖y 1‖ ^ 2 + ‖y 2‖ ^ 2)))) =
    (‖x 0‖ ^ 2 + (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2)) +
      (‖y 0‖ ^ 2 + (‖y 1‖ ^ 2 + ‖y 2‖ ^ 2))
  simp only [add_assoc]

/-- Subtract the cutoff self-dual row before taking the norm. Only
the mixed block remains and the time orientation drops out by σ² = 1. -/
private theorem mixed_norm
    (y value : V3) (σ ρ : ℝ) (hs : σ ^ 2 = 1) :
    ‖pack (y - (σ * ρ) • value) y - pack y y‖ ^ 2 = ‖ρ • value‖ ^ 2 := by
  let x := (σ * ρ) • value
  have he : pack (y - x) y - pack y y = pack (-x) 0 := by
    have ht (i : Fin 3) : (y i - x i) - y i = -(x i) := by abel
    have hsp (i : Fin 3) : y i - y i = 0 := sub_self _
    ext i
    fin_cases i
    · exact ht 0
    · exact ht 1
    · exact ht 2
    · exact hsp 0
    · exact hsp 1
    · exact hsp 2
  change ‖pack (y - x) y - pack y y‖ ^ 2 = _
  rw [he, packed_norm, norm_neg, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hsign : ‖σ‖ ^ 2 = 1 := by
    rw [Real.norm_eq_abs, sq_abs, hs]
  change ‖(σ * ρ) • value‖ ^ 2 = _
  rw [mul_smul, norm_smul, mul_pow, hsign, one_mul]

set_option linter.unusedVariables false in
theorem physical_end_cutoff_supplies_the_local_six_row_estimate :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let H := actualCompletedHeight disk
    let L := fun y => H (C.symm y).val
    let l := fun y => 1 - χ (L y)
    let t := w.2.val
    let σ := ASDGeometry.endTimeSign e
    let ρ := χ' t
    ∀ (hn : (ν : ℝ) ≠ 0) (m : ℕ) (b : Fin m → Core k ν hn)
      (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
    let V₃ := EuclideanSpace ℝ (Fin 3)
    let value := ∑ i, g i t • valueRead k ν (b i).val w.1
    let curl := ∑ i, g i t •
      (let U := jetRead k ν hn (b i).val w.1
       (WithLp.toLp 2 ![U (1,2) - U (2,1), U (2,0) - U (0,2), U (0,1) - U (1,0)] : V₃))
    let primitive := fun (τ : ℝ) (p : EndBase K e) => ∑ i, g i τ • (b i).val p
    let t₄ := extChartAt (𝓡 4) q
    let T : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t₄.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
    let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
    let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (T y)
    ∀ β : Forms,
        (∀ a : NativeEndCylinder K e,
          let p : D := (a.1,⟨a.2.val,lt_trans (by norm_num : (0 : ℝ) < 1)
            (show (1 : ℝ) < a.2.val from a.2.property)⟩)
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s h : ℝ),
            β (c a).val ![V p v s,V p u h] =
              -χ' a.2.val * (s * primitive a.2.val a.1 u - h * primitive a.2.val a.1 v)) →
    ∀ γ : Forms,
    let Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := coord γ
    let Γ : Forms := fun p => (1 - χ (H p.val)) • γ p + β p
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := coord Γ
    (∃ U ∈ 𝓝 z, ContDiffOn ℝ ∞ Z U) →
    ∀ A : V₃,
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) →
    (∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) →
    let e₁ := frame (c w)
    let row := (WithLp.toLp 2 (fun i : Fin 3 => γ q ![e₁ 0,e₁ i.succ]) : V₃)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let six : V₃ → V₃ → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let readSix := fun (α : Forms) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) : V₂)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let d := 1 - χ t
    let error := ρ • (row - curl)
    let cut := six (d • row - (σ * ρ) • value) (d • row)
    let std := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let metric := fun i => (mfderiv (𝓡 4) (𝓡 4) C q
      (CovariantSobolev.metricFrame S.metricData.metric q i) : Model 4)
    let estimate := fun (e₀ : Fin 4 → Model 4) =>
      ∀ (δ : EuclideanSpace ℝ (Fin 4)),
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (δ j : ℂ)) →
      ∀ (u : V₂) (D₀ : ℝ),
      u = cut → D₀ = 2 * (d ^ 2 * ‖δ‖ ^ 2 + ‖error‖ ^ 2) →
        u = readSix Γ ∧
        u = six (d • A - (σ * ρ) • value) (d • A) ∧
        D₀ = 2 * (d ^ 2 * (∑ j : Fin 4, (δ j) ^ 2) + ‖ρ • (A - curl)‖ ^ 2) ∧
        0 ≤ D₀ ∧ D₀ ≤ 2 * ‖δ‖ ^ 2 + 2 * ‖error‖ ^ 2 ∧
        inner ℝ u (J u) = 2 * inner ℝ (d • A - (σ * ρ) • value) (d • A) ∧
        ‖readSix γ‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧
        ‖u‖ ^ 2 = ‖d • A - (σ * ρ) • value‖ ^ 2 + ‖d • A‖ ^ 2 ∧
        ‖u - six (d • A) (d • A)‖ ^ 2 = ‖ρ • value‖ ^ 2 ∧
        (t ≤ 5 / 4 → u = readSix γ ∧ D₀ = 2 * ‖δ‖ ^ 2) ∧
        (7 / 4 ≤ t → u = 0 ∧ D₀ = 0) ∧
          (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₀)
    estimate (fun i => std i) ∧ estimate metric := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E q C z k f V H L l t σ ρ hn m b g hg
    V₃ value curl primitive t₄ T Forms coord β hβ γ Z Γ a₀ hZ A ht hs
    e₁ row V₂ six readSix perm J d error cut std metric estimate
  obtain ⟨O,B,ho,hz,_,hl,hZO,hB,_,_,_,_,_,_,hgerm,_,_,_,_,_,hlv,hsign,hlt,hls,
    _,hvalue,hcurl,_,_,_,_,hrow,_,hγ,_,_,hΓ,_,_⟩ :=
    physical_end_cutoff_reads_its_actual_corrected_coordinates
      S hG χ χ' hχ hd hc hbox hlo hhi e c frame hframe w hn m b g hg
        β hβ γ hZ A ht hs
  have hread : row = A := hrow
  have hbefore : readSix γ = six row row := by
    rw [hread]
    exact hγ
  have hafter : readSix Γ = six (d • A - (σ * ρ) • value) (d • A) := hΓ
  have hcut : cut = six (d • A - (σ * ρ) • value) (d • A) := by
    change six (d • row - (σ * ρ) • value) (d • row) = _
    rw [hread]
  have hdI : d ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hbox t).2, sub_le_self _ (hbox t).1⟩
  have build (e₀ : Fin 4 → Model 4) : estimate e₀ := by
    intro δ hδ u D₀ hu hD
    obtain ⟨hcost,hpos,hbound⟩ := density row A curl δ d ρ D₀ hread hdI hD
    obtain ⟨hlow,hhigh⟩ :=
      constant_regions row value curl δ u D₀ σ t χ χ' hlo hhi hu hD
    have hsix : u = six (d • A - (σ * ρ) • value) (d • A) := hu.trans hcut
    refine ⟨hsix.trans hafter.symm,hsix,hcost,hpos,hbound,
      ?_,?_,?_,?_,?_,hhigh,?_⟩
    · rw [hsix]
      exact packed_pairing (d • A - (σ * ρ) • value) (d • A)
    · have hbase : readSix γ = pack A A := hγ
      rw [hbase,packed_norm,two_mul]
    · rw [hsix]
      exact packed_norm (d • A - (σ * ρ) • value) (d • A)
    · rw [hsix]
      exact mixed_norm (d • A) value σ ρ hsign
    · intro h
      obtain ⟨hv,he⟩ := hlow h
      exact ⟨hv.trans hbefore.symm,he⟩
    · refine ⟨O,l,Z,B,d,ρ,σ,A,value,curl,(fun i => δ i),
        ho,hz,hl,hZO,hB,?_⟩
      intro a
      exact ⟨hgerm,hlv,hlt,hls,ht,hs,hvalue,hcurl,hδ,hsign,hsix,hcost.ge⟩
  exact ⟨build (fun i => std i), build metric⟩

set_option linter.unusedVariables false in
private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let H := actualCompletedHeight disk
    let L := fun y => H (C.symm y).val
    let l := fun y => 1 - χ (L y)
    let t := w.2.val
    let σ := ASDGeometry.endTimeSign e
    let ρ := χ' t
    ∀ (hn : (ν : ℝ) ≠ 0) (m : ℕ) (b : Fin m → Core k ν hn)
      (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
    let V₃ := EuclideanSpace ℝ (Fin 3)
    let value := ∑ i, g i t • valueRead k ν (b i).val w.1
    let curl := ∑ i, g i t •
      (let U := jetRead k ν hn (b i).val w.1
       (WithLp.toLp 2 ![U (1,2) - U (2,1), U (2,0) - U (0,2), U (0,1) - U (1,0)] : V₃))
    let primitive := fun (τ : ℝ) (p : EndBase K e) => ∑ i, g i τ • (b i).val p
    let t₄ := extChartAt (𝓡 4) q
    let T : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t₄.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
    let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
    let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (T y)
    ∀ β : Forms,
        (∀ a : NativeEndCylinder K e,
          let p : D := (a.1,⟨a.2.val,lt_trans (by norm_num : (0 : ℝ) < 1)
            (show (1 : ℝ) < a.2.val from a.2.property)⟩)
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s h : ℝ),
            β (c a).val ![V p v s,V p u h] =
              -χ' a.2.val * (s * primitive a.2.val a.1 u - h * primitive a.2.val a.1 v)) →
    ∀ γ : Forms,
    let Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := coord γ
    let Γ : Forms := fun p => (1 - χ (H p.val)) • γ p + β p
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := coord Γ
    (∃ U ∈ 𝓝 z, ContDiffOn ℝ ∞ Z U) →
    ∀ A : V₃,
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) →
    (∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) →
    let e₁ := frame (c w)
    let row := (WithLp.toLp 2 (fun i : Fin 3 => γ q ![e₁ 0,e₁ i.succ]) : V₃)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let six : V₃ → V₃ → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let readSix := fun (α : Forms) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) : V₂)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let d := 1 - χ t
    let error := ρ • (row - curl)
    let cut := six (d • row - (σ * ρ) • value) (d • row)
    let std := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let metric := fun i => (mfderiv (𝓡 4) (𝓡 4) C q
      (CovariantSobolev.metricFrame S.metricData.metric q i) : Model 4)
    let estimate := fun (e₀ : Fin 4 → Model 4) =>
      ∀ (δ : EuclideanSpace ℝ (Fin 4)),
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (δ j : ℂ)) →
      ∀ (u : V₂) (D₀ : ℝ),
      u = cut → D₀ = 2 * (d ^ 2 * ‖δ‖ ^ 2 + ‖error‖ ^ 2) →
        u = readSix Γ ∧
        u = six (d • A - (σ * ρ) • value) (d • A) ∧
        D₀ = 2 * (d ^ 2 * (∑ j : Fin 4, (δ j) ^ 2) + ‖ρ • (A - curl)‖ ^ 2) ∧
        0 ≤ D₀ ∧ D₀ ≤ 2 * ‖δ‖ ^ 2 + 2 * ‖error‖ ^ 2 ∧
        inner ℝ u (J u) = 2 * inner ℝ (d • A - (σ * ρ) • value) (d • A) ∧
        ‖readSix γ‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧
        ‖u‖ ^ 2 = ‖d • A - (σ * ρ) • value‖ ^ 2 + ‖d • A‖ ^ 2 ∧
        ‖u - six (d • A) (d • A)‖ ^ 2 = ‖ρ • value‖ ^ 2 ∧
        (t ≤ 5 / 4 → u = readSix γ ∧ D₀ = 2 * ‖δ‖ ^ 2) ∧
        (7 / 4 ≤ t → u = 0 ∧ D₀ = 0) ∧
          (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₀)
    estimate (fun i => std i) ∧ estimate metric := physical_end_cutoff_supplies_the_local_six_row_estimate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffSuppliesTheLocalSixRowEstimate
