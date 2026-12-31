import KnotHolonomy.ProofExecution20261113.OriginalSignedEndScalarEnergiesDisintegrateOverTheirActualAxialRows
import KnotHolonomy.ProofExecution20261113.OriginalSignedAxialRowsControlTheirActualResidualEnergies

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000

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
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (HalfRows GraphBaseMeasure curlRows divRow)

open OriginalSignedEndScalarEnergiesDisintegrateOverTheirActualAxialRows
open OriginalSignedAxialRowsControlTheirActualResidualEnergies

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndScalarEnergiesObeyTheActualAxialCoercivityEstimates

universe u

private theorem coercive_norm
    (Z A B D : ℝ) (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : 2 * Z + A ≤ 4 * max 1 (D ^ 2) * B) :
    Z + A ≤ 4 * max 1 (D ^ 2) * B ∧
    Real.sqrt (Z + A) ≤ 2 * max 1 |D| * Real.sqrt B ∧
    (B = 0 → Z = 0 ∧ A = 0) := by
  have hsum : Z + A ≤ 4 * max 1 (D ^ 2) * B := by linarith only [h,hZ]
  have hmax : 0 ≤ max 1 |D| := le_trans (abs_nonneg D) (le_max_right _ _)
  have hs : max 1 (D ^ 2) ≤ (max 1 |D|) ^ 2 := by
    apply max_le
    · have h1 : (1 : ℝ) ≤ max 1 |D| := le_max_left _ _
      calc
        _ = (1 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 2
    · have h2 : |D| ≤ max 1 |D| := le_max_right _ _
      rw [← sq_abs D]
      exact pow_le_pow_left₀ (abs_nonneg D) h2 2
  refine ⟨hsum,Real.sqrt_le_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hmax) (Real.sqrt_nonneg _)
  · rw [mul_pow,Real.sq_sqrt hB,mul_pow]
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hB)
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  · intro hb
    rw [hb,mul_zero] at hsum
    constructor <;> linarith only [hZ,hA,hsum]

section Cuts

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a time strip the mixed term has no reason to vanish. Its sign
comes from expanding the actual residual, before any time integration. -/
private theorem point_split (j r : Fin 3 → H) (w : H) :
    ((∑ i, ‖j i - r i‖ ^ 2) + ‖w‖ ^ 2) + 2 * (∑ i, ⟪j i,r i⟫_ℝ) =
      (∑ i, ‖j i‖ ^ 2) + (∑ i, ‖r i‖ ^ 2) + ‖w‖ ^ 2 := by
  have h : (∑ i, ‖j i - r i‖ ^ 2) =
      ∑ i, (‖j i‖ ^ 2 - 2 * ⟪j i,r i⟫_ℝ + ‖r i‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ => norm_sub_sq_real _ _
  rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

private theorem point_bounds (u j y q δ D : ℝ)
    (hj : 0 ≤ j) (hq : 0 ≤ q)
    (hgap : δ * u ≤ q) (hcontrol : u + y ≤ D ^ 2 * q) :
    δ * (2 * u) ≤ 2 * (j + q) ∧
    2 * (2 * u) + 4 * (j + y) ≤ 4 * max 1 (D ^ 2) * (j + q) := by
  have h₁ : j ≤ max 1 (D ^ 2) * j := by
    calc
      _ = 1 * j := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hj
  have h₂ : u + y ≤ max 1 (D ^ 2) * q :=
    hcontrol.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  constructor
  · linarith only [hj,hgap]
  · linarith only [h₁,h₂]

private theorem mixed_integrable
    (J R : Fin 3 → Lp H 2 AxialLength) :
    Integrable (fun t => ∑ i, ⟪J i t, R i t⟫_ℝ) AxialLength :=
  integrable_finsetSum Finset.univ (f := fun i t => ⟪J i t, R i t⟫_ℝ)
    fun i _ => L2.integrable_inner (𝕜 := ℝ) (J i) (R i)

private theorem integrate_bounds
    (z a e : ℝ → ℝ) (δ D : ℝ)
    (hz : Integrable z AxialLength) (ha : Integrable a AxialLength)
    (he : Integrable e AxialLength)
    (h : ∀ᵐ t ∂AxialLength,
      δ * z t ≤ 2 * e t ∧ 2 * z t + a t ≤ 4 * max 1 (D ^ 2) * e t)
    (s : Set ℝ) :
    δ * (∫ t in s, z t ∂AxialLength) ≤ 2 * (∫ t in s, e t ∂AxialLength) ∧
    2 * (∫ t in s, z t ∂AxialLength) + (∫ t in s, a t ∂AxialLength) ≤
      4 * max 1 (D ^ 2) * (∫ t in s, e t ∂AxialLength) := by
  have hzs := hz.restrict (s := s)
  have has := ha.restrict (s := s)
  have hes := he.restrict (s := s)
  have hδ : (∫ t in s, δ * z t ∂AxialLength) ≤
      ∫ t in s, 2 * e t ∂AxialLength :=
    integral_mono_ae (hzs.const_mul δ) (hes.const_mul 2)
      (ae_restrict_of_ae (h.mono fun _ ht => ht.1))
  have hD : (∫ t in s, 2 * z t + a t ∂AxialLength) ≤
      ∫ t in s, 4 * max 1 (D ^ 2) * e t ∂AxialLength :=
    integral_mono_ae ((hzs.const_mul 2).add has)
      (hes.const_mul (4 * max 1 (D ^ 2)))
      (ae_restrict_of_ae (h.mono fun _ ht => ht.2))
  rw [integral_const_mul,integral_const_mul] at hδ
  rw [integral_add (hzs.const_mul 2) has,
    integral_const_mul,integral_const_mul] at hD
  exact ⟨hδ,hD⟩

private theorem cut_control
    (U J R : Fin 3 → Lp H 2 AxialLength)
    (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength) (W : Lp H 2 AxialLength)
    (δ D : ℝ)
    (hgap : ∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)
    (hcontrol : ∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2))
    (hb : Integrable (fun t => (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2) AxialLength)
    (hz : Integrable (fun t => 2 * (∑ i, ‖U i t‖ ^ 2)) AxialLength)
    (ha : Integrable (fun t => 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2)) AxialLength)
    (s : Set ℝ) :
    let Z := ∫ t in s, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength
    let A := ∫ t in s, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength
    let B := ∫ t in s, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength
    let C := ∫ t in s, ∑ i, ⟪J i t, R i t⟫_ℝ ∂AxialLength
    let E := B + 2 * C
    E = (∫ t in s, (∑ i, ‖J i t‖ ^ 2) + (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) ∧
    δ * Z ≤ 2 * E ∧
    2 * Z + A ≤ 4 * max 1 (D ^ 2) * E := by
  intro Z A B C E
  let e := fun t => (∑ i, ‖J i t‖ ^ 2) + (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2
  let b := fun t => (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2
  let c := fun t => ∑ i, ⟪J i t, R i t⟫_ℝ
  have hb' : Integrable b AxialLength := hb
  have hc : Integrable c AxialLength := mixed_integrable J R
  have split : ∀ t, b t + 2 * c t = e t :=
    fun t => point_split (fun i => J i t) (fun i => R i t) (W t)
  have he : Integrable e AxialLength :=
    (hb.add (hc.const_mul 2)).congr (Eventually.of_forall split)
  have hE : E = ∫ t in s, e t ∂AxialLength := by
    calc
      _ = ∫ t in s, b t + 2 * c t ∂AxialLength := by
        rw [integral_add hb'.restrict (hc.const_mul 2).restrict,integral_const_mul]
      _ = _ := integral_congr_ae (Eventually.of_forall split)
  refine ⟨hE,?_⟩
  rw [hE]
  refine integrate_bounds _ _ e δ D hz ha he ?_ s
  filter_upwards [hgap,hcontrol] with t hg hs
  have hj : 0 ≤ ∑ i, ‖J i t‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have heq : e t = (∑ i, ‖J i t‖ ^ 2) + ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) :=
    add_assoc _ _ _
  rw [heq]
  exact point_bounds _ _ _ _ δ D hj hq hg hs

end Cuts

theorem signed_end_scalar_energies_obey_the_actual_axial_coercivity_estimates :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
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
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let Kb := ASDGeometry.endKnot (K := K) side
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let curl := fun t y =>
        ![d 1 2 t y - d 2 1 t y,d 2 0 t y - d 0 2 t y,d 0 1 t y - d 1 0 t y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ),
        let R : Fin 3 → AxialSlice μ := curlRows Kb ν (fun k i => Y (k,i))
        let W := -(∑ i : Fin 3, Y (i,i))
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y) →
        (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i) →
        (∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y) →
        Integrable z m → Integrable a m → Integrable b m →
        let σ := ASDGeometry.endTimeSign side
        let V := fun i => σ • J i
        ∀ (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ) (δ D : ℝ),
          (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
          (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) →
          (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) →
          (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) →
          (∀ᵐ t ∂AxialLength,
            δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) →
          (∀ᵐ t ∂AxialLength,
            (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) →
          let Z := ∫ w, z w ∂m
          let A := ∫ w, a w ∂m
          let B := ∫ w, b w ∂m
          Z = 2 * (∑ i, ‖U i‖ ^ 2) ∧
          A = 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2) ∧
          B = (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          δ * Z ≤ 2 * B ∧
          A ≤ 4 * (1 + D ^ 2) * B ∧
          B = (∑ i, ‖J i‖ ^ 2) + (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          (∑ i, ⟪J i, R i⟫_ℝ) = 0 ∧
          2 * Z + A ≤ 4 * max 1 (D ^ 2) * B ∧
          Z + A ≤ 4 * max 1 (D ^ 2) * B ∧
          Real.sqrt (Z + A) ≤ 2 * max 1 |D| * Real.sqrt B ∧
          (B = 0 → Z = 0 ∧ A = 0) ∧
          (∀ s : Set ℝ,
            let ms := (AxialLength.restrict s).prod μ
            let C := ∫ t in s, ∑ i, ⟪J i t, R i t⟫_ℝ ∂AxialLength
            let E := (∫ w, b w ∂ms) + 2 * C
            E = (
              ∫ t in s, (∑ i, ‖J i t‖ ^ 2) + (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) ∧
            δ * (∫ w, z w ∂ms) ≤ 2 * E ∧
            2 * (∫ w, z w ∂ms) + (∫ w, a w ∂ms) ≤ 4 * max 1 (D ^ 2) * E) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g F e Dref tensor readZero readOne frame hFrame β hSmooth hSelf
    μ m Kb p q f L j d curl div δstock z a b U J Y R W hU hJ hY hR hW hz ha hb
    σ V T δ D hzero hinc hrep hgood hgap hcontrol Z A B
  obtain ⟨hZI,hAI,hBI,_,hcuts⟩ :=
    signed_end_scalar_energies_disintegrate_over_their_actual_axial_rows
      S hG side c frame hFrame β hSmooth hSelf U J Y hU hJ hY hR hW hz ha hb
  have hsign : |σ| = 1 := by
    cases side <;> norm_num [σ,ASDGeometry.endTimeSign]
  obtain ⟨hsplit,_,_,hcross,_,_,_,hδ,hD,hboth,hB₀,hZ₀,hA₀,hbI,hzI,haI,
      hbi,hzi,hai,_⟩ :=
    signed_axial_rows_control_their_actual_residual_energies
      (Lp ℝ 2 μ) U V R T J Y W σ δ D hzero hinc hrep hgood hsign
      (fun _ => rfl) hgap hcontrol
  have hZ : Z = 2 * (∑ i, ‖U i‖ ^ 2) := hZI.trans hzI
  have hA : A = 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2) := hAI.trans haI
  have hB : B = (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2 := hBI.trans hbI
  have hgap' : δ * Z ≤ 2 * B := by
    rw [hZ,hB]
    exact hδ
  have hcontrol' : A ≤ 4 * (1 + D ^ 2) * B := by
    rw [hA,hB]
    exact hD
  have hcombined : 2 * Z + A ≤ 4 * max 1 (D ^ 2) * B := by
    rw [hZ,hA,hB]
    exact hboth
  have hz₀ : 0 ≤ Z := by
    rw [hZ]
    exact hZ₀
  have ha₀ : 0 ≤ A := by
    rw [hA]
    exact hA₀
  have hb₀ : 0 ≤ B := by
    rw [hB]
    exact hB₀
  obtain ⟨hsum,hnorm,hvanish⟩ := coercive_norm Z A B D hz₀ ha₀ hb₀ hcombined
  refine ⟨hZ,hA,hB,hgap',hcontrol',hB.trans hsplit,hcross,hcombined,
    hsum,hnorm,hvanish,?_⟩
  intro s ms C E
  obtain ⟨hzs,has,hbs⟩ := hcuts s
  have hE : E =
      (∫ t in s, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) + 2 * C :=
    congrArg (fun x => x + 2 * C) hbs
  rw [hE,hzs,has]
  exact cut_control U J R Y W δ D hgap hcontrol hbi hzi hai s

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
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
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let Kb := ASDGeometry.endKnot (K := K) side
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let curl := fun t y =>
        ![d 1 2 t y - d 2 1 t y,d 2 0 t y - d 0 2 t y,d 0 1 t y - d 1 0 t y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ),
        let R : Fin 3 → AxialSlice μ := curlRows Kb ν (fun k i => Y (k,i))
        let W := -(∑ i : Fin 3, Y (i,i))
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y) →
        (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i) →
        (∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y) →
        Integrable z m → Integrable a m → Integrable b m →
        let σ := ASDGeometry.endTimeSign side
        let V := fun i => σ • J i
        ∀ (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ) (δ D : ℝ),
          (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
          (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) →
          (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) →
          (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) →
          (∀ᵐ t ∂AxialLength,
            δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) →
          (∀ᵐ t ∂AxialLength,
            (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) →
          let Z := ∫ w, z w ∂m
          let A := ∫ w, a w ∂m
          let B := ∫ w, b w ∂m
          Z = 2 * (∑ i, ‖U i‖ ^ 2) ∧
          A = 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2) ∧
          B = (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          δ * Z ≤ 2 * B ∧
          A ≤ 4 * (1 + D ^ 2) * B ∧
          B = (∑ i, ‖J i‖ ^ 2) + (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          (∑ i, ⟪J i, R i⟫_ℝ) = 0 ∧
          2 * Z + A ≤ 4 * max 1 (D ^ 2) * B ∧
          Z + A ≤ 4 * max 1 (D ^ 2) * B ∧
          Real.sqrt (Z + A) ≤ 2 * max 1 |D| * Real.sqrt B ∧
          (B = 0 → Z = 0 ∧ A = 0) ∧
          (∀ s : Set ℝ,
            let ms := (AxialLength.restrict s).prod μ
            let C := ∫ t in s, ∑ i, ⟪J i t, R i t⟫_ℝ ∂AxialLength
            let E := (∫ w, b w ∂ms) + 2 * C
            E = (
              ∫ t in s, (∑ i, ‖J i t‖ ^ 2) + (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) ∧
            δ * (∫ w, z w ∂ms) ≤ 2 * E ∧
            2 * (∫ w, z w ∂ms) + (∫ w, a w ∂ms) ≤ 4 * max 1 (D ^ 2) * E) := signed_end_scalar_energies_obey_the_actual_axial_coercivity_estimates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndScalarEnergiesObeyTheActualAxialCoercivityEstimates
