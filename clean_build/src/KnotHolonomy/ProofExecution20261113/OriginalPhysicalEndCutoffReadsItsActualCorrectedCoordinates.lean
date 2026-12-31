import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCorrectionHasItsActualExteriorGerm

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
open OriginalPhysicalEndCorrectionHasItsActualExteriorGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates

universe u

private abbrev Two := Model 4 [⋀^Fin 2]→L[ℝ] ℂ
private abbrev RealTwo := Model 4 [⋀^Fin 2]→L[ℝ] ℝ

/-- Complexification and pullback preserve the real cutoff sum pointwise.
This is used on the whole open chart, including both constant regions. -/
private theorem coordinate_sum
    (T : Model 4 →L[ℝ] Model 4) (r : ℝ) (γ β : RealTwo) :
    (Complex.ofRealCLM.compContinuousAlternatingMap (r • γ + β)).compContinuousLinearMap T =
      r • (Complex.ofRealCLM.compContinuousAlternatingMap γ).compContinuousLinearMap T +
        (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap T := by
  apply ContinuousAlternatingMap.ext
  intro v
  change Complex.ofRealCLM (r • γ (T ∘ v) + β (T ∘ v)) =
    r • Complex.ofRealCLM (γ (T ∘ v)) + Complex.ofRealCLM (β (T ∘ v))
  rw [map_add, map_smul]

/-- Recover the mixed and purely spatial coefficients of the correction
itself. The calculation never divides by the cutoff or its derivative. -/
private theorem correction_rows
    (f : Fin 4 → Model 4) (Z β Γ : Two) (d r : ℝ)
    (v : EuclideanSpace ℝ (Fin 3))
    (hΓ : Γ = d • Z + β)
    (ht : ∀ i : Fin 3, Γ ![f 0,f i.succ] =
      d • Z ![f 0,f i.succ] - r • (v i : ℂ))
    (hs : ∀ i j : Fin 3, Γ ![f i.succ,f j.succ] =
      d • Z ![f i.succ,f j.succ]) :
    (∀ i : Fin 3, β ![f 0,f i.succ] = -(r • (v i : ℂ))) ∧
    (∀ i j : Fin 3, β ![f i.succ,f j.succ] = 0) := by
  have hread (x : Fin 2 → Model 4) : Γ x = d • Z x + β x := by
    exact congrArg (fun a : Two => a x) hΓ
  constructor
  · intro i
    apply add_left_cancel (a := d • Z ![f 0,f i.succ])
    rw [← hread, ht, sub_eq_add_neg]
  · intro i j
    apply add_left_cancel (a := d • Z ![f i.succ,f j.succ])
    rw [← hread, hs, add_zero]

/-- Pull a pair back through the inverse chart at the actual cylinder point.
The form is based at the inverse image until the last equality. -/
private theorem physical_pair
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P]
    (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (q : P) (E : Fin 4 → TangentSpace (𝓡 4) q) :
    let c := chartAt (Model 4) q
    let t := extChartAt (𝓡 4) q
    let T : Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm (c q)) :=
      mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) (c q)
    let Y := (Complex.ofRealCLM.compContinuousAlternatingMap
      (β (t.symm (c q)))).compContinuousLinearMap T
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) c q (E i) : Model 4)
    ∀ i j, Y ![f i,f j] = (β q ![E i,E j] : ℂ) := by
  intro c t T Y f i j
  have hq : q ∈ t.source := mem_extChartAt_source q
  let L := mfderiv (𝓡 4) (𝓡 4) c q
  have hTL : T.comp L = ContinuousLinearMap.id ℝ (Model 4) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := q) hq
  have hinv (a : Fin 4) : T (f a) = E a :=
    congrArg (fun D : Model 4 →L[ℝ] Model 4 => D (E a)) hTL
  have hp : T ∘ ![f i,f j] = (![E i,E j] : Fin 2 → Model 4) := by
    funext r
    fin_cases r
    · exact hinv i
    · exact hinv j
  change (β (t.symm (c q)) (T ∘ ![f i,f j]) : ℂ) = _
  rw [hp]
  exact congrArg (fun p : P => (β p ![E i,E j] : ℂ)) (t.left_inv hq)

/-- Read the real pair values in the exact order used by the two rows
of the end representative. -/
private theorem physical_rows
    (Y : Two) (f : Fin 4 → Model 4) (r : Fin 4 → Fin 4 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3))
    (hp : ∀ i j, Y ![f i,f j] = (r i j : ℂ))
    (ht : ∀ i : Fin 3, Y ![f 0,f i.succ] = (x i : ℂ))
    (hs : ∀ i : Fin 3,
      ![Y ![f 2,f 3],Y ![f 3,f 1],Y ![f 1,f 2]] i = (y i : ℂ)) :
    (WithLp.toLp 2 (fun i : Fin 3 => r 0 i.succ) : EuclideanSpace ℝ (Fin 3)) = x ∧
    (WithLp.toLp 2 ![r 2 3,r 3 1,r 1 2] : EuclideanSpace ℝ (Fin 3)) = y ∧
    (WithLp.toLp 2 (fun j : Fin 6 =>
      r (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond j)) :
        EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 ![x 0,x 1,x 2,y 0,y 1,y 2] := by
  have htime (i : Fin 3) : r 0 i.succ = x i :=
    Complex.ofReal_injective ((hp 0 i.succ).symm.trans (ht i))
  have h23 : r 2 3 = y 0 :=
    Complex.ofReal_injective ((hp 2 3).symm.trans (hs 0))
  have h31 : r 3 1 = y 1 :=
    Complex.ofReal_injective ((hp 3 1).symm.trans (hs 1))
  have h12 : r 1 2 = y 2 :=
    Complex.ofReal_injective ((hp 1 2).symm.trans (hs 2))
  refine ⟨?_,?_,?_⟩
  · ext i
    exact htime i
  · ext i
    fin_cases i
    · exact h23
    · exact h31
    · exact h12
  · ext j
    fin_cases j
    · exact htime 0
    · exact htime 1
    · exact htime 2
    · exact h23
    · exact h31
    · exact h12

theorem physical_end_cutoff_reads_its_actual_corrected_coordinates :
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
    ∃ (O : Set (Model 4)) (B : Model 4 → Model 4 [⋀^Fin 1]→L[ℝ] ℂ),
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      let F := fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ l y).smulRight (B y))
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ l O ∧ ContDiffOn ℝ ∞ Z O ∧ ContDiffOn ℝ ∞ B O ∧
      ContDiffOn ℝ ∞ (extDeriv B) O ∧ ContDiffOn ℝ ∞ a O ∧
      ContDiffOn ℝ ∞ a₀ O ∧ ContDiffAt ℝ ∞ a₀ z ∧
      EqOn (coord β) F O ∧
      EqOn a₀ (fun y => l y • Z y + F y) O ∧
      a₀ =ᶠ[𝓝 z] a ∧ extDeriv a₀ =ᶠ[𝓝 z] extDeriv a ∧
      (∀ y ∈ O, L y ≤ 5 / 4 → a₀ y = Z y) ∧
      (∀ y ∈ O, 7 / 4 ≤ L y → a₀ y = 0) ∧
      (∀ y ∈ O, L y ≤ 5 / 4 ∨ 7 / 4 ≤ L y → coord β y = 0) ∧
      H q.val = t ∧ l z = 1 - χ t ∧ σ ^ 2 = 1 ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      B z ![f 0] = 0 ∧
      (∀ i : Fin 3, B z ![f i.succ] = (value i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (curl i : ℂ)) ∧
      (∀ i : Fin 3, a₀ z ![f 0,f i.succ] =
        (((1 - χ t) • A - (σ * ρ) • value) i : ℂ)) ∧
      (∀ i : Fin 3,
        ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i =
          (((1 - χ t) • A) i : ℂ)) ∧
      (∀ i : Fin 3, coord β z ![f 0,f i.succ] = -((σ * ρ) • (value i : ℂ))) ∧
      (∀ i j : Fin 3, coord β z ![f i.succ,f j.succ] = 0) ∧
      let e₁ := frame (c w)
      let row := fun (α : Forms) =>
        (WithLp.toLp 2 (fun i : Fin 3 => α q ![e₁ 0,e₁ i.succ]) : V₃)
      let space := fun (α : Forms) =>
        (WithLp.toLp 2 ![α q ![e₁ 2,e₁ 3],α q ![e₁ 3,e₁ 1],α q ![e₁ 1,e₁ 2]] : V₃)
      let readSix := fun (α : Forms) =>
        (WithLp.toLp 2 (fun i : Fin 6 =>
          α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) :
            EuclideanSpace ℝ (Fin 6))
      let six := fun (x y : V₃) =>
        (WithLp.toLp 2 ![x 0,x 1,x 2,y 0,y 1,y 2] : EuclideanSpace ℝ (Fin 6))
      let x := (1 - χ t) • A - (σ * ρ) • value
      let y := (1 - χ t) • A
      row γ = A ∧ space γ = A ∧ readSix γ = six A A ∧
      row Γ = x ∧ space Γ = y ∧ readSix Γ = six x y ∧
      (∀ᶠ y in 𝓝 z, extDeriv a₀ y = l y • extDeriv Z y +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l y).smulRight (Z y - extDeriv B y))) ∧
      extDeriv a₀ z = (1 - χ t) • extDeriv Z z +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l z).smulRight (Z z - extDeriv B z)) := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E q C z k f V H L l t σ ρ hn m b g hg
    V₃ value curl primitive t₄ T Forms coord β hβ γ Z Γ a₀ hZ A ht hs
  obtain ⟨O,_,B,ho,hz,hsub,_,_,hl,hZO,_,_,_,hheight,hlv,_,hsign,hlt,hls,
    _,hB,hdB,ha,_,_,_,_,_,_,hzero,_,_,hvalue,_,hcurl,_,hphysical⟩ :=
    physical_end_correction_has_its_actual_exterior_germ
      S hG χ χ' hχ hd hc hbox hlo hhi e c frame hframe w Z hZ hn m b g hg
  obtain ⟨hF,_,_,hsum,_,_,hsmooth,_,hlow,hhigh,hmix,hspatial,
    hder,_,htransfer,hread⟩ := hphysical β hβ
  obtain ⟨heq,hgerm,hat,hdiff,hpoint⟩ := htransfer γ (Filter.EventuallyEq.rfl)
  obtain ⟨ht',hs'⟩ := hread A ht hs
  refine ⟨O,B,?_⟩
  intro a F
  let a₁ := fun y => l y • Z y + coord β y
  have hactual (y : Model 4) : a₀ y = a₁ y :=
    coordinate_sum (T y) (l y) (γ (t₄.symm y)) (β (t₄.symm y))
  have hcenter : a₀ z = a₁ z := heq.eq_of_nhds
  have hcut : a₁ z = (1 - χ t) • Z z + coord β z := by
    change l z • Z z + coord β z = _
    exact congrArg (fun r : ℝ => r • Z z + coord β z) hlv
  obtain ⟨hβt,hβs⟩ := correction_rows f (Z z) (coord β z) (a₁ z)
    (1 - χ t) (σ * ρ) value hcut hmix hspatial
  have hΓt : ∀ i : Fin 3, a₀ z ![f 0,f i.succ] =
      (((1 - χ t) • A - (σ * ρ) • value) i : ℂ) := by
    rw [hcenter]
    exact ht'
  have hΓs : ∀ i : Fin 3,
      ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i =
        (((1 - χ t) • A) i : ℂ) := by
    rw [hcenter]
    exact hs'
  refine ⟨ho,hz,hsub,hl,hZO,hB,hdB,ha,?_,hat,hF,?_,hgerm,hgerm.extDeriv,
    ?_,?_,?_,hheight,hlv,hsign,hlt,hls,hzero,hvalue,hcurl,hΓt,hΓs,hβt,hβs,?_⟩
  · exact hsmooth.congr (fun y _ => hactual y)
  · intro y hy
    exact (hactual y).trans (hsum hy)
  · intro y hy hy'
    exact (hactual y).trans (hlow y hy hy')
  · intro y hy hy'
    exact (hactual y).trans (hhigh y hy hy')
  · intro y hy h
    have hsum' : a₀ y = l y • Z y + coord β y := hactual y
    rcases h with h | h
    · have hcut' : l y = 1 := by
        change 1 - χ (L y) = 1
        rw [(hlo (L y) h).1, sub_zero]
      have he : a₀ y = Z y := (hactual y).trans (hlow y hy h)
      rw [he,hcut',one_smul] at hsum'
      exact add_left_cancel ((hsum'.symm).trans (add_zero (Z y)).symm)
    · have hcut' : l y = 0 := by
        change 1 - χ (L y) = 0
        rw [(hhi (L y) h).1, sub_self]
      have he : a₀ y = 0 := (hactual y).trans (hhigh y hy h)
      have hzero' : l y • Z y = 0 :=
        (congrArg (fun r : ℝ => r • Z y) hcut').trans (zero_smul ℝ (Z y))
      exact (zero_add (coord β y)).symm.trans
        ((congrArg (fun X : Two => X + coord β y) hzero'.symm).trans
          (hsum'.symm.trans he))
  · intro e₁ row space readSix six x y
    obtain ⟨hrγ,hsγ,hvγ⟩ := physical_rows (Z z) f
      (fun i j => γ q ![e₁ i,e₁ j]) A A (physical_pair γ q e₁) ht hs
    obtain ⟨hrΓ,hsΓ,hvΓ⟩ := physical_rows (a₀ z) f
      (fun i j => Γ q ![e₁ i,e₁ j]) x y (physical_pair Γ q e₁) hΓt hΓs
    refine ⟨hrγ,hsγ,hvγ,hrΓ,hsΓ,hvΓ,?_,hpoint⟩
    filter_upwards [hdiff,hder] with Y hy hy' using hy.trans hy'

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
    ∃ (O : Set (Model 4)) (B : Model 4 → Model 4 [⋀^Fin 1]→L[ℝ] ℂ),
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      let F := fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ l y).smulRight (B y))
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ l O ∧ ContDiffOn ℝ ∞ Z O ∧ ContDiffOn ℝ ∞ B O ∧
      ContDiffOn ℝ ∞ (extDeriv B) O ∧ ContDiffOn ℝ ∞ a O ∧
      ContDiffOn ℝ ∞ a₀ O ∧ ContDiffAt ℝ ∞ a₀ z ∧
      EqOn (coord β) F O ∧
      EqOn a₀ (fun y => l y • Z y + F y) O ∧
      a₀ =ᶠ[𝓝 z] a ∧ extDeriv a₀ =ᶠ[𝓝 z] extDeriv a ∧
      (∀ y ∈ O, L y ≤ 5 / 4 → a₀ y = Z y) ∧
      (∀ y ∈ O, 7 / 4 ≤ L y → a₀ y = 0) ∧
      (∀ y ∈ O, L y ≤ 5 / 4 ∨ 7 / 4 ≤ L y → coord β y = 0) ∧
      H q.val = t ∧ l z = 1 - χ t ∧ σ ^ 2 = 1 ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      B z ![f 0] = 0 ∧
      (∀ i : Fin 3, B z ![f i.succ] = (value i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (curl i : ℂ)) ∧
      (∀ i : Fin 3, a₀ z ![f 0,f i.succ] =
        (((1 - χ t) • A - (σ * ρ) • value) i : ℂ)) ∧
      (∀ i : Fin 3,
        ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i =
          (((1 - χ t) • A) i : ℂ)) ∧
      (∀ i : Fin 3, coord β z ![f 0,f i.succ] = -((σ * ρ) • (value i : ℂ))) ∧
      (∀ i j : Fin 3, coord β z ![f i.succ,f j.succ] = 0) ∧
      let e₁ := frame (c w)
      let row := fun (α : Forms) =>
        (WithLp.toLp 2 (fun i : Fin 3 => α q ![e₁ 0,e₁ i.succ]) : V₃)
      let space := fun (α : Forms) =>
        (WithLp.toLp 2 ![α q ![e₁ 2,e₁ 3],α q ![e₁ 3,e₁ 1],α q ![e₁ 1,e₁ 2]] : V₃)
      let readSix := fun (α : Forms) =>
        (WithLp.toLp 2 (fun i : Fin 6 =>
          α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) :
            EuclideanSpace ℝ (Fin 6))
      let six := fun (x y : V₃) =>
        (WithLp.toLp 2 ![x 0,x 1,x 2,y 0,y 1,y 2] : EuclideanSpace ℝ (Fin 6))
      let x := (1 - χ t) • A - (σ * ρ) • value
      let y := (1 - χ t) • A
      row γ = A ∧ space γ = A ∧ readSix γ = six A A ∧
      row Γ = x ∧ space Γ = y ∧ readSix Γ = six x y ∧
      (∀ᶠ y in 𝓝 z, extDeriv a₀ y = l y • extDeriv Z y +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l y).smulRight (Z y - extDeriv B y))) ∧
      extDeriv a₀ z = (1 - χ t) • extDeriv Z z +
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ l z).smulRight (Z z - extDeriv B z)) := physical_end_cutoff_reads_its_actual_corrected_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates
