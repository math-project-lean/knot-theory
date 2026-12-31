import KnotHolonomy.ProofExecution20261113.OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndChartsReadTheExteriorDerivativeOfThePhysicalCorrection

universe u

private abbrev Cov := Model 4 [⋀^Fin 1]→L[ℝ] ℂ

/-- Read the real covector sum before complexifying. This keeps the
actual weights of the physical correction, even at zero coefficients. -/
private theorem real_sum
    {K : Representative} {ν : ℕ} {hn : (ν : ℝ) ≠ 0}
    {m : ℕ} (b : Fin m → Core K ν hn) (g : Fin m → ℝ → ℝ)
    (t : ℝ) (p : Complement K) (v : TangentSpace (𝓡 3) p)
    (a : Fin m → ℝ) (ha : ∀ i, a i = (b i).val p v) :
    (∑ i, g i t • (a i : ℂ)) = (((∑ i, g i t • (b i).val p) v : ℝ) : ℂ) := by
  change _ = Complex.ofRealCLM ((∑ i, g i t • (b i).val p) v)
  rw [_root_.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i, _root_.smul_apply]
  exact (map_smul Complex.ofRealCLM (g i t) ((b i).val p v)).symm

/-- Read the unnormalised alternating product on a pair of cylinder
velocities, in the order used by the real two-form on the complement. -/
private theorem correction_pair
    (L : Model 4 →L[ℝ] ℝ) (B : Cov)
    (d₁ d₂ : Model 4) (ρ s h a b : ℝ)
    (h₁ : L d₁ = -(s * ρ)) (h₂ : L d₂ = -(h * ρ))
    (hb₁ : B ![d₁] = (a : ℂ)) (hb₂ : B ![d₂] = (b : ℂ)) :
    ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight B) ![d₁,d₂] =
      ((-ρ * (s * b - h * a) : ℝ) : ℂ) := by
  let v : Fin 2 → Model 4 := ![d₁,d₂]
  have hzero : (0 : Fin 2).removeNth v = ![d₂] := by
    funext i
    fin_cases i
    rfl
  have hone : (1 : Fin 2).removeNth v = ![d₁] := by
    funext i
    fin_cases i
    rfl
  have hpair : ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight B) v =
      L d₁ • B ![d₂] - L d₂ • B ![d₁] := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, hzero, hone]
    norm_num [v, sub_eq_add_neg, ContinuousAlternatingMap.smul_apply]
  refine hpair.trans ?_
  rw [h₁,h₂,hb₁,hb₂]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
  ring

/-- Both exterior squares vanish on the whole open intersection.
The weighted primitive only needs smoothness on that intersection. -/
private theorem closed_pair
    {O : Set (Model 4)} (ho : IsOpen O)
    {l : Model 4 → ℝ} {B : Model 4 → Cov}
    (hl : ContDiffOn ℝ ∞ l O) (hB : ContDiffOn ℝ ∞ B O)
    (hd : ∀ y ∈ O, extDeriv (extDeriv B) y = 0) :
    ∀ y ∈ O, extDeriv (extDeriv B) y = 0 ∧
      extDeriv (extDeriv (fun x => l x • B x)) y = 0 := by
  have hs : ContDiffOn ℝ ∞ (fun x => l x • B x) O := hl.smul hB
  intro y hy
  exact ⟨hd y hy, extDeriv_extDeriv_apply (hs.contDiffAt (ho.mem_nhds hy)) (by simp)⟩

theorem signed_end_charts_read_the_exterior_derivative_of_the_physical_correction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let _P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let a₀ : D := (w.1, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let ξ := extChartAt (𝓡 3) w.1
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let X := fun i => (mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) w.1) w.1
      (patchedConeFrame k (ν : ℝ) 1 w.1 i) : Model 3)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let H := actualCompletedHeight disk
    let L := fun y => H (C.symm y).val
    let l := fun y => 1 - χ (L y)
    let r := fun y => χ' (L y)
    let t := w.2.val
    let σ := ASDGeometry.endTimeSign e
    let ρ := χ' t
    ∀ Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
    (∃ U ∈ 𝓝 z, ContDiffOn ℝ ∞ Z U) →
    ∀ (hn : (ν : ℝ) ≠ 0) (m : ℕ) (b : Fin m → Core k ν hn)
      (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
    let R := ℝ × Model 3
    let Dξ : ∀ x : Model 3, Model 3 →L[ℝ] TangentSpace (𝓡 3) (ξ.symm x) :=
      fun x => mfderivWithin (𝓡 3) (𝓡 3) ξ.symm ξ.target x
    let T := fun i x => ((b i).val (ξ.symm x)).comp (Dξ x)
    let proj0 := ContinuousLinearMap.snd ℝ ℝ (Model 3)
    let B : R → R [⋀^Fin 1]→L[ℝ] ℂ := fun y =>
      ∑ i, g i y.1 • ContinuousAlternatingMap.ofSubsingleton ℝ R ℂ (0 : Fin 1)
        (Complex.ofRealCLM.comp ((T i y.2).comp proj0))
    let W := EuclideanSpace ℝ (Fin 3)
    let value := ∑ i, g i t • valueRead k ν (b i).val w.1
    let velocity := ∑ i, deriv (g i) t • valueRead k ν (b i).val w.1
    let curl := ∑ i, g i t •
      (let U := jetRead k ν hn (b i).val w.1
       (WithLp.toLp 2 ![U (1,2) - U (2,1), U (2,0) - U (0,2), U (0,1) - U (1,0)] : W))
    let A := fun (τ : ℝ) (p : EndBase K e) => ∑ i, g i τ • (b i).val p
    ∃ (O : Set (Model 4)) (J : Model 4 → R)
      (B₀ : Model 4 → Model 4 [⋀^Fin 1]→L[ℝ] ℂ),
      let a := (fun y => l y • (Z y - extDeriv B₀ y)) + extDeriv (fun y => l y • B₀ y)
      let F := fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ l y).smulRight (B₀ y))
      let c₀ := fun y => l y • Z y + F y
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ J O ∧ MapsTo J O (Set.univ ×ˢ ξ.target) ∧
      ContDiffOn ℝ ∞ l O ∧ ContDiffOn ℝ ∞ Z O ∧
      J z = (t, ξ w.1) ∧
      fderiv ℝ J z (f 0) = (σ,0) ∧
      (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = (0,X i)) ∧
      H q.val = t ∧ l z = 1 - χ t ∧ r z = ρ ∧ σ ^ 2 = 1 ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      B₀ = (fun y => (B (J y)).compContinuousLinearMap (fderiv ℝ J y)) ∧
      ContDiffOn ℝ ∞ B₀ O ∧ ContDiffOn ℝ ∞ (extDeriv B₀) O ∧
      ContDiffOn ℝ ∞ a O ∧ ContDiffOn ℝ ∞ c₀ O ∧
      (∀ y ∈ O, extDeriv B₀ y =
        (extDeriv B (J y)).compContinuousLinearMap (fderiv ℝ J y)) ∧
      (∀ y ∈ O, extDeriv (extDeriv B₀) y = 0 ∧
        extDeriv (extDeriv (fun x => l x • B₀ x)) y = 0) ∧
      (∀ (v : TangentSpace (𝓡 3) w.1) (s : ℝ),
        let d := (mfderiv (𝓡 4) (𝓡 4) C q (V a₀ v s) : Model 4)
        fderiv ℝ J z d = (s, mfderiv (𝓡 3) (𝓡 3) ξ w.1 v) ∧
        fderiv ℝ l z d = -(s * ρ) ∧ B₀ z ![d] = (A t w.1 v : ℂ)) ∧
      (∀ y ∈ O, ∃ p : D, 1 < p.2.val ∧ p.1 ∈ (chartAt (Model 3) w.1).source ∧
        (C.symm y).val = E (j p) ∧ J y = (p.2.val,ξ p.1) ∧
        (∃ ht : 1 < p.2.val, (c (p.1,⟨p.2.val,ht⟩)).val = C.symm y) ∧
        L y = p.2.val ∧
        let d := fun (v : TangentSpace (𝓡 3) p.1) (s : ℝ) =>
          (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V p v s) : Model 4)
        (∀ (v : TangentSpace (𝓡 3) p.1) (s : ℝ),
          fderiv ℝ J y (d v s) = (s, mfderiv (𝓡 3) (𝓡 3) ξ p.1 v) ∧
          fderiv ℝ l y (d v s) = -(s * χ' p.2.val) ∧
          B₀ y ![d v s] = (A p.2.val p.1 v : ℂ)) ∧
        ∀ (v u : TangentSpace (𝓡 3) p.1) (s h : ℝ),
          F y ![d v s,d u h] =
            ((-χ' p.2.val * (s * A p.2.val p.1 u - h * A p.2.val p.1 v) : ℝ) : ℂ)) ∧
      B₀ z ![f 0] = 0 ∧
      (∀ (v u : TangentSpace (𝓡 3) w.1) (s h : ℝ),
        let d := fun (a : TangentSpace (𝓡 3) w.1) (τ : ℝ) =>
          (mfderiv (𝓡 4) (𝓡 4) C q (V a₀ a τ) : Model 4)
        F z ![d v s,d u h] =
          ((-ρ * (s * A t w.1 u - h * A t w.1 v) : ℝ) : ℂ)) ∧
      (∀ y ∈ O, L y ≤ 5 / 4 → c₀ y = Z y) ∧
      (∀ y ∈ O, 7 / 4 ≤ L y → c₀ y = 0) ∧
      (∀ i : Fin 3, B₀ z ![f i.succ] = (value i : ℂ)) ∧
      (∀ i : Fin 3, extDeriv B₀ z ![f 0,f i.succ] = σ • (velocity i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B₀ z ![f 2,f 3],extDeriv B₀ z ![f 3,f 1],
          extDeriv B₀ z ![f 1,f 2]] i = (curl i : ℂ)) ∧
      a =ᶠ[𝓝 z] c₀ ∧
      (∀ i : Fin 3, a z ![f 0,f i.succ] =
        (1 - χ t) • Z z ![f 0,f i.succ] - (σ * ρ) • (value i : ℂ)) ∧
      (∀ i j : Fin 3, a z ![f i.succ,f j.succ] =
        (1 - χ t) • Z z ![f i.succ,f j.succ]) ∧
      ∀ a₁ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
        a₁ =ᶠ[𝓝 z] c₀ →
        a₁ =ᶠ[𝓝 z] a ∧
        ContDiffAt ℝ ∞ a₁ z ∧
        (∀ᶠ y in 𝓝 z, extDeriv a₁ y = l y • extDeriv Z y +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
        extDeriv a₁ z = (1 - χ t) • extDeriv Z z +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z)) ∧
        ∀ Y : W,
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (Y i : ℂ)) →
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (Y i : ℂ)) →
          (∀ i : Fin 3, a₁ z ![f 0,f i.succ] =
            (((1 - χ t) • Y - (σ * ρ) • value) i : ℂ)) ∧
          (∀ i : Fin 3, ![a₁ z ![f 2,f 3],a₁ z ![f 3,f 1],a₁ z ![f 1,f 2]] i =
            (((1 - χ t) • Y) i : ℂ)) := by
  classical
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi e c G _P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E a₀ q C z ξ k f X V H L l r t σ ρ Z hZ
    hn m b g hg R Dξ T proj0 B W value velocity curl A
  obtain ⟨O,J,ho,hz,hsub,hJ,hmap,hl,hZO,hval,htime,hspace,hheight,hlv,hrv,
    hsign,hlt,hls,hcenter,hall,hcov,_,_,_,_,_,_,_,hprofile⟩ :=
    signed_end_charts_read_the_physical_cutoff_in_every_direction
      S hG χ χ' hχ hd hc hbox hlo hhi e c frame hframe w Z hZ
  let B₀ := fun y => (B (J y)).compContinuousLinearMap (fderiv ℝ J y)
  obtain ⟨_,hdb,hsdb,_,hclosed,_,hone,_⟩ :=
    ordinary_end_pullback_reads_its_actual_physical_primitive
      k ν hn m b g hg w.1 O J z t σ f ho hz hJ hmap hval htime hspace
  obtain ⟨hB,ha,hc₀,heq,_,_,hzero,hvalue,hvel,hcurl,hmix,hspatial,hgerm⟩ :=
    ordinary_end_cutoff_reads_its_actual_physical_germ
      k ν hn m b g hg w.1 O J z t σ f ho hz hJ hmap hval htime hspace
      l ρ hl hlt hls Z hZO
  have hphysical (p : EndBase K e) (hp : p ∈ (chartAt (Model 3) w.1).source)
      (y d : Model 4) (τ : ℝ) (v : TangentSpace (𝓡 3) p) (s : ℝ)
      (hy : J y = (τ, ξ p)) (hdJ : fderiv ℝ J y d = (s,mfderiv (𝓡 3) (𝓡 3) ξ p v)) :
      B₀ y ![d] = (A τ p v : ℂ) := by
    let a := fun i => (b i).val (ξ.symm (J y).2) (Dξ (J y).2 (fderiv ℝ J y d).2)
    have hcoeff (i : Fin m) : a i = (b i).val p v :=
      hcov p hp (b i).val v (J y) (fderiv ℝ J y d)
        (congrArg Prod.snd hy) (congrArg Prod.snd hdJ)
    have ht : (J y).1 = τ := congrArg Prod.fst hy
    have hsum : B₀ y ![d] = ∑ i, g i (J y).1 • (a i : ℂ) := hone y d
    rw [hsum,ht]
    exact real_sum b g τ p v a hcoeff
  refine ⟨O,J,B₀,?_⟩
  intro a F c₀
  have hvanish (y : Model 4) (h : fderiv ℝ l y = 0) : F y = 0 := by
    let D := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ (Model 4) ℂ
    change D ((fderiv ℝ l y).smulRight (B₀ y)) = 0
    rw [h,ContinuousLinearMap.zero_smulRight,map_zero]
  refine ⟨ho,hz,hsub,hJ,hmap,hl,hZO,hval,htime,hspace,hheight,hlv,hrv,
    hsign,hlt,hls,rfl,hB,hsdb,ha,hc₀,hdb,closed_pair ho hl hB hclosed,
    ?_,?_,hzero,?_,?_,?_,hvalue,hvel,hcurl,heq,?_,?_,?_⟩
  · intro v s d
    obtain ⟨hdJ,hdl⟩ := hcenter v s
    exact ⟨hdJ,hdl,hphysical w.1 (mem_chart_source (Model 3) w.1) z d t v s hval hdJ⟩
  · intro y hy
    obtain ⟨p,ht,hx,hE,hjp,hcp,hL,hD⟩ := hall y hy
    refine ⟨p,ht,hx,hE,hjp,hcp,hL,?_⟩
    intro d
    have hb (v : TangentSpace (𝓡 3) p.1) (s : ℝ) :
        B₀ y ![d v s] = (A p.2.val p.1 v : ℂ) :=
      hphysical p.1 hx y (d v s) p.2.val v s hjp (hD v s).1
    constructor
    · intro v s
      exact ⟨(hD v s).1,(hD v s).2,hb v s⟩
    · intro v u s h
      exact correction_pair (fderiv ℝ l y) (B₀ y) (d v s) (d u h)
        (χ' p.2.val) s h (A p.2.val p.1 v) (A p.2.val p.1 u)
        (hD v s).2 (hD u h).2 (hb v s) (hb u h)
  · intro v u s h d
    have hb (a : TangentSpace (𝓡 3) w.1) (τ : ℝ) :
        B₀ z ![d a τ] = (A t w.1 a : ℂ) :=
      hphysical w.1 (mem_chart_source (Model 3) w.1) z (d a τ) t a τ hval
        (hcenter a τ).1
    exact correction_pair (fderiv ℝ l z) (B₀ z) (d v s) (d u h)
      ρ s h (A t w.1 v) (A t w.1 u)
      (hcenter v s).2 (hcenter u h).2 (hb v s) (hb u h)
  · intro y hy ht
    obtain ⟨hly,_,hdy⟩ := (hprofile y hy).2.2.2.1 ht
    have hv : l y = 1 := hly
    have hd₀ : fderiv ℝ l y = 0 := hdy
    change l y • Z y + F y = Z y
    rw [hv,hvanish y hd₀,one_smul,add_zero]
  · intro y hy ht
    obtain ⟨hly,_,hdy⟩ := (hprofile y hy).2.2.2.2 ht
    have hv : l y = 0 := hly
    have hd₀ : fderiv ℝ l y = 0 := hdy
    change l y • Z y + F y = 0
    rw [hv,hvanish y hd₀,add_zero]
    exact zero_smul ℝ (Z y)
  · intro i
    have hv : l z = 1 - χ t := hlv
    rw [← hv]
    exact hmix i
  · intro i j
    have hv : l z = 1 - χ t := hlv
    rw [← hv]
    exact hspatial i j
  · intro a₁ h₁
    obtain ⟨hsame,hsmooth,hnear,hpoint,hrows⟩ := hgerm a₁ h₁
    have hv : l z = 1 - χ t := hlv
    refine ⟨hsame,hsmooth,hnear,?_,?_⟩
    · rw [← hv]
      exact hpoint
    · intro Y hY hYY
      rw [← hv]
      exact hrows Y hY hYY

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndChartsReadTheExteriorDerivativeOfThePhysicalCorrection
