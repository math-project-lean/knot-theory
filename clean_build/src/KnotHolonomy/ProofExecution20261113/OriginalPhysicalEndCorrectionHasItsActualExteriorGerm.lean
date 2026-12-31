import KnotHolonomy.ProofExecution20261113.OriginalSignedEndCoordinatesResolveEveryPhysicalTangent
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndChartsReadTheExteriorDerivativeOfThePhysicalCorrection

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
open OriginalSignedEndCoordinatesResolveEveryPhysicalTangent
open OriginalSignedEndChartsReadTheExteriorDerivativeOfThePhysicalCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCorrectionHasItsActualExteriorGerm

universe u

private abbrev Two := Model 4 [⋀^Fin 2]→L[ℝ] ℂ
private abbrev RealTwo := Model 4 [⋀^Fin 2]→L[ℝ] ℝ

/-- This equality also covers zero cutoff and zero forms. The real scalar
acts on the form before complexification on the left. -/
private theorem pull_sum
    (B A : RealTwo) (t : ℝ) (U : Model 4 →L[ℝ] Model 4) :
    (Complex.ofRealCLM.compContinuousAlternatingMap (t • A + B)).compContinuousLinearMap U =
      t • (Complex.ofRealCLM.compContinuousAlternatingMap A).compContinuousLinearMap U +
        (Complex.ofRealCLM.compContinuousAlternatingMap B).compContinuousLinearMap U := by
  apply ContinuousAlternatingMap.ext
  intro X
  change Complex.ofRealCLM (t • A (U ∘ X) + B (U ∘ X)) =
    t • Complex.ofRealCLM (A (U ∘ X)) + Complex.ofRealCLM (B (U ∘ X))
  rw [map_add,map_smul]

/-- Transport the exterior identity from the representative over the
same open set to the actual native sum. -/
private theorem transfer_sum
    (z : Model 4) (l : Model 4 → ℝ)
    (Z C D R a : Model 4 → Two)
    (P : Model 4 [⋀^Fin 3]→L[ℝ] ℂ)
    (hZ : R =ᶠ[𝓝 z] Z)
    (hD : ∀ x, D x = l x • R x + C x)
    (ha : (fun x => l x • Z x + C x) =ᶠ[𝓝 z] a)
    (hs : ContDiffAt ℝ ∞ (fun x => l x • Z x + C x) z)
    (hd : extDeriv (fun x => l x • Z x + C x) z = P) :
    let a₁ := fun x => l x • Z x + C x
    D =ᶠ[𝓝 z] a₁ ∧ D =ᶠ[𝓝 z] a ∧
      ContDiffAt ℝ ∞ D z ∧ extDeriv D =ᶠ[𝓝 z] extDeriv a₁ ∧ extDeriv D z = P := by
  intro a₁
  have he : D =ᶠ[𝓝 z] a₁ := by
    filter_upwards [hZ] with x hx
    change D x = l x • Z x + C x
    rw [hD,hx]
  exact ⟨he,he.trans ha,hs.congr_of_eventuallyEq he,he.extDeriv,he.extDeriv_eq.trans hd⟩

/-- Keep the base point outside the arguments of the fixed two-form.
This permits substitution of the actual point on the cylinder without
rewriting the dependent family of tangent spaces. -/
private theorem change_point {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    ∀ (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
      (p q : P), p = q → ∀ (v u : Model 4), β p ![v,u] = β q ![v,u] := by
  intro P
  let _ := G.ambientCharts
  intro β p q h v u
  subst q
  rfl

theorem physical_end_correction_has_its_actual_exterior_germ :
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
    let a₀ : D := (w.1, ⟨w.2.val, lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < w.2.val from w.2.property)⟩)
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
    let spaceProj := ContinuousLinearMap.snd ℝ ℝ (Model 3)
    let B : R → R [⋀^Fin 1]→L[ℝ] ℂ := fun y =>
      ∑ i, g i y.1 • ContinuousAlternatingMap.ofSubsingleton ℝ R ℂ (0 : Fin 1)
        (Complex.ofRealCLM.comp ((T i y.2).comp spaceProj))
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
      (∀ y ∈ O, Bijective (fderiv ℝ J y)) ∧
      (∀ y ∈ O, ∃ p : D, 1 < p.2.val ∧ p.1 ∈ (chartAt (Model 3) w.1).source ∧
        (C.symm y).val = E (j p) ∧ J y = (p.2.val,ξ p.1) ∧
        (∃ ht : 1 < p.2.val, (c (p.1,⟨p.2.val,ht⟩)).val = C.symm y) ∧
        L y = p.2.val ∧
        ∀ X : Model 4,
          let v := (Dξ (ξ p.1) (fderiv ℝ J y X).2 : Model 3)
          let s := (fderiv ℝ J y X).1
          mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V p v s) = X ∧
          fderiv ℝ l y X = -(s * χ' p.2.val) ∧ B₀ y ![X] = (A p.2.val p.1 v : ℂ)) ∧
      B₀ z ![f 0] = 0 ∧
      (∀ y ∈ O, L y ≤ 5 / 4 → c₀ y = Z y) ∧
      (∀ y ∈ O, 7 / 4 ≤ L y → c₀ y = 0) ∧
      (∀ i : Fin 3, B₀ z ![f i.succ] = (value i : ℂ)) ∧
      (∀ i : Fin 3, extDeriv B₀ z ![f 0,f i.succ] = σ • (velocity i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B₀ z ![f 2,f 3],extDeriv B₀ z ![f 3,f 1],
          extDeriv B₀ z ![f 1,f 2]] i = (curl i : ℂ)) ∧
      a =ᶠ[𝓝 z] c₀ ∧
      let t₄ := extChartAt (𝓡 4) q
      let U : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t₄.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
      let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
      let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (U y)
      ∀ β : Forms,
        (∀ a : NativeEndCylinder K e,
          let p : D := (a.1,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s h : ℝ),
            β (c a).val ![V p v s,V p u h] =
              -χ' a.2.val * (s * A a.2.val a.1 u - h * A a.2.val a.1 v)) →
        let a₁ := fun y => l y • Z y + coord β y
        EqOn (coord β) F O ∧ coord β =ᶠ[𝓝 z] F ∧
        extDeriv (coord β) =ᶠ[𝓝 z] extDeriv F ∧
        EqOn a₁ c₀ O ∧ a₁ =ᶠ[𝓝 z] c₀ ∧
        a₁ =ᶠ[𝓝 z] a ∧
        ContDiffOn ℝ ∞ a₁ O ∧ ContDiffAt ℝ ∞ a₁ z ∧
        (∀ y ∈ O, L y ≤ 5 / 4 → a₁ y = Z y) ∧
        (∀ y ∈ O, 7 / 4 ≤ L y → a₁ y = 0) ∧
        (∀ i : Fin 3, a₁ z ![f 0,f i.succ] =
          (1 - χ t) • Z z ![f 0,f i.succ] - (σ * ρ) • (value i : ℂ)) ∧
        (∀ i j : Fin 3, a₁ z ![f i.succ,f j.succ] =
          (1 - χ t) • Z z ![f i.succ,f j.succ]) ∧
        (∀ᶠ y in 𝓝 z, extDeriv a₁ y = l y • extDeriv Z y +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
        extDeriv a₁ z = (1 - χ t) • extDeriv Z z +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z)) ∧
        (∀ γ : Forms, coord γ =ᶠ[𝓝 z] Z →
          let δ : Forms := fun p => (1 - χ (H p.val)) • γ p + β p
          coord δ =ᶠ[𝓝 z] a₁ ∧ coord δ =ᶠ[𝓝 z] a ∧
          ContDiffAt ℝ ∞ (coord δ) z ∧
          extDeriv (coord δ) =ᶠ[𝓝 z] extDeriv a₁ ∧
          extDeriv (coord δ) z = (1 - χ t) • extDeriv Z z +
            ContinuousAlternatingMap.alternatizeUncurryFin
              ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z))) ∧
        ∀ Y : W,
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (Y i : ℂ)) →
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (Y i : ℂ)) →
          (∀ i : Fin 3, a₁ z ![f 0,f i.succ] =
            (((1 - χ t) • Y - (σ * ρ) • value) i : ℂ)) ∧
          (∀ i : Fin 3, ![a₁ z ![f 2,f 3],a₁ z ![f 3,f 1],a₁ z ![f 1,f 2]] i =
            (((1 - χ t) • Y) i : ℂ)) := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E a₀ q C z ξ k f X V H L l r t σ ρ Z hZ
    hn m b g hg R Dξ T spaceProj B W value velocity curl A
  obtain ⟨O,J,B₀,ho,hz,hsub,hJ,hmap,hl,hZO,hval,htime,hspace,hheight,hlv,hrv,
    hsign,hlt,hls,hB,hBs,hds,ha,hc₀,hdb,hclosed,hcenter,hall,hzero,_,hlo',hhi',
    hvalue,hvel,hcurl,heq,hmix,hspatial,hgerm⟩ :=
    signed_end_charts_read_the_exterior_derivative_of_the_physical_correction
      S hG χ χ' hχ hd hc hbox hlo hhi e c frame hframe w Z hZ hn m b g hg
  obtain ⟨_,hresolve⟩ :=
    signed_end_coordinates_resolve_every_physical_tangent S hG e c frame hframe w
  refine ⟨O,J,B₀,?_⟩
  intro a F c₀
  refine ⟨ho,hz,hsub,hJ,hmap,hl,hZO,hval,htime,hspace,hheight,hlv,hrv,
    hsign,hlt,hls,hB,hBs,hds,ha,hc₀,hdb,hclosed,hcenter,?_,?_,hzero,hlo',hhi',
    hvalue,hvel,hcurl,heq,?_⟩
  · intro y hy
    obtain ⟨p,ht,hx,_,_,_,_,hD,_⟩ := hall y hy
    exact (hresolve J y (hsub hy) p ht hx (fun v s => (hD v s).1)).1
  · intro y hy
    obtain ⟨p,ht,hx,hE,hjp,hcp,hL,hD,_⟩ := hall y hy
    obtain ⟨_,_,_,_,_,hinv,_⟩ :=
      hresolve J y (hsub hy) p ht hx (fun v s => (hD v s).1)
    refine ⟨p,ht,hx,hE,hjp,hcp,hL,?_⟩
    intro Y v s
    let d := fun (v : TangentSpace (𝓡 3) p.1) (s : ℝ) =>
      (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V p v s) : Model 4)
    have hY : d v s = Y := (hinv Y).1
    refine ⟨hY,?_,?_⟩
    · exact (congrArg (fderiv ℝ l y) hY.symm).trans (hD v s).2.1
    · exact (congrArg (fun X : Model 4 => B₀ y ![X]) hY.symm).trans (hD v s).2.2
  · intro t₄ U Forms coord β hβ a₁
    have hcoord : EqOn (coord β) F O := by
      intro y hy
      obtain ⟨p,ht,hx,_,_,⟨ht',hcp⟩,_,hD,hF⟩ := hall y hy
      obtain ⟨_,_,_,_,_,_,htest⟩ :=
        hresolve J y (hsub hy) p ht hx (fun v s => (hD v s).1)
      apply (htest (β (C.symm y)) (F y)).mpr
      intro v u s h
      let x : NativeEndCylinder K e := (p.1,⟨p.2.val,ht'⟩)
      have hpoint : (c x).val = C.symm y := hcp
      have hreal : β (C.symm y) ![V p v s,V p u h] =
          -χ' p.2.val * (s * A p.2.val p.1 u - h * A p.2.val p.1 v) :=
        (change_point G β (C.symm y) (c x).val hpoint.symm (V p v s) (V p u h)).trans
          (hβ x v u s h)
      exact (congrArg (fun r : ℝ => (r : ℂ)) hreal).trans (hF v u s h).symm
    have hnear : coord β =ᶠ[𝓝 z] F := by
      filter_upwards [ho.mem_nhds hz] with y hy using hcoord hy
    have hsum : EqOn a₁ c₀ O := by
      intro y hy
      exact congrArg (fun d : Two => l y • Z y + d) (hcoord hy)
    have hlocal : a₁ =ᶠ[𝓝 z] c₀ := by
      filter_upwards [ho.mem_nhds hz] with y hy using hsum hy
    obtain ⟨hsame,hsmooth,hder,hpoint,hrows⟩ := hgerm a₁ hlocal
    have hza : a₁ z = a z := hsame.eq_of_nhds
    refine ⟨hcoord,hnear,hnear.extDeriv,hsum,hlocal,hsame,hc₀.congr (fun _ hy => hsum hy),
      hsmooth,?_,?_,?_,?_,hder,hpoint,?_,hrows⟩
    · intro y hy h
      exact (hsum hy).trans (hlo' y hy h)
    · intro y hy h
      exact (hsum hy).trans (hhi' y hy h)
    · intro i
      rw [hza]
      exact hmix i
    · intro i j
      rw [hza]
      exact hspatial i j
    · intro γ hγ δ
      have hδ (y : Model 4) : coord δ y = l y • coord γ y + coord β y :=
        pull_sum (β (t₄.symm y)) (γ (t₄.symm y)) (l y) (U y)
      exact transfer_sum z l Z (coord β) (coord δ) (coord γ) a _ hγ hδ hsame hsmooth hpoint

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
    let a₀ : D := (w.1, ⟨w.2.val, lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < w.2.val from w.2.property)⟩)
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
    let spaceProj := ContinuousLinearMap.snd ℝ ℝ (Model 3)
    let B : R → R [⋀^Fin 1]→L[ℝ] ℂ := fun y =>
      ∑ i, g i y.1 • ContinuousAlternatingMap.ofSubsingleton ℝ R ℂ (0 : Fin 1)
        (Complex.ofRealCLM.comp ((T i y.2).comp spaceProj))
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
      (∀ y ∈ O, Bijective (fderiv ℝ J y)) ∧
      (∀ y ∈ O, ∃ p : D, 1 < p.2.val ∧ p.1 ∈ (chartAt (Model 3) w.1).source ∧
        (C.symm y).val = E (j p) ∧ J y = (p.2.val,ξ p.1) ∧
        (∃ ht : 1 < p.2.val, (c (p.1,⟨p.2.val,ht⟩)).val = C.symm y) ∧
        L y = p.2.val ∧
        ∀ X : Model 4,
          let v := (Dξ (ξ p.1) (fderiv ℝ J y X).2 : Model 3)
          let s := (fderiv ℝ J y X).1
          mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V p v s) = X ∧
          fderiv ℝ l y X = -(s * χ' p.2.val) ∧ B₀ y ![X] = (A p.2.val p.1 v : ℂ)) ∧
      B₀ z ![f 0] = 0 ∧
      (∀ y ∈ O, L y ≤ 5 / 4 → c₀ y = Z y) ∧
      (∀ y ∈ O, 7 / 4 ≤ L y → c₀ y = 0) ∧
      (∀ i : Fin 3, B₀ z ![f i.succ] = (value i : ℂ)) ∧
      (∀ i : Fin 3, extDeriv B₀ z ![f 0,f i.succ] = σ • (velocity i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B₀ z ![f 2,f 3],extDeriv B₀ z ![f 3,f 1],
          extDeriv B₀ z ![f 1,f 2]] i = (curl i : ℂ)) ∧
      a =ᶠ[𝓝 z] c₀ ∧
      let t₄ := extChartAt (𝓡 4) q
      let U : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t₄.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
      let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
      let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (U y)
      ∀ β : Forms,
        (∀ a : NativeEndCylinder K e,
          let p : D := (a.1,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s h : ℝ),
            β (c a).val ![V p v s,V p u h] =
              -χ' a.2.val * (s * A a.2.val a.1 u - h * A a.2.val a.1 v)) →
        let a₁ := fun y => l y • Z y + coord β y
        EqOn (coord β) F O ∧ coord β =ᶠ[𝓝 z] F ∧
        extDeriv (coord β) =ᶠ[𝓝 z] extDeriv F ∧
        EqOn a₁ c₀ O ∧ a₁ =ᶠ[𝓝 z] c₀ ∧
        a₁ =ᶠ[𝓝 z] a ∧
        ContDiffOn ℝ ∞ a₁ O ∧ ContDiffAt ℝ ∞ a₁ z ∧
        (∀ y ∈ O, L y ≤ 5 / 4 → a₁ y = Z y) ∧
        (∀ y ∈ O, 7 / 4 ≤ L y → a₁ y = 0) ∧
        (∀ i : Fin 3, a₁ z ![f 0,f i.succ] =
          (1 - χ t) • Z z ![f 0,f i.succ] - (σ * ρ) • (value i : ℂ)) ∧
        (∀ i j : Fin 3, a₁ z ![f i.succ,f j.succ] =
          (1 - χ t) • Z z ![f i.succ,f j.succ]) ∧
        (∀ᶠ y in 𝓝 z, extDeriv a₁ y = l y • extDeriv Z y +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l y).smulRight (Z y - extDeriv B₀ y))) ∧
        extDeriv a₁ z = (1 - χ t) • extDeriv Z z +
          ContinuousAlternatingMap.alternatizeUncurryFin
            ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z)) ∧
        (∀ γ : Forms, coord γ =ᶠ[𝓝 z] Z →
          let δ : Forms := fun p => (1 - χ (H p.val)) • γ p + β p
          coord δ =ᶠ[𝓝 z] a₁ ∧ coord δ =ᶠ[𝓝 z] a ∧
          ContDiffAt ℝ ∞ (coord δ) z ∧
          extDeriv (coord δ) =ᶠ[𝓝 z] extDeriv a₁ ∧
          extDeriv (coord δ) z = (1 - χ t) • extDeriv Z z +
            ContinuousAlternatingMap.alternatizeUncurryFin
              ((fderiv ℝ l z).smulRight (Z z - extDeriv B₀ z))) ∧
        ∀ Y : W,
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (Y i : ℂ)) →
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (Y i : ℂ)) →
          (∀ i : Fin 3, a₁ z ![f 0,f i.succ] =
            (((1 - χ t) • Y - (σ * ρ) • value) i : ℂ)) ∧
          (∀ i : Fin 3, ![a₁ z ![f 2,f 3],a₁ z ![f 3,f 1],a₁ z ![f 1,f 2]] i =
            (((1 - χ t) • Y) i : ℂ)) := physical_end_correction_has_its_actual_exterior_germ.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCorrectionHasItsActualExteriorGerm
