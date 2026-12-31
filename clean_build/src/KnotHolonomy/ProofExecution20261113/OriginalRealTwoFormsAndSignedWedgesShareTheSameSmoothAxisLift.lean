import KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsRetainTheirCoreUnderTheLiftedHeightCut
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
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
open OriginalASDDataToCoulombQuotient
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalTheTwoSignedTimeWedgesGiveOnePhysicalCorrection
open OriginalCompactEndCorrectionsVanishNearTheActualFourDimensionalAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsAndSignedWedgesShareTheSameSmoothAxisLift

universe u

open private support_in_completion cover_height_germs from
  KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsRetainTheirCoreUnderTheLiftedHeightCut

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/- The correction is added after the cutoff, so it is the unscaled
correction which occurs on the right of the two pullback identities.
The equality is evaluated at every pair, with no measurability exception. -/
private theorem pullback_sum (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let U := ASDGeometry.uniformizingSource G ν C
    ∀ (R B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (L D : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
    ContDiffOn ℝ ∞ L U → ContDiffOn ℝ ∞ D U →
    (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
      L y.val v = R (ASDAdjoint.coverPoint ν C y)
        (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
      D y.val v = B (ASDAdjoint.coverPoint ν C y)
        (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    let Γ := fun q : P => R q + B q
    let A := fun z : Model 4 => L z + D z
    ContDiffOn ℝ ∞ A U ∧
    ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
      A y.val v = Γ (ASDAdjoint.coverPoint ν C y)
        (fun j => ASDAdjoint.coverTangent ν C y (v j)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P U R B L D hL hD hr hb Γ A
  refine ⟨hL.add hD,?_⟩
  intro y v
  exact congrArg₂ (fun x t : ℝ => x + t) (hr y v) (hb y v)

/- A comparison of strict upper sets suffices. In particular the
alternative time need not be differentiable or even continuous. -/
private theorem change_time (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    let H := actualCompletedHeight disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (Γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (lift : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ q : P, 7 / 4 ≤ H q.val → Γ q = 0) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      ∀ z ∈ U, 7 / 4 ≤ H (F z) → lift s z = 0) →
    ∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
      (∀ q : P, 7 / 4 < τ q.val → Γ q = 0) ∧
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let F := ASDGeometry.uniformizingMap G ν C
        ∀ z ∈ U, 7 / 4 < τ (F z) → lift s z = 0 := by
  intro G P M H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Γ lift hz hl τ ht
  constructor
  · intro q hq
    exact hz q (ht q.val hq).le
  · intro s C U F z hu h
    exact hl s z hu (ht (F z) h).le

/- Identify the end point by the original frame witness. The tangent
formula in that witness is already used by the signed wedge theorem.
Only its base equality is needed for the scalar factor. -/
private theorem read_height (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ a : NativeEndCylinder K e,
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      ASDGeometry.openEndMap (d := disk) e p = (c a).val.val := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hf a p
  obtain ⟨_,hp,_⟩ := hf a
  exact congrArg Subtype.val hp

/-- A single choice of the two end corrections gives a smooth form and a
smooth family of full-source lifts. The mixed and spatial readings use
the same signed frame and finite time coefficients as the correction. -/
theorem real_two_forms_and_signed_wedges_share_the_same_smooth_axis_lift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0}))
    (w : ∀ e, Fin (m e) → ℝ → ℝ),
    (∀ e i, ContDiff ℝ ∞ (w e i) ∧ HasCompactSupport (w e i) ∧ tsupport (w e i) ⊆ Ioi 1) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
    ∀ Z : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    CovariantSobolev.SmoothTensor ℝ (fun q => (Z q).toContinuousMultilinearMap) →
    ∀ liftZ : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ (liftZ s) U ∧
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftZ s y.val v = Z (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    let H := actualCompletedHeight disk
    let ℓ := fun y : M => 1 - χ (H y)
    let R := fun q : P => ℓ q.val • Z q
    let L := fun (s : Completion.Surface disk) (z : Model 4) =>
      let F := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
      ℓ (F z) • liftZ s z
    let A := fun (e : Bool) (t : ℝ) (q : EndBase K e) => ∑ i, w e i t • (b e i).val q
    let V := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let D := fun e => (Subtype.val : EndBase K e → UnitS3) ''
      (⋃ i, closure {q | (b e i).val q ≠ 0})
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    let E := ⋃ e, ASDGeometry.openEndMap (d := disk) e '' (D e ×ˢ T)
    ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (liftB : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      let Γ := fun q : P => R q + B q
      let lift := fun (s : Completion.Surface disk) (z : Model 4) => L s z + liftB s z
      (∀ q : P, Γ q = ℓ q.val • Z q + B q) ∧
      (∀ s : Completion.Surface disk,
        let F := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
        ∀ z : Model 4, lift s z = ℓ (F z) • liftZ s z + liftB s z) ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (Γ q).toContinuousMultilinearMap) ∧
      (∀ q : P, 7 / 4 ≤ H q.val → Γ q = 0) ∧
      (∀ q : P, 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, Γ p = 0) ∧
      (∀ q : P, H q.val ≤ 5 / 4 → Γ q = Z q) ∧
      (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 →
        ∀ᶠ p in 𝓝 q, Γ p = Z p) ∧
      (let Q := {x : M | H x ≤ 7 / 4}
       let J := (Subtype.val : P → M) '' {q | Γ q ≠ 0}
       IsCompact Q ∧ closure J ⊆ Q ∧ IsCompact (closure J)) ∧
      (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let F := ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ (lift s) U ∧
        (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
          lift s y.val v = Γ (ASDAdjoint.coverPoint ν C y)
            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
        (∀ z ∈ U, 7 / 4 ≤ H (F z) → lift s z = 0) ∧
        (∀ z ∈ U, 7 / 4 < H (F z) → ∀ᶠ y in 𝓝 z, lift s y = 0) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
          ∀ᶠ y in 𝓝 z, lift s y = L s y) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 → H (F z) < 5 / 4 →
          ∀ᶠ y in 𝓝 z, lift s y = liftZ s y) ∧
        ∀ z ∈ U, F z ∉ E → ∀ᶠ y in 𝓝 z, lift s y = L s y) ∧
      (∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
        (∀ q : P, 7 / 4 < τ q.val → Γ q = 0) ∧
        ∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource G ν C
          let F := ASDGeometry.uniformizingMap G ν C
          ∀ z ∈ U, 7 / 4 < τ (F z) → lift s z = 0) ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ q : P, B q ≠ 0 → q.val ∈ E ∧ H q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      IsCompact E ∧ Disjoint E (range (Completion.surfaceMap disk)) ∧
      (let J := (Subtype.val : P → Completion.Ambient disk) '' {q | B q ≠ 0}
       closure J ⊆ E ∧ IsCompact (closure J) ∧
         Disjoint (closure J) (range (Completion.surfaceMap disk))) ∧
      (∀ q : P, q.val ∉ E → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ (e : Bool) (a : NativeEndCylinder K e),
        let q := (c e a).val
        let f := frame e (c e a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] =
            -χ' a.2.val * (s * A e a.2.val a.1 u - r * A e a.2.val a.1 v)) ∧
        (∀ i : Fin 3, B q ![f 0,f i.succ] =
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A e a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, B q ![f i.succ,f j.succ] = 0) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] = ∑ i, (-χ' a.2.val * w e i a.2.val) *
            (s * (b e i).val a.1 u - r * (b e i).val a.1 v)) ∧
      ∀ (e : Bool) (a : NativeEndCylinder K e),
        let q := (c e a).val
        let f := frame e (c e a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        let k := 1 - χ a.2.val
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          Γ q ![V e a v s,V e a u r] =
            k * Z q ![V e a v s,V e a u r] +
            -χ' a.2.val * (s * A e a.2.val a.1 u - r * A e a.2.val a.1 v)) ∧
        (∀ i : Fin 3, Γ q ![f 0,f i.succ] =
          k * Z q ![f 0,f i.succ] +
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A e a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, Γ q ![f i.succ,f j.succ] =
          k * Z q ![f i.succ,f j.succ]) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          Γ q ![V e a v s,V e a u r] =
            k * Z q ![V e a v s,V e a u r] +
            ∑ i, (-χ' a.2.val * w e i a.2.val) *
              (s * (b e i).val a.1 u - r * (b e i).val a.1 v) := by
  intro K disk ν omega S hG hn m b hb w hw χ χ' hχ hd hc hbox hlo hhi G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c frame hf Z hZ liftZ hLift H ℓ R L A V D T E
  obtain ⟨hχ',hsR,hQ,_,hzR,hgR,heR,hcore,_,_,hend,hL⟩ :=
    OriginalRealTwoFormsRetainTheirCoreUnderTheLiftedHeightCut.real_two_forms_retain_their_core_under_the_lifted_height_cut
      S hG χ χ' hχ hd hc hbox hlo hhi Z hZ liftZ hLift
  obtain ⟨B,liftB,hsB,ha,hnear,hlate,_,hrows,hE,hsep,hJ,hout,hLB⟩ :=
    OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis.physical_time_wedges_lift_smoothly_across_the_entire_axis
      S hG hn m b hb w hw χ' hχ' (fun t ht => (hlo t ht).2)
        (fun t ht => (hhi t ht).2) c frame hf
  refine ⟨B,liftB,?_⟩
  intro Γ lift
  have hs : CovariantSobolev.SmoothTensor ℝ (fun q => (Γ q).toContinuousMultilinearMap) := by
    intro q i
    exact (hsR q i).add (hsB q i)
  have ht (e : Bool) (p : UnitS3 × Completion.PositiveTime) :
      H (ASDGeometry.openEndMap (d := disk) e p) = p.2.val :=
    actualCompletedHeight_openEnd disk e p
  have hz (q : P) (hq : 7 / 4 ≤ H q.val) : Γ q = 0 := by
    have hr : R q = 0 := hzR q hq
    have hbq : B q = 0 := hlate H ht q hq
    change R q + B q = 0
    rw [hr,hbq,add_zero]
  have hg (q : P) (hq : 7 / 4 < H q.val) : ∀ᶠ p in 𝓝 q, Γ p = 0 := by
    filter_upwards [hgR q hq,hnear q (Or.inr (Or.inr hq))] with p hr hp
    have hrp : R p = 0 := hr
    change R p + B p = 0
    rw [hrp,hp,add_zero]
  have he (q : P) (hq : H q.val ≤ 5 / 4) : Γ q = Z q := by
    have hbq : B q = 0 := by
      by_contra hnq
      exact (not_lt_of_ge hq) (ha q hnq).2.1
    have hr : R q = Z q := heR q hq
    change R q + B q = Z q
    rw [hr,hbq,add_zero]
  have hret (q : P) (hq : q ∈ nativeCore G ∨ H q.val < 5 / 4) :
      ∀ᶠ p in 𝓝 q, Γ p = Z p := by
    have hq' : q ∈ nativeCore G ∨ H q.val < 5 / 4 ∨ 7 / 4 < H q.val :=
      hq.elim Or.inl (fun h => Or.inr (Or.inl h))
    filter_upwards [hcore q hq,hnear q hq'] with p hr hp
    have hrp : R p = Z p := hr
    change R p + B p = Z p
    rw [hrp,hp,add_zero]
  have hlz (s : Completion.Surface disk) :
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      ∀ z ∈ U, 7 / 4 ≤ H (F z) → lift s z = 0 := by
    intro C U F z hu h
    have hr : L s z = 0 := (hL s).2.2.1 z hu h
    obtain ⟨_,_,_,_,_,_,htime⟩ := hLB s
    have hbz : liftB s z = 0 := htime H ht z hu h
    change L s z + liftB s z = 0
    rw [hr,hbz,add_zero]
  refine ⟨fun _ => rfl,fun _ _ => rfl,hs,hz,hg,he,hret,
    ⟨hQ,support_in_completion G Γ hQ hz⟩,?_,change_time S Γ lift hz hlz,
    hsB,ha,hE,hsep,hJ,hout,hrows,?_⟩
  · intro s C U F
    obtain ⟨hls,hlp,_,_,_,hlone,_,_,_⟩ := hL s
    obtain ⟨hbs,hbp,_,hvan,haxis,_,_⟩ := hLB s
    obtain ⟨hsm,hpull⟩ := pullback_sum G ν C R B (L s) (liftB s) hls hbs hlp hbp
    have hlocal (z : Model 4) (hv : ∀ᶠ y in 𝓝 z, liftB s y = 0) :
        ∀ᶠ y in 𝓝 z, lift s y = L s y := by
      filter_upwards [hv] with y hy
      change L s y + liftB s y = L s y
      rw [hy,add_zero]
    have hax (z : Model 4) (hu : z ∈ U) (ha : ASDGeometry.normalProjection z = 0) :
        ∀ᶠ y in 𝓝 z, lift s y = L s y :=
      hlocal z (haxis z hu ha).2.2
    refine ⟨hsm,hpull,hlz s,?_,hax,?_,?_⟩
    · intro z hu hz'
      have ho : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
      filter_upwards [ho.mem_nhds hu,(cover_height_germs G ν C z hu).2 hz'] with y hy ht'
      exact hlz s y hy ht'
    · intro z hu ha' h
      filter_upwards [hax z hu ha',hlone z hu h] with y hy he'
      exact hy.trans he'
    · intro z hu hz'
      exact hlocal z (hvan z ⟨hu,hz'⟩)
  · intro e a q f Y k
    let p : UnitS3 × Completion.PositiveTime :=
      (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
    have hp : ASDGeometry.openEndMap (d := disk) e p = q.val :=
      read_height S e (c e) (frame e) (hf e) a
    have hr : R q = k • Z q := hend e p q hp
    have hread (v : Fin 2 → TangentSpace (𝓡 4) q) :
        Γ q v = k * Z q v + B q v := by
      exact congrArg (fun t : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ =>
        t v + B q v) hr
    obtain ⟨hprod,hmix,hsp,hsum⟩ := hrows e a
    refine ⟨?_,?_,?_,?_⟩
    · intro v u s r
      exact (hread _).trans (congrArg (fun x : ℝ =>
        k * Z q ![V e a v s,V e a u r] + x) (hprod v u s r))
    · intro i
      exact (hread _).trans (congrArg (fun x : ℝ =>
        k * Z q ![f 0,f i.succ] + x) (hmix i))
    · intro i j
      refine (hread _).trans ?_
      have h0 : B q ![f i.succ,f j.succ] = 0 := hsp i j
      rw [h0,add_zero]
    · intro v u s r
      exact (hread _).trans (congrArg (fun x : ℝ =>
        k * Z q ![V e a v s,V e a u r] + x) (hsum v u s r))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0}))
    (w : ∀ e, Fin (m e) → ℝ → ℝ),
    (∀ e i, ContDiff ℝ ∞ (w e i) ∧ HasCompactSupport (w e i) ∧ tsupport (w e i) ⊆ Ioi 1) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
    ∀ Z : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    CovariantSobolev.SmoothTensor ℝ (fun q => (Z q).toContinuousMultilinearMap) →
    ∀ liftZ : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ (liftZ s) U ∧
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftZ s y.val v = Z (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) →
    let H := actualCompletedHeight disk
    let ℓ := fun y : M => 1 - χ (H y)
    let R := fun q : P => ℓ q.val • Z q
    let L := fun (s : Completion.Surface disk) (z : Model 4) =>
      let F := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
      ℓ (F z) • liftZ s z
    let A := fun (e : Bool) (t : ℝ) (q : EndBase K e) => ∑ i, w e i t • (b e i).val q
    let V := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let D := fun e => (Subtype.val : EndBase K e → UnitS3) ''
      (⋃ i, closure {q | (b e i).val q ≠ 0})
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    let E := ⋃ e, ASDGeometry.openEndMap (d := disk) e '' (D e ×ˢ T)
    ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (liftB : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      let Γ := fun q : P => R q + B q
      let lift := fun (s : Completion.Surface disk) (z : Model 4) => L s z + liftB s z
      (∀ q : P, Γ q = ℓ q.val • Z q + B q) ∧
      (∀ s : Completion.Surface disk,
        let F := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
        ∀ z : Model 4, lift s z = ℓ (F z) • liftZ s z + liftB s z) ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (Γ q).toContinuousMultilinearMap) ∧
      (∀ q : P, 7 / 4 ≤ H q.val → Γ q = 0) ∧
      (∀ q : P, 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, Γ p = 0) ∧
      (∀ q : P, H q.val ≤ 5 / 4 → Γ q = Z q) ∧
      (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 →
        ∀ᶠ p in 𝓝 q, Γ p = Z p) ∧
      (let Q := {x : M | H x ≤ 7 / 4}
       let J := (Subtype.val : P → M) '' {q | Γ q ≠ 0}
       IsCompact Q ∧ closure J ⊆ Q ∧ IsCompact (closure J)) ∧
      (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let F := ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ (lift s) U ∧
        (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
          lift s y.val v = Γ (ASDAdjoint.coverPoint ν C y)
            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
        (∀ z ∈ U, 7 / 4 ≤ H (F z) → lift s z = 0) ∧
        (∀ z ∈ U, 7 / 4 < H (F z) → ∀ᶠ y in 𝓝 z, lift s y = 0) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
          ∀ᶠ y in 𝓝 z, lift s y = L s y) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 → H (F z) < 5 / 4 →
          ∀ᶠ y in 𝓝 z, lift s y = liftZ s y) ∧
        ∀ z ∈ U, F z ∉ E → ∀ᶠ y in 𝓝 z, lift s y = L s y) ∧
      (∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
        (∀ q : P, 7 / 4 < τ q.val → Γ q = 0) ∧
        ∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource G ν C
          let F := ASDGeometry.uniformizingMap G ν C
          ∀ z ∈ U, 7 / 4 < τ (F z) → lift s z = 0) ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ q : P, B q ≠ 0 → q.val ∈ E ∧ H q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      IsCompact E ∧ Disjoint E (range (Completion.surfaceMap disk)) ∧
      (let J := (Subtype.val : P → Completion.Ambient disk) '' {q | B q ≠ 0}
       closure J ⊆ E ∧ IsCompact (closure J) ∧
         Disjoint (closure J) (range (Completion.surfaceMap disk))) ∧
      (∀ q : P, q.val ∉ E → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ (e : Bool) (a : NativeEndCylinder K e),
        let q := (c e a).val
        let f := frame e (c e a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] =
            -χ' a.2.val * (s * A e a.2.val a.1 u - r * A e a.2.val a.1 v)) ∧
        (∀ i : Fin 3, B q ![f 0,f i.succ] =
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A e a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, B q ![f i.succ,f j.succ] = 0) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] = ∑ i, (-χ' a.2.val * w e i a.2.val) *
            (s * (b e i).val a.1 u - r * (b e i).val a.1 v)) ∧
      ∀ (e : Bool) (a : NativeEndCylinder K e),
        let q := (c e a).val
        let f := frame e (c e a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        let k := 1 - χ a.2.val
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          Γ q ![V e a v s,V e a u r] =
            k * Z q ![V e a v s,V e a u r] +
            -χ' a.2.val * (s * A e a.2.val a.1 u - r * A e a.2.val a.1 v)) ∧
        (∀ i : Fin 3, Γ q ![f 0,f i.succ] =
          k * Z q ![f 0,f i.succ] +
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A e a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, Γ q ![f i.succ,f j.succ] =
          k * Z q ![f i.succ,f j.succ]) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          Γ q ![V e a v s,V e a u r] =
            k * Z q ![V e a v s,V e a u r] +
            ∑ i, (-χ' a.2.val * w e i a.2.val) *
              (s * (b e i).val a.1 u - r * (b e i).val a.1 v) := real_two_forms_and_signed_wedges_share_the_same_smooth_axis_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsAndSignedWedgesShareTheSameSmoothAxisLift
