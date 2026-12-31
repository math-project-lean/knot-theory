import KnotHolonomy.ProofExecution20261113.OriginalTheSignedTimeWedgeExtendsAcrossTheActualCore
import KnotHolonomy.ProofExecution20261113.OriginalCompactEndCoresShareTheirActualSpatialSupport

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
open OriginalTheSignedTimeWedgeExtendsAcrossTheActualCore
open OriginalCompactEndCoresShareTheirActualSpatialSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedTimeWedgesGiveOnePhysicalCorrection

universe u

/- Retain a zero test for the entire alternating map, including
directions which are not among the four given frame vectors. -/
private theorem on_one_end :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0}))
    (w : ∀ e, Fin (m e) → ℝ → ℝ),
    (∀ e i, ContDiff ℝ ∞ (w e i) ∧ HasCompactSupport (w e i) ∧ tsupport (w e i) ⊆ Ioi 1) →
    ∀ χ' : ℝ → ℝ, ContDiff ℝ ∞ χ' →
    (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
    let H := actualCompletedHeight disk
    let A := fun (e : Bool) (t : ℝ) (q : EndBase K e) => ∑ i, w e i t • (b e i).val q
    let V := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let D := fun e => (Subtype.val : EndBase K e → UnitS3) ''
      (⋃ i, closure {q | (b e i).val q ≠ 0})
    ∀ e : Bool, ∃ B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ q : P, q ∉ nativeEndRegion G e → B q = 0) ∧
      (∀ a : NativeEndCylinder K e, χ' a.2.val • A e a.2.val a.1 = 0 → B (c e a).val = 0) ∧
      (∀ a : NativeEndCylinder K e, B (c e a).val ≠ 0 →
        a.1.val ∈ D e ∧ a.2.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      (∀ q : P, q ∈ nativeCore G ∨ q ∈ nativeEndRegion G (!e) ∨
        H q.val < 5 / 4 ∨ 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      ∀ a : NativeEndCylinder K e,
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
            (s * (b e i).val a.1 u - r * (b e i).val a.1 v) := by
  intro K disk ν omega S hG hn m b hb w hw χ' hχ hl hr G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c frame hf H A V D e
  obtain ⟨t,X,B,hread,_,_,_,_,_,hs,heval,hzero,hgerm,hrows⟩ :=
    signed_time_wedge_extends_across_the_actual_core S hG e (c e) (frame e)
      (hf e) hn (m e) (b e) (w e) (hw e) χ' hχ hl hr
  have hz (a : NativeEndCylinder K e)
      (hz' : χ' a.2.val • A e a.2.val a.1 = 0) : B (c e a).val = 0 := by
    have h := hread (c e a)
    rw [(c e).symm_apply_apply] at h
    apply ContinuousAlternatingMap.ext
    intro v
    rw [heval]
    let dt : Fin 2 → ℝ := fun i =>
      mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t (c e a).val (v i)
    let dX : Fin 2 → Model 3 := fun i =>
      mfderiv (𝓡 4) (𝓡 3) X (c e a).val (v i)
    change -χ' (t (c e a).val) *
      (dt 0 * A e (t (c e a).val) (X (c e a).val) (dX 1) -
       dt 1 * A e (t (c e a).val) (X (c e a).val) (dX 0)) = 0
    rcases smul_eq_zero.mp hz' with hχa|hA
    · rw [h.1,hχa,neg_zero,zero_mul]
    · have hzA (x : Model 3) :
          A e (t (c e a).val) (X (c e a).val) x = 0 := by
        rw [h.1,h.2,hA]; rfl
      simp only [hzA,mul_zero,sub_self]
  have hcore := compact_end_cores_share_their_actual_spatial_support
    (ASDGeometry.endKnot (K := K) e) ν hn (m e) (b e) (hb e)
  have hspace := (hcore.2.2.2.2.2.2 (w e)).1
  refine ⟨B, hs, fun q hq => hzero q (Or.inl hq), hz, ?_, ?_, hrows⟩
  · intro a ha
    have hnz : χ' a.2.val • A e a.2.val a.1 ≠ 0 := fun h => ha (hz a h)
    have hnA : A e a.2.val a.1 ≠ 0 := fun h => hnz (by rw [h,smul_zero])
    have hnχ : χ' a.2.val ≠ 0 := fun h => hnz (by rw [h,zero_smul])
    exact ⟨hspace _ _ hnA, lt_of_not_ge (fun h => hnχ (hl _ h)),
      lt_of_not_ge (fun h => hnχ (hr _ h))⟩
  · intro q hq
    apply hgerm q
    exact hq.imp_right (fun h => h.imp_right Or.inr)

/- A carrier in the ambient space is useful for the singular charts.
A carrier in the complement alone would not give an open zero set at
the missing points. The time identity works for any function having
the prescribed two end restrictions. -/
private theorem physical_carrier {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (D : Set UnitS3) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ R : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ q : P, q ∉ nativeEndRegion G e → R q = 0) →
    (∀ a : NativeEndCylinder K e, R (c a).val ≠ 0 →
      a.1.val ∈ D ∧ a.2.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) →
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    ∀ q : P, R q ≠ 0 →
      q.val ∈ ASDGeometry.openEndMap (d := disk) e '' (D ×ˢ T) ∧
      ∀ τ : Completion.Ambient disk → ℝ,
        (∀ p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        τ q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hf R hout hactive T q hq
  have hmem : q ∈ nativeEndRegion G e := by
    by_contra h
    exact hq (hout q h)
  let a := c.symm ⟨q,hmem⟩
  have ha : (c a).val = q := congrArg Subtype.val (c.apply_symm_apply ⟨q,hmem⟩)
  have hn : R (c a).val ≠ 0 := by rw [ha]; exact hq
  obtain ⟨hD,ht⟩ := hactive a hn
  let p : UnitS3 × Completion.PositiveTime :=
    (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
  obtain ⟨_,hp,_⟩ := hf a
  have he : ASDGeometry.openEndMap (d := disk) e p = q.val :=
    (congrArg Subtype.val hp).trans (congrArg Subtype.val ha)
  refine ⟨⟨p,⟨hD,ht.1.le,ht.2.le⟩,he⟩,?_⟩
  intro τ hτ
  rw [← he, hτ]
  exact ht

private theorem add_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (B C : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap))
    (hC : CovariantSobolev.SmoothTensor ℝ (fun q => (C q).toContinuousMultilinearMap)) :
    CovariantSobolev.SmoothTensor ℝ (fun q => (B q + C q).toContinuousMultilinearMap) := by
  intro q i
  exact (hB q i).add (hC q i)

private theorem time_germ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (B : ∀ q : ASDGeometry.Complement G,
      TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (τ : Completion.Ambient disk → ℝ) (hτ : Continuous τ)
    (hs : ∀ q, B q ≠ 0 → τ q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) :
    ∀ q : ASDGeometry.Complement G, τ q.val < 5 / 4 ∨ 7 / 4 < τ q.val →
      ∀ᶠ p in 𝓝 q, B p = 0 := by
  intro q hq
  let P := ASDGeometry.Complement G
  let O := (Icc (5 / 4 : ℝ) (7 / 4))ᶜ
  have ho : IsOpen O := isClosed_Icc.isOpen_compl
  have hm : τ q.val ∈ O := by
    intro h
    rcases hq with hq|hq
    · exact (not_lt_of_ge h.1) hq
    · exact (not_lt_of_ge h.2) hq
  have ht : Continuous (fun p : P => τ p.val) := hτ.comp continuous_subtype_val
  filter_upwards [(ho.preimage ht).mem_nhds hm] with p hp
  by_contra h
  exact hp ⟨(hs p h).1.le,(hs p h).2.le⟩

theorem the_two_signed_time_wedges_give_one_physical_correction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0}))
    (w : ∀ e, Fin (m e) → ℝ → ℝ),
    (∀ e i, ContDiff ℝ ∞ (w e i) ∧ HasCompactSupport (w e i) ∧ tsupport (w e i) ⊆ Ioi 1) →
    ∀ χ' : ℝ → ℝ, ContDiff ℝ ∞ χ' →
    (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
    let H := actualCompletedHeight disk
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
    ∃ R : Bool → ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
      let B := fun q : P => R false q + R true q
      (∀ e q, q ∉ nativeEndRegion G e → R e q = 0) ∧
      (∀ e (a : NativeEndCylinder K e),
        χ' a.2.val • A e a.2.val a.1 = 0 → R e (c e a).val = 0) ∧
      (∀ e q, q ∈ nativeEndRegion G e → ∀ᶠ p in 𝓝 q, B p = R e p) ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ q : P, B q ≠ 0 → q.val ∈ E ∧ H q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 ∨ 7 / 4 < H q.val →
        ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ τ : Completion.Ambient disk → ℝ,
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        ∀ q : P, 7 / 4 ≤ τ q.val → B q = 0) ∧
      (∀ τ : Completion.Ambient disk → ℝ, Continuous τ →
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        ∀ q : P, τ q.val < 5 / 4 ∨ 7 / 4 < τ q.val → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      ∀ (e : Bool) (a : NativeEndCylinder K e),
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
            (s * (b e i).val a.1 u - r * (b e i).val a.1 v) := by
  intro K disk ν omega S hG hn m b hb w hw χ' hχ hl hr G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c frame hf H A V D T E
  have hside := on_one_end S hG hn m b hb w hw χ' hχ hl hr c frame hf
  choose R hR using hside
  let B := fun q : P => R false q + R true q
  have hout (e : Bool) := (hR e).2.1
  have htest (e : Bool) := (hR e).2.2.1
  have hnear (e : Bool) := (hR e).2.2.2.2.1
  have hrows (e : Bool) := (hR e).2.2.2.2.2
  have hone (e : Bool) (q : P) (hq : q ∈ nativeEndRegion G e) :
      ∀ᶠ p in 𝓝 q, B p = R e p := by
    cases e
    · filter_upwards [hnear true q (Or.inr (Or.inl hq))] with p hp
      exact congrArg (R false p + ·) hp |>.trans (add_zero _)
    · filter_upwards [hnear false q (Or.inr (Or.inl hq))] with p hp
      exact congrArg (· + R true p) hp |>.trans (zero_add _)
  have hregion (e : Bool) := physical_carrier S e (c e) (D e) (frame e) (hf e)
    (R e) (hout e) (hR e).2.2.2.1
  have hactive (q : P) (hq : B q ≠ 0) :
      q.val ∈ E ∧ ∀ τ : Completion.Ambient disk → ℝ,
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        τ q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4) := by
    have hex : ∃ e, R e q ≠ 0 := by
      by_contra! h
      exact hq (by unfold B; rw [h false,h true,add_zero])
    obtain ⟨e,he⟩ := hex
    obtain ⟨hmem,ht⟩ := hregion e q he
    exact ⟨mem_iUnion.mpr ⟨e,hmem⟩,fun τ hτ => ht τ (hτ e)⟩
  have hs := add_smooth (R false) (R true) (hR false).1 (hR true).1
  have htime (τ : Completion.Ambient disk → ℝ)
      (hτ : ∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val)
      (q : P) (hlate : 7 / 4 ≤ τ q.val) : B q = 0 := by
    by_contra hq
    exact (not_lt_of_ge hlate) ((hactive q hq).2 τ hτ).2
  refine ⟨R,?_⟩
  intro B'
  refine ⟨hout,htest,hone,hs,?_,?_,htime,?_,?_⟩
  · intro q hq
    have h := hactive q hq
    exact ⟨h.1,h.2 H (fun e p => actualCompletedHeight_openEnd disk e p)⟩
  · intro q hq
    have h (e : Bool) : ∀ᶠ p in 𝓝 q, R e p = 0 :=
      hnear e q (hq.imp_right Or.inr)
    filter_upwards [h false,h true] with p hp hp'
    change R false p + R true p = 0
    rw [hp,hp',add_zero]
  · intro τ hτ hτe
    exact time_germ G B τ hτ (fun q hq => (hactive q hq).2 τ hτe)
  · intro e a q f Y
    have hq : B q = R e q := (hone e q (c e a).property).self_of_nhds
    have heq : B' q = R e q := hq
    rw [heq]
    exact hrows e a

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedTimeWedgesGiveOnePhysicalCorrection
