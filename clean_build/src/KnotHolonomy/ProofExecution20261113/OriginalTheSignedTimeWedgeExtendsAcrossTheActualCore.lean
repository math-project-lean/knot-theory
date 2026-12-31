import KnotHolonomy.ProofExecution20261113.OriginalSpatialPrimitivesPullBackAlongTheActualEndProjection
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes
import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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

open OriginalSpatialPrimitivesPullBackAlongTheActualEndProjection
open TrivialTensorChartSmoothness
open private nativeChartField_smoothAt from
  KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
open private retained_iff from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedTimeWedgeExtendsAcrossTheActualCore

universe u

variable {K : Representative} {disk : ImmersedDisk K}

private def wedge (d l : Model 4 →L[ℝ] ℝ) : Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Model 4) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (d.smulRight l))

private theorem wedge_apply (d l : Model 4 →L[ℝ] ℝ) (v : Fin 2 → Model 4) :
    wedge d l v = d (v 0) * l (v 1) - d (v 1) * l (v 0) := by
  simp only [wedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one,
    one_smul, neg_smul, zero_add, add_zero]
  rfl

/-- On the end the differential of time evaluates smoothly on the entire
tangent bundle. Only the restriction over the open end is used. -/
private theorem time_differential (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let T := TangentBundle (𝓡 4) P
    ∀ (U : Set P) (t : P → ℝ), IsOpen U → ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ t U →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : T => @id ℝ (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t z.proj z.2)) {z | z.proj ∈ U} := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P T U t ho ht
  let pr : T → P := Bundle.TotalSpace.proj
  have hd : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ,ℝ) t) (pr ⁻¹' U) := by
    apply (ht.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).congr
    intro z hz
    have hy : z.proj ∈ U := hz
    exact (tangentMapWithin_eq_tangentMap (ho.uniqueMDiffOn _ hy)
      ((ht.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))).symm
  have hs : ContMDiff 𝓘(ℝ,ℝ).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle 𝓘(ℝ,ℝ) ℝ => @id ℝ z.2) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)
  exact hs.comp_contMDiffOn hd

/-- The chart expression uses two actual coordinate fields. Off the
chosen end all its coefficients vanish on a neighborhood. -/
private theorem smooth_wedge (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let T := TangentBundle (𝓡 4) P
    ∀ (U : Set P) (t : P → ℝ) (L : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (χ' : ℝ → ℝ) (B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    IsOpen U → ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ t U →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : T => L z.proj z.2) {z | z.proj ∈ U} →
    ContDiff ℝ ∞ χ' →
    (∀ q ∉ U, ∀ᶠ p in 𝓝 q, B p = 0) →
    (∀ (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q),
      B q v = -χ' (t q) *
        ((@id ℝ (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t q (v 0))) * L q (v 1) -
         (@id ℝ (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t q (v 1))) * L q (v 0))) →
    CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P T U t L χ' B ho ht hL hχ hzB heval
  have hd := time_differential G U t ho ht
  apply (original_smooth_iff_chart ℝ _).mpr
  intro a γ z hz
  let C := extChartAt (𝓡 4) a
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hn := (isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz
  have hq : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ C.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a) z hz).contMDiffAt hn
  let v := fun (y : Model 4) (j : Fin 2) => chartFrame a y (γ j)
  change ContDiffWithinAt ℝ ∞ (fun y => B (C.symm y) (v y)) C.target z
  by_cases hu : C.symm z ∈ U
  · let X : Fin 2 → Model 4 → T := fun j y => ⟨C.symm y,v y j⟩
    have hX (j : Fin 2) : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4).tangent ∞ (X j) z := by
      have hf := (nativeChartField_smoothAt a (b (γ j)) (C.map_target hz)).comp z hq
      apply hf.congr_of_eventuallyEq
      filter_upwards [hn] with y hy
      exact congrArg (fun u => (⟨C.symm y,u⟩ : T))
        (nativeChartCoordinateField_inverseChart (𝓡 4) a (b (γ j)) hy).symm
    have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ (fun z : T => z.proj) :=
      Bundle.contMDiff_proj (TangentSpace (𝓡 4))
    have hmem (j : Fin 2) : {p : T | p.proj ∈ U} ∈ 𝓝 (X j z) :=
      (ho.preimage hp.continuous).mem_nhds hu
    have hh (j : Fin 2) := (hd.contMDiffAt (hmem j)).comp z (hX j)
    have hl (j : Fin 2) := (hL.contMDiffAt (hmem j)).comp z (hX j)
    have hc := (ht.contMDiffAt (ho.mem_nhds hu)).comp z hq
    have hw := (hχ.contDiffAt.comp z hc.contDiffAt).neg
    have h := hw.mul (((hh 0).contDiffAt.mul (hl 1).contDiffAt).sub
      ((hh 1).contDiffAt.mul (hl 0).contDiffAt))
    simp only [heval]
    exact h.contDiffWithinAt
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.eventually (hzB _ hu)] with y hy
    exact (congrArg (fun b : TangentSpace (𝓡 4) (C.symm y) [⋀^Fin 2]→L[ℝ] ℝ =>
      b (v y)) hy)

/-- Vanishing on the other end uses disjointness, whereas a point in
the core has a whole height neighborhood below the transition. -/
private theorem zero_germs (G : Completion.Geometry disk) (e : Bool) :
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    let U := nativeEndRegion G e
    let H := actualCompletedHeight disk
    ∀ B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    IsOpen (nativeEndRegion G (!e)) → Disjoint U (nativeEndRegion G (!e)) →
    (∀ q : P, q ∉ U ∨ H q.val ≤ 5 / 4 ∨ 7 / 4 ≤ H q.val → B q = 0) →
    ∀ q : P, q ∈ nativeCore G ∨ q ∈ nativeEndRegion G (!e) ∨ q ∉ U ∨
      H q.val < 5 / 4 ∨ 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, B p = 0 := by
  let _ := G.ambientCharts
  intro P U H B hop hdis hz q hq
  have hh : Continuous (fun p : P => H p.val) :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have low (h : H q.val < 5 / 4) : ∀ᶠ p in 𝓝 q, B p = 0 := by
    have hO : IsOpen {p : P | H p.val < 5 / 4} := isOpen_lt hh continuous_const
    filter_upwards [hO.mem_nhds h] with p hp
    exact hz p (Or.inr (Or.inl (le_of_lt hp)))
  have core (h : q ∈ nativeCore G) : ∀ᶠ p in 𝓝 q, B p = 0 :=
    low (lt_of_le_of_lt ((retained_iff G q).mp h) (by norm_num))
  have other (h : q ∈ nativeEndRegion G (!e)) : ∀ᶠ p in 𝓝 q, B p = 0 := by
    filter_upwards [hop.mem_nhds h] with p hp
    exact hz p (Or.inl (fun hu => Set.disjoint_left.mp hdis hu hp))
  rcases hq with h|h|h|h|h
  · exact core h
  · exact other h
  · by_cases ho : q ∈ nativeEndRegion G (!e)
    · exact other ho
    apply core
    unfold U at h
    cases e
    · exact fun hx => Or.elim hx h ho
    · exact fun hx => Or.elim hx ho h
  · exact low h
  · have hO : IsOpen {p : P | 7 / 4 < H p.val} := isOpen_lt continuous_const hh
    filter_upwards [hO.mem_nhds h] with p hp
    exact hz p (Or.inr (Or.inr (le_of_lt hp)))

theorem signed_time_wedge_extends_across_the_actual_core :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ (hn : (ν : ℝ) ≠ 0) (m : ℕ)
      (b : Fin m → Core (ASDGeometry.endKnot (K := K) e) ν hn)
      (w : Fin m → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1) →
    let U := nativeEndRegion G e
    let T := TangentBundle (𝓡 4) P
    let A := fun (t : ℝ) (x : EndBase K e) => ∑ i, w i t • (b i).val x
    let E := ASDGeometry.openEndMap (d := disk) e
    let V := fun (a : NativeEndCylinder K e) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) E p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    ∀ χ' : ℝ → ℝ, ContDiff ℝ ∞ χ' →
    (∀ s ≤ (5 : ℝ) / 4, χ' s = 0) →
    (∀ s ≥ (7 : ℝ) / 4, χ' s = 0) →
    let H := actualCompletedHeight disk
    ∃ (t : P → ℝ) (X : P → EndBase K e)
      (B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let L := fun q => (A (t q) (X q)).comp (mfderiv (𝓡 4) (𝓡 3) X q)
      let dt : P → Model 4 →L[ℝ] ℝ := fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t q
      (∀ q : U, t q.val = (c.symm q).2.val ∧ X q.val = (c.symm q).1) ∧
      (∀ q ∉ U, t q = 0) ∧
      (∀ q ∈ U, t q = H q.val) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ t U ∧ ContMDiffOn (𝓡 4) (𝓡 3) ∞ X U ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : T => L z.proj z.2) {z | z.proj ∈ U} ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q),
        B q v = -χ' (t q) *
          (dt q (v 0) * L q (v 1) - dt q (v 1) * L q (v 0))) ∧
      (∀ q : P, q ∉ U ∨ H q.val ≤ 5 / 4 ∨ 7 / 4 ≤ H q.val → B q = 0) ∧
      (∀ q : P, q ∈ nativeCore G ∨ q ∈ nativeEndRegion G (!e) ∨ q ∉ U ∨
          H q.val < 5 / 4 ∨ 7 / 4 < H q.val → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      ∀ a : NativeEndCylinder K e,
        let q := (c a).val
        let f := frame (c a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V a v s,V a u r] =
            -χ' a.2.val * (s * A a.2.val a.1 u - r * A a.2.val a.1 v)) ∧
        (∀ i : Fin 3, B q ![f 0,f i.succ] =
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, B q ![f i.succ,f j.succ] = 0) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V a v s,V a u r] = ∑ i, (-χ' a.2.val * w i a.2.val) *
            (s * (b i).val a.1 u - r * (b i).val a.1 v) := by
  intro K disk ν omega S hG e c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe hn m b w hw U T A E V χ' hχ hlo hhi H
  obtain ⟨t,X,ho,hop,hdis,hread,htzero,ht,hX,hL,hprod⟩ :=
    spatial_primitives_pull_back_along_the_actual_end_projection S hG e c frame hframe hn m b w hw
  let D : P → Model 4 →L[ℝ] ℝ := fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t q
  let R := fun q => (A (t q) (X q)).comp (mfderiv (𝓡 4) (𝓡 3) X q)
  let B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ :=
    fun q => (-χ' (t q)) • wedge (D q) (R q)
  have heval (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      B q v = -χ' (t q) * (D q (v 0) * R q (v 1) - D q (v 1) * R q (v 0)) := by
    change -χ' (t q) * wedge (D q) (R q) v = _
    exact congrArg (fun x : ℝ => -χ' (t q) * x) (wedge_apply (D q) (R q) v)
  have hH (q : P) (hq : q ∈ U) : t q = H q.val := by
    let a := c.symm ⟨q,hq⟩
    have ha : (c a).val = q := congrArg Subtype.val (c.apply_symm_apply ⟨q,hq⟩)
    let p : UnitS3 × Completion.PositiveTime :=
      (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
    obtain ⟨_,he,_⟩ := hframe a
    have hpoint : E p = q.val := (congrArg Subtype.val he).trans (congrArg Subtype.val ha)
    exact (hread ⟨q,hq⟩).1.trans
      ((actualCompletedHeight_openEnd disk e p).symm.trans (congrArg H hpoint))
  have hz (q : P) (h : q ∉ U ∨ H q.val ≤ 5 / 4 ∨ 7 / 4 ≤ H q.val) : B q = 0 := by
    have hzero : χ' (t q) = 0 := by
      by_cases hu : q ∈ U
      · rw [hH q hu]
        rcases h with h|h|h
        · exact (h hu).elim
        · exact hlo _ h
        · exact hhi _ h
      · rw [htzero q hu]
        exact hlo _ (by norm_num)
    simp only [B,hzero,neg_zero,zero_smul]
  have hg := zero_germs G e B hop hdis hz
  have hs := smooth_wedge G U t R χ' B ho ht hL hχ
    (fun q hq => hg q (Or.inr (Or.inr (Or.inl hq)))) heval
  refine ⟨t,X,B,?_⟩
  intro L dt
  refine ⟨hread,htzero,hH,ht,hX,hL,hs,heval,hz,hg,?_⟩
  intro a q f Y
  obtain ⟨hta,_,hv,hd0,_,hsp⟩ := hprod a
  have hpair (v u : Model 4) :
      B q ![v,u] = -χ' a.2.val * (D q v * R q u - D q u * R q v) := by
    have htq : t q = a.2.val := hta
    exact (heval q ![v,u]).trans
      (congrArg (fun x => -χ' x * (D q v * R q u - D q u * R q v)) htq)
  have hvel (v : TangentSpace (𝓡 3) a.1) (s : ℝ) :
      D q (V a v s) = s ∧ R q (V a v s) = A a.2.val a.1 v :=
    ⟨(hv v s).1,(hv v s).2.2.1⟩
  have hp (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ) :
      B q ![V a v s,V a u r] =
        -χ' a.2.val * (s * A a.2.val a.1 u - r * A a.2.val a.1 v) := by
    rw [hpair,(hvel v s).1,(hvel u r).1,(hvel v s).2,(hvel u r).2]
  have hrow (i : Fin 3) : D q (f i.succ) = 0 ∧
      R q (f i.succ) = A a.2.val a.1 (Y i) := hsp i
  refine ⟨hp,?_,?_,?_⟩
  · intro i
    have h0 : D q (f 0) = ASDGeometry.endTimeSign e := hd0
    rw [hpair,h0,(hrow i).1,(hrow i).2,zero_mul,sub_zero]
  · intro i j
    rw [hpair,(hrow i).1,(hrow j).1,zero_mul,zero_mul,sub_zero,mul_zero]
  · intro v u s r
    have hsum (x : TangentSpace (𝓡 3) a.1) :
        A a.2.val a.1 x = ∑ i, w i a.2.val * (b i).val a.1 x :=
      (hv x 0).2.2.1.symm.trans (hv x 0).2.2.2
    rw [hp,hsum u,hsum v,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedTimeWedgeExtendsAcrossTheActualCore
