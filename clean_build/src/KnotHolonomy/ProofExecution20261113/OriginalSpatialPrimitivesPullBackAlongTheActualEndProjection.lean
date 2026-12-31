import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame
import KnotHolonomy.ProofExecution20261113.OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSpatialPrimitivesPullBackAlongTheActualEndProjection

universe u

open private forward_map inverse_map sphere_product from
  KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartRecoversTheActualCylinderCoordinates
open private forward_velocity from
  KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

variable {K : Representative} {disk : ImmersedDisk K}

/-- Use the smooth inverse on the open positive end before restricting
time. The global spatial fallback comes from the knot complement. -/
private theorem recover_coordinates (G : Completion.Geometry disk) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
    (ho : IsOpen (nativeEndRegion G e)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := EndBase K e × Completion.PositiveTime
    let P := ASDGeometry.Complement G
    let U := nativeEndRegion G e
    let ι : NativeEndCylinder K e → D :=
      fun a => (a.1,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
    ∀ F : D → P,
    (∀ a, (F a).val = ASDGeometry.openEndMap (d := disk) e (a.1.val,a.2)) →
    (∀ a, F (ι a) = (c a).val) →
    ∃ (t : P → ℝ) (X : P → EndBase K e),
      (∀ q : U, t q.val = (c.symm q).2.val ∧ X q.val = (c.symm q).1) ∧
      (∀ q ∉ U, t q = 0) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ t U ∧ ContMDiffOn (𝓡 4) (𝓡 3) ∞ X U ∧
      ∀ a : NativeEndCylinder K e,
        (t ∘ F =ᶠ[𝓝 (ι a)] fun b => b.2.val) ∧
        (X ∘ F =ᶠ[𝓝 (ι a)] Prod.fst) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D P U ι F hF hc
  classical
  obtain ⟨x⟩ := complement_nonempty (ASDGeometry.endKnot (K := K) e)
  obtain ⟨W,R,_,hW,hRF,_,hd⟩ := inverse_map G e x ⟨1,(zero_lt_one : (0 : ℝ) < 1)⟩ F hF
  let t : P → ℝ := fun q => if q ∈ U then (R q).2.val else 0
  let X : P → EndBase K e := fun q => (R q).1
  have hR (q : U) : R q.val = ι (c.symm q) := by
    rw [← hRF (ι (c.symm q)), hc, c.apply_symm_apply]
  have hsub : U ⊆ W := by
    intro q hq
    have h := hW (ι (c.symm ⟨q,hq⟩))
    rw [hc, c.apply_symm_apply] at h
    exact h
  have ht (q : P) (hq : q ∈ U) : t q = (R q).2.val := ite_eq_left hq
  refine ⟨t,X,?_,fun _ h => ite_eq_right h,?_,?_,?_⟩
  · intro q
    exact ⟨(ht q.val q.property).trans (congrArg (fun a : D => a.2.val) (hR q)),
      congrArg Prod.fst (hR q)⟩
  · intro q hq
    have htime : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => (R p).2.val) q :=
      (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
        (U := Completion.positiveTimeOpen)).contMDiffAt.comp q (hd q (hsub hq)).snd
    apply ContMDiffAt.contMDiffWithinAt
    apply htime.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hq] with p hp
    exact ht p hp
  · intro q hq
    exact (hd q (hsub hq)).fst.contMDiffWithinAt
  · intro a
    have hcut : IsOpen {b : D | 1 < b.2.val} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    constructor
    · filter_upwards [hcut.mem_nhds (show ι a ∈ {b : D | 1 < b.2.val} from a.2.property)]
        with b hb
      let u : NativeEndCylinder K e := (b.1,⟨b.2.val,hb⟩)
      have hmem : F b ∈ U := by
        change F (ι u) ∈ U
        rw [hc]
        exact (c u).property
      exact (ht _ hmem).trans (congrArg (fun p : D => p.2.val) (hRF b))
    · exact Eventually.of_forall fun b => congrArg Prod.fst (hRF b)

/-- Differentiate both germs on the product with positive time, where
there is no boundary at the artificial cut. -/
private theorem projection_velocity (G : Completion.Geometry disk) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := EndBase K e × Completion.PositiveTime
    let P := ASDGeometry.Complement G
    ∀ (F : D → P) (t : P → ℝ) (X : P → EndBase K e) (a : D),
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F →
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ t (F a) →
    ContMDiffAt (𝓡 4) (𝓡 3) ∞ X (F a) →
    (t ∘ F =ᶠ[𝓝 a] fun b => b.2.val) →
    (X ∘ F =ᶠ[𝓝 a] Prod.fst) →
    ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
      let r := mfderiv Completion.ambientEndModel (𝓡 4) F a (v,s)
      (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t (F a) r : ℝ) = s ∧
      (mfderiv (𝓡 4) (𝓡 3) X (F a) r : Model 3) = v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D P F t X a hF ht hX htime hspace v s r
  let i : Completion.PositiveTime → ℝ := Subtype.val
  let τ : D → Completion.PositiveTime := Prod.snd
  have hi : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ i :=
    contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)
  have hτ : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ τ := contMDiff_snd
  have hFd := (hF a).mdifferentiableAt (by simp)
  constructor
  · change t ∘ F =ᶠ[𝓝 a] i ∘ τ at htime
    have he := htime.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,ℝ))
    have hl := mfderiv_comp a (ht.mdifferentiableAt (by simp)) hFd
    have hr := mfderiv_comp a ((hi (τ a)).mdifferentiableAt (by simp))
      ((hτ a).mdifferentiableAt (by simp))
    have hid : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) i (τ a) = ContinuousLinearMap.id ℝ ℝ :=
      actual_open_subtype_inclusion_derivative Completion.positiveTimeOpen (τ a)
    rw [hl,hr,hid] at he
    unfold τ at he
    rw [mfderiv_snd] at he
    exact DFunLike.congr_fun he (v,s)
  · have he := hspace.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 3)
    have hl := mfderiv_comp a (hX.mdifferentiableAt (by simp)) hFd
    rw [hl,mfderiv_fst] at he
    exact DFunLike.congr_fun he (v,s)

/-- Evaluate the time-dependent covector on the tangent map of the
spatial projection. Both factors use the same base point. -/
private theorem pullback_smooth (G : Completion.Geometry disk) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let T := TangentBundle (𝓡 4) P
    let B := TangentBundle (𝓡 3) (EndBase K e)
    ∀ (U : Set P) (t : P → ℝ) (X : P → EndBase K e)
      (A : ℝ → Covector (ASDGeometry.endKnot (K := K) e)),
    IsOpen U →
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ t U → ContMDiffOn (𝓡 4) (𝓡 3) ∞ X U →
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3).tangent) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × B => A z.1 z.2.proj z.2.2) →
    let L := fun q => (A (t q) (X q)).comp (mfderiv (𝓡 4) (𝓡 3) X q)
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : T => L z.proj z.2) {z | z.proj ∈ U} := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P T B U t X A ho ht hX hA L
  let pr : T → P := Bundle.TotalSpace.proj
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ pr :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have hd : ContMDiffOn (𝓡 4).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓡 4) (𝓡 3) X) (pr ⁻¹' U) := by
    apply (hX.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).congr
    intro z hz
    have hy : z.proj ∈ U := hz
    exact (tangentMapWithin_eq_tangentMap (ho.uniqueMDiffOn _ hy)
      ((hX.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))).symm
  intro z hz
  have hn : pr ⁻¹' U ∈ 𝓝 z := (ho.preimage hp.continuous).mem_nhds hz
  have hc := (ht.contMDiffAt (ho.mem_nhds (show pr z ∈ U from hz))).comp z (hp z)
  have hj := hc.prodMk (hd.contMDiffAt hn)
  exact ((hA (t (pr z),tangentMap (𝓡 4) (𝓡 3) X z)).comp z hj).contMDiffWithinAt

theorem spatial_primitives_pull_back_along_the_actual_end_projection :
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
    ∃ (t : P → ℝ) (X : P → EndBase K e),
      let L := fun q => (A (t q) (X q)).comp (mfderiv (𝓡 4) (𝓡 3) X q)
      IsOpen U ∧ IsOpen (nativeEndRegion G (!e)) ∧ Disjoint U (nativeEndRegion G (!e)) ∧
      (∀ q : U, t q.val = (c.symm q).2.val ∧ X q.val = (c.symm q).1) ∧
      (∀ q ∉ U, t q = 0) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ t U ∧ ContMDiffOn (𝓡 4) (𝓡 3) ∞ X U ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : T => L z.proj z.2) {z | z.proj ∈ U} ∧
      ∀ a : NativeEndCylinder K e,
        let q := (c a).val
        let dt := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t q
        t q = a.2.val ∧ X q = a.1 ∧
        (∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
          (dt (V a v s) : ℝ) = s ∧
          (mfderiv (𝓡 4) (𝓡 3) X q (V a v s) : Model 3) = v ∧
          L q (V a v s) = A a.2.val a.1 v ∧
          L q (V a v s) = ∑ i, w i a.2.val * (b i).val a.1 v) ∧
        (dt (frame (c a) 0) : ℝ) = ASDGeometry.endTimeSign e ∧
        L q (frame (c a) 0) = 0 ∧
        ∀ i : Fin 3, (dt (frame (c a) i.succ) : ℝ) = 0 ∧
          L q (frame (c a) i.succ) =
            A a.2.val a.1 (patchedConeFrame (ASDGeometry.endKnot (K := K) e)
              (ν : ℝ) 1 a.1 i) := by
  intro K disk ν omega S hG e c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe hn m b w hw U T A E V
  let k := ASDGeometry.endKnot (K := K) e
  obtain ⟨_,_,_,_,hA,hEval,_⟩ :=
    finite_time_end_core_sums_recover_their_actual_smooth_spatial_forms k ν hn m b w hw
  obtain ⟨hop,hsep,_⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG
  have ho : IsOpen U := hop e
  have hdis : Disjoint U (nativeEndRegion G (!e)) := by
    unfold U
    cases e
    · exact hsep
    · exact hsep.symm
  let D := EndBase K e × Completion.PositiveTime
  let ι : NativeEndCylinder K e → D :=
    fun a => (a.1,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
  let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val,a.2)
  obtain ⟨F,hF,hFd⟩ := forward_map G e
  have hc (a : NativeEndCylinder K e) : F (ι a) = (c a).val := by
    obtain ⟨_,he,_⟩ := hframe a
    exact Subtype.ext ((hF (ι a)).trans (congrArg Subtype.val he))
  obtain ⟨t,X,hread,hzero,ht,hX,hgerm⟩ := recover_coordinates G e c ho F hF hc
  obtain ⟨hjd,hjv⟩ := sphere_product K e
  refine ⟨t,X,?_⟩
  intro L
  refine ⟨ho,hop (!e),hdis,hread,hzero,ht,hX,
    pullback_smooth G e U t X A ho ht hX hA,?_⟩
  intro a q dt
  have hq : q ∈ U := (c a).property
  have hfa : F (ι a) ∈ U := by rw [hc]; exact hq
  have htx : t q = a.2.val ∧ X q = a.1 := by
    have h := hread (c a)
    rw [c.symm_apply_apply] at h
    exact h
  have hv := projection_velocity G e F t X (ι a) hFd
    (ht.contMDiffAt (ho.mem_nhds hfa)) (hX.contMDiffAt (ho.mem_nhds hfa))
    (hgerm a).1 (hgerm a).2
  have hprod (v : TangentSpace (𝓡 3) a.1) (s : ℝ) :
      (dt (V a v s) : ℝ) = s ∧
      (mfderiv (𝓡 4) (𝓡 3) X q (V a v s) : Model 3) = v := by
    have hd : (mfderiv Completion.ambientEndModel (𝓡 4) F (ι a) (v,s) : Model 4)
        = V a v s := by
      have h := forward_velocity G e F hF hFd hjd (ι a) (v,s)
      rw [hjv (ι a) v s] at h
      exact h
    let r : Model 4 := mfderiv Completion.ambientEndModel (𝓡 4) F (ι a) (v,s)
    have h : (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) t (F (ι a)) r : ℝ) = s ∧
        (mfderiv (𝓡 4) (𝓡 3) X (F (ι a)) r : Model 3) = v := hv v s
    rw [hc] at h
    rw [← hd]
    exact h
  have hL (v : TangentSpace (𝓡 3) a.1) (s : ℝ) :
      L q (V a v s) = A a.2.val a.1 v := by
    let ev : ℝ → EndBase K e → Model 3 → ℝ := fun τ x u => A τ x u
    change ev (t q) (X q) (mfderiv (𝓡 4) (𝓡 3) X q (V a v s)) = _
    change _ = ev a.2.val a.1 v
    rw [(hprod v s).2,htx.1,htx.2]
  refine ⟨htx.1,htx.2,?_,?_⟩
  · intro v s
    exact ⟨(hprod v s).1,(hprod v s).2,hL v s,
      (hL v s).trans (hEval a.2.val a.1 v)⟩
  obtain ⟨hp,_,hf⟩ := hframe a
  let p := j (ι a)
  have h0 : (frame (c a) 0 : Model 4) = V a 0 (ASDGeometry.endTimeSign e) := by
    let r : TangentSpace Completion.ambientEndModel p := (0,ASDGeometry.endTimeSign e)
    have hu : (frame (c a) 0 : Model 4) =
        (ASDGeometry.endVector G e p hp r : Model 4) := eq_of_heq (hf 0)
    have hi := original_complement_inclusion_inverse_is_identity G
      (ASDGeometry.endPoint G e p hp)
      (mfderiv Completion.ambientEndModel (𝓡 4) E p r)
    have hz : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3)
        a.1 0 = 0 := map_zero _
    unfold V
    rw [hz]
    exact hu.trans hi
  refine ⟨(congrArg (fun r : Model 4 => (dt r : ℝ)) h0).trans (hprod _ _).1,
    (congrArg (fun r : Model 4 => L q r) h0).trans ((hL _ _).trans (map_zero _)),?_⟩
  intro i
  let v := patchedConeFrame k (ν : ℝ) 1 a.1 i
  have hs : (frame (c a) i.succ : Model 4) = V a v 0 := by
    let r : TangentSpace Completion.ambientEndModel p :=
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,0)
    have hu : (frame (c a) i.succ : Model 4) =
        (ASDGeometry.endVector G e p hp r : Model 4) := eq_of_heq (hf i.succ)
    exact hu.trans (original_complement_inclusion_inverse_is_identity G
      (ASDGeometry.endPoint G e p hp)
      (mfderiv Completion.ambientEndModel (𝓡 4) E p r))
  exact ⟨(congrArg (fun r : Model 4 => (dt r : ℝ)) hs).trans (hprod v 0).1,
    (congrArg (fun r : Model 4 => L q r) hs).trans (hL v 0)⟩

end KnotHolonomy.ProofExecution20261113.OriginalSpatialPrimitivesPullBackAlongTheActualEndProjection
