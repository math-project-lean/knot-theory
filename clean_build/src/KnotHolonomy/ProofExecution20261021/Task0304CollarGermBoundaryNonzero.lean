import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! An actual collar push removes the midpoint from the endpoint image.
Absolute homotopy invariance and the actual relative pair sequence then force
the connecting boundary of every normalized nonzero midpoint germ to be nonzero. -/
noncomputable section
open CategoryTheory AlgebraicTopology Set Function
open scoped _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304CollarGermBoundaryNonzero
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

private abbrev CollarRadius (rho : ℝ) := ↥(Set.Ico (0 : ℝ) rho)

private def collarCap {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [TopologicalSpace Sigma]
    (rho : ℝ) (V : Set W) (C : (Sigma × CollarRadius rho) ≃ₜ ↥V) : Set W :=
  (fun z : Sigma × CollarRadius rho => (C z).val) ''
    {z : Sigma × CollarRadius rho | z.2.val ≤ 3*rho/4}

private theorem ctp_cap_compact
    {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [TopologicalSpace Sigma] [CompactSpace Sigma]
    (sigma : ℝ) (hSigma : 0 < sigma) (V : Set W)
    (C : (Sigma × CollarRadius sigma) ≃ₜ ↥V) :
    IsCompact (collarCap sigma V C) := by
  let a : ℝ := 3 * sigma / 4
  have haSigma : a < sigma := by
    dsimp [a]
    linarith
  let toRadius : ↥(Set.Icc (0 : ℝ) a) → CollarRadius sigma := fun t =>
    ⟨t.val, ⟨t.property.1, lt_of_le_of_lt t.property.2 haSigma⟩⟩
  have hRadius : Continuous toRadius := continuous_subtype_val.subtype_mk _
  let f : Sigma × ↥(Set.Icc (0 : ℝ) a) → W := fun z =>
    (C (z.1, toRadius z.2)).val
  have hParameter : Continuous
      (fun z : Sigma × ↥(Set.Icc (0 : ℝ) a) => (z.1, toRadius z.2)) :=
    continuous_fst.prodMk (hRadius.comp continuous_snd)
  have hf : Continuous f :=
    continuous_subtype_val.comp (C.continuous.comp hParameter)
  have hDomain : IsCompact
      (Set.univ : Set (Sigma × ↥(Set.Icc (0 : ℝ) a))) := isCompact_univ
  have hImage : IsCompact (f '' Set.univ) := hDomain.image hf
  have hCap : f '' Set.univ = collarCap sigma V C := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.1, toRadius z.2), z.2.property.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      let t : ↥(Set.Icc (0 : ℝ) a) :=
        ⟨z.2.val, ⟨z.2.property.1, hz⟩⟩
      refine ⟨(z.1, t), Set.mem_univ _, ?_⟩
      change (C (z.1, toRadius t)).val = (C z).val
      have hPair : (z.1, toRadius t) = z := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          rfl
      exact congrArg (fun q : Sigma × CollarRadius sigma => (C q).val) hPair
  simpa only [hCap] using hImage

private theorem ctp_cap_subset
    {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [TopologicalSpace Sigma]
    (sigma : ℝ) (V : Set W)
    (C : (Sigma × CollarRadius sigma) ≃ₜ ↥V) :
    collarCap sigma V C ⊆ V := by
  rintro w ⟨z, hz, rfl⟩
  exact (C z).property

private theorem ctp_cap_coord_iff
    {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [TopologicalSpace Sigma]
    (sigma : ℝ) (V : Set W)
    (C : (Sigma × CollarRadius sigma) ≃ₜ ↥V) (w : ↥V) :
    w.val ∈ collarCap sigma V C ↔ (C.symm w).2.val ≤ 3 * sigma / 4 := by
  constructor
  · rintro ⟨z, hz, hzw⟩
    have hzw' : C z = w := Subtype.ext hzw
    rw [← hzw', C.symm_apply_apply]
    exact hz
  · intro hz
    exact ⟨C.symm w, hz, congrArg Subtype.val (C.apply_symm_apply w)⟩


private theorem ctp_closed_paste
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hCover : A ∪ B = Set.univ)
    (f : C(A, Y)) (g : C(B, Y))
    (hfg : ∀ (x : X) (hxA : x ∈ A) (hxB : x ∈ B),
      f ⟨x, hxA⟩ = g ⟨x, hxB⟩) :
    ∃ R : C(X, Y),
      (∀ (x : X) (hxA : x ∈ A), R x = f ⟨x, hxA⟩) ∧
      (∀ (x : X) (hxB : x ∈ B), R x = g ⟨x, hxB⟩) := by
  classical
  have hB_of_notA (x : X) (hxA : x ∉ A) : x ∈ B := by
    have hxCover : x ∈ A ∪ B := by
      rw [hCover]
      exact Set.mem_univ x
    exact hxCover.resolve_left hxA
  let R0 : X → Y := fun x =>
    if hxA : x ∈ A then f ⟨x, hxA⟩ else g ⟨x, hB_of_notA x hxA⟩
  have hRA : ∀ (x : X) (hxA : x ∈ A), R0 x = f ⟨x, hxA⟩ := by
    intro x hxA
    simp [R0, hxA]
  have hRB : ∀ (x : X) (hxB : x ∈ B), R0 x = g ⟨x, hxB⟩ := by
    intro x hxB
    by_cases hxA : x ∈ A
    · exact (hRA x hxA).trans (hfg x hxA hxB)
    · simp [R0, hxA]
  have hContA : ContinuousOn R0 A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hRestrict : A.domRestrict R0 = (f : A → Y) := by
      funext x
      exact hRA x.val x.property
    rw [hRestrict]
    exact f.continuous
  have hContB : ContinuousOn R0 B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hRestrict : B.domRestrict R0 = (g : B → Y) := by
      funext x
      exact hRB x.val x.property
    rw [hRestrict]
    exact g.continuous
  have hCont : Continuous R0 := by
    apply continuousOn_univ.mp
    simpa only [hCover] using hContA.union_of_isClosed hContB hA hB
  exact ⟨⟨R0, hCont⟩, hRA, hRB⟩



/-- Absolute collar push, with endpoint height 3*rho/4 and a jointly continuous
closed-cover paste.  This fragment imports no M811 proof authority. -/
private theorem collar_absolute_push_avoids_midpoint
    {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (rho : ℝ) (hrho : 0 < rho) (V : Set W) (hV : IsOpen V)
    (C : (Sigma × CollarRadius rho) ≃ₜ ↥V) (p0 : Sigma) :
    ∃ F : C(W,W), ∃ H : ContinuousMap.Homotopy (ContinuousMap.id W) F,
      (∀ w : W,
        F w ≠ (C (p0,⟨rho/2,by constructor <;> linarith⟩)).val) := by
  classical
  let D := Sigma × CollarRadius rho
  let h : ℝ := 3*rho/4
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hhrho : h < rho := by dsimp [h]; linarith
  let cap : Set W := collarCap rho V C
  let low : Set W := (fun z : D => (C z).val) '' {z : D | z.2.val < h}
  let core : Set W := lowᶜ
  have hLowOpen : IsOpen low := by
    have hParam : IsOpen {z : D | z.2.val < h} :=
      (isOpen_Iio : IsOpen (Iio h)).preimage
        (continuous_subtype_val.comp continuous_snd)
    exact (hV.isOpenMap_subtype_val.comp C.isOpenMap) _ hParam
  have hCoreClosed : IsClosed core := hLowOpen.isClosed_compl
  have hCapClosed : IsClosed cap := (ctp_cap_compact rho hrho V C).isClosed
  have hCapV : cap ⊆ V := ctp_cap_subset rho V C
  have hLowCap : low ⊆ cap := by
    rintro w ⟨z,hz,rfl⟩
    refine ⟨z,?_,rfl⟩
    change z.2.val ≤ 3*rho/4
    change z.2.val < h at hz
    exact hz.le
  have hCover : cap ∪ core = univ := by
    apply Set.eq_univ_of_forall
    intro w
    by_cases hw : w ∈ low
    · exact Or.inl (hLowCap hw)
    · exact Or.inr hw
  let intoV : C(↥cap,↥V) :=
    ⟨(fun w => ⟨w.val,hCapV w.property⟩),continuous_subtype_val.subtype_mk _⟩
  let q : C(↥cap,D) :=
    ⟨(fun w => C.symm (intoV w)),C.symm.continuous.comp intoV.continuous⟩
  have hCq (w : ↥cap) : (C (q w)).val = w.val :=
    congrArg Subtype.val (C.apply_symm_apply (intoV w))
  have hqCap (w : ↥cap) : (q w).2.val ≤ h := by
    exact (ctp_cap_coord_iff rho V C (intoV w)).mp w.property
  have hBounds (z : unitInterval × ↥cap) :
      0 ≤ (1-z.1.val)*(q z.2).2.val + z.1.val*h ∧
        (1-z.1.val)*(q z.2).2.val + z.1.val*h < rho := by
    have ht : 0 ≤ 1-z.1.val := sub_nonneg.mpr z.1.property.2
    constructor
    · exact add_nonneg (mul_nonneg ht (q z.2).2.property.1)
        (mul_nonneg z.1.property.1 hh0.le)
    · have hu : (1-z.1.val)*(q z.2).2.val + z.1.val*h ≤ h := by
        calc
          (1-z.1.val)*(q z.2).2.val + z.1.val*h ≤
              (1-z.1.val)*h + z.1.val*h :=
            add_le_add (mul_le_mul_of_nonneg_left (hqCap z.2) ht) le_rfl
          _ = h := by ring
      exact lt_of_le_of_lt hu hhrho
  let radius : C(unitInterval × ↥cap,CollarRadius rho) :=
    { toFun := fun z =>
        ⟨(1-z.1.val)*(q z.2).2.val + z.1.val*h,hBounds z⟩
      continuous_toFun :=
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_snd.comp
            (q.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            continuous_const)).subtype_mk _ }
  let push : C(unitInterval × ↥cap,W) :=
    { toFun := fun z => (C ((q z.2).1,radius z)).val
      continuous_toFun := continuous_subtype_val.comp
        (C.continuous.comp
          ((continuous_fst.comp (q.continuous.comp continuous_snd)).prodMk
            radius.continuous)) }
  have hPushZero (w : ↥cap) : push (0,w) = w.val := by
    have hr : radius (0,w) = (q w).2 := by
      apply Subtype.ext
      change (1-0)*(q w).2.val + 0*h = (q w).2.val
      ring
    change (C ((q w).1,radius (0,w))).val = w.val
    rw [hr]
    exact hCq w
  have hPushFix (t : unitInterval) (w : ↥cap) (hw : w.val ∈ core) :
      push (t,w) = w.val := by
    have hr : h ≤ (q w).2.val := by
      by_contra hn
      exact hw ⟨q w,lt_of_not_ge hn,hCq w⟩
    have heq : radius (t,w) = (q w).2 := by
      apply Subtype.ext
      change (1-t.val)*(q w).2.val + t.val*h = (q w).2.val
      have hrEq : (q w).2.val = h := le_antisymm (hqCap w) hr
      rw [hrEq]
      ring
    change (C ((q w).1,radius (t,w))).val = w.val
    rw [heq]
    exact hCq w
  have hPushOneCore (w : ↥cap) : push (1,w) ∈ core := by
    rintro ⟨z,hz,hzw⟩
    have hEq : z = ((q w).1,radius (1,w)) :=
      C.injective (Subtype.ext hzw)
    rw [hEq] at hz
    change (1-1)*(q w).2.val + 1*h < h at hz
    norm_num at hz
  let A : Set (unitInterval × W) := Prod.snd ⁻¹' cap
  let B : Set (unitInterval × W) := Prod.snd ⁻¹' core
  have hA : IsClosed A := hCapClosed.preimage continuous_snd
  have hB : IsClosed B := hCoreClosed.preimage continuous_snd
  have hAB : A ∪ B = univ := by
    change Prod.snd ⁻¹' cap ∪ Prod.snd ⁻¹' core = univ
    rw [← Set.preimage_union,hCover,Set.preimage_univ]
  let capMap : C(↥A,W) :=
    { toFun := fun z => push (z.val.1,⟨z.val.2,z.property⟩)
      continuous_toFun := push.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
  let coreMap : C(↥B,W) :=
    ⟨(fun z => z.val.2),continuous_snd.comp continuous_subtype_val⟩
  have hAgree : ∀ (z : unitInterval × W) (hzA : z ∈ A) (hzB : z ∈ B),
      capMap ⟨z,hzA⟩ = coreMap ⟨z,hzB⟩ := by
    intro z hzA hzB
    exact hPushFix z.1 ⟨z.2,hzA⟩ hzB
  obtain ⟨G,hGA,hGB⟩ := ctp_closed_paste A B hA hB hAB capMap coreMap hAgree
  have hGzero (w : W) : G (0,w) = w := by
    have hw : w ∈ cap ∪ core := by rw [hCover]; trivial
    rcases hw with hwCap | hwCore
    · rw [hGA (0,w) hwCap]
      exact hPushZero ⟨w,hwCap⟩
    · rw [hGB (0,w) hwCore]
      rfl
  let F : C(W,W) :=
    ⟨(fun w => G (1,w)),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id W) F :=
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hGzero
      map_one_left := fun _ => rfl }
  have hFcore (w : W) : F w ∈ core := by
    have hw : w ∈ cap ∪ core := by rw [hCover]; trivial
    rcases hw with hwCap | hwCore
    · change G (1,w) ∈ core
      rw [hGA (1,w) hwCap]
      exact hPushOneCore ⟨w,hwCap⟩
    · change G (1,w) ∈ core
      rw [hGB (1,w) hwCore]
      exact hwCore
  refine ⟨F,H,?_⟩
  intro w heq
  have hqLow : (C (p0,⟨rho/2,by constructor <;> linarith⟩)).val ∈ low := by
    refine ⟨(p0,⟨rho/2,by constructor <;> linarith⟩),?_,rfl⟩
    change rho/2 < h
    dsimp [h]
    linarith
  have hwCore := hFcore w
  rw [heq] at hwCore
  exact hwCore hqLow


private abbrev coeffQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

/-- If an actual self-map is homotopic to identity and actually misses q,
the absolute H3 projection into the puncture pair is zero. -/
private theorem puncture_h3_projection_zero_of_actual_avoiding_homotopy
    (W : Type u) [TopologicalSpace W] (q : W)
    (F : C(W,W)) (H : (ContinuousMap.id W).Homotopy F)
    (hAvoid : ∀ x : W, F x ≠ q) :
    HomologicalComplex.homologyMap
      ((actualSingularPair W ({q}ᶜ)).chainComplexπ
        (C := ModuleCat.{u} ℚ) coeffQ.{u}) 3 = 0 := by
  let R : ModuleCat.{u} ℚ := coeffQ.{u}
  let Pq := actualSingularPair W ({q}ᶜ)
  let HF := (singularHomologyFunctor (ModuleCat.{u} ℚ) 3).obj R
  let Fq : C(W,↥({q}ᶜ : Set W)) :=
    { toFun := fun x => ⟨F x,by
        simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using (hAvoid x)⟩
      continuous_toFun := F.continuous.subtype_mk (fun x => by
        simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using (hAvoid x)) }
  have hFactor : TopCat.ofHom F =
      TopCat.ofHom Fq ≫ actualSubsetInclusion W ({q}ᶜ) := by
    ext x
    rfl
  have hHom := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{u} ℚ) (X := TopCat.of W) (Y := TopCat.of W)
    (f := TopCat.ofHom (ContinuousMap.id W)) (g := TopCat.ofHom F) H R 3
  change HF.map (TopCat.ofHom (ContinuousMap.id W)) =
    HF.map (TopCat.ofHom F) at hHom
  have hId : TopCat.ofHom (ContinuousMap.id W) = 𝟙 (TopCat.of W) := rfl
  rw [hId,CategoryTheory.Functor.map_id] at hHom
  have hKill : HF.map (TopCat.ofHom F) ≫ Pq.homologyπ R 3 = 0 := by
    rw [hFactor,CategoryTheory.Functor.map_comp,Category.assoc]
    change HF.map (TopCat.ofHom Fq) ≫
      (SSet.homologyMap Pq.hom R 3 ≫ Pq.homologyπ R 3) = 0
    rw [Pq.homologyMap_hom_homologyπ,CategoryTheory.Limits.comp_zero]
  rw [← hHom,Category.id_comp] at hKill
  exact hKill

/-- LES exactness: a nonzero normalized puncture germ cannot arise from a
relative class whose actual connecting boundary is zero. -/
private theorem relative_h3_boundary_ne_zero_of_puncture_germ
    (W : Type u) [TopologicalSpace W] (A : Set W) (q : W)
    (xi : (actualSingularPair W A).homology (C := ModuleCat.{u} ℚ) coeffQ.{u} 3)
    (rA : (actualSingularPair W A).chainComplex (C := ModuleCat.{u} ℚ) coeffQ.{u} ⟶
      (actualSingularPair W ({q}ᶜ)).chainComplex (C := ModuleCat.{u} ℚ) coeffQ.{u})
    (hPi : (actualSingularPair W A).chainComplexπ (C := ModuleCat.{u} ℚ) coeffQ.{u} ≫
      rA = (actualSingularPair W ({q}ᶜ)).chainComplexπ
        (C := ModuleCat.{u} ℚ) coeffQ.{u})
    (hPunctureZero : HomologicalComplex.homologyMap
      ((actualSingularPair W ({q}ᶜ)).chainComplexπ
        (C := ModuleCat.{u} ℚ) coeffQ.{u}) 3 = 0)
    (hGerm : (HomologicalComplex.homologyMap rA 3).hom xi ≠ 0) :
    ((actualSingularPair W A).homologyδ (A := ModuleCat.{u} ℚ) coeffQ.{u} 3 2).hom xi ≠ 0 := by
  let R : ModuleCat.{u} ℚ := coeffQ.{u}
  let PA := actualSingularPair W A
  let Pq := actualSingularPair W ({q}ᶜ)
  intro hBoundary
  have hExact : LinearMap.range (PA.homologyπ R 3).hom =
      LinearMap.ker (PA.homologyδ R 3 2).hom :=
    (PA.homology_exact₃ (A := ModuleCat.{u} ℚ) R 3 2).moduleCat_range_eq_ker
  have hRange : xi ∈ LinearMap.range (PA.homologyπ R 3).hom := by
    rw [hExact]
    exact hBoundary
  obtain ⟨z,hz⟩ := hRange
  have hComp : PA.homologyπ R 3 ≫ HomologicalComplex.homologyMap rA 3 =
      Pq.homologyπ R 3 := by
    change HomologicalComplex.homologyMap (PA.chainComplexπ R) 3 ≫
      HomologicalComplex.homologyMap rA 3 =
        HomologicalComplex.homologyMap (Pq.chainComplexπ R) 3
    rw [← HomologicalComplex.homologyMap_comp,hPi]
  have hValue := congrArg
    (fun k : PA.right.homology R 3 ⟶ Pq.homology R 3 => k.hom z) hComp
  change (HomologicalComplex.homologyMap rA 3).hom
      ((PA.homologyπ R 3).hom z) = (Pq.homologyπ R 3).hom z at hValue
  rw [hz] at hValue
  apply hGerm
  rw [hValue]
  change (HomologicalComplex.homologyMap (Pq.chainComplexπ R) 3).hom z = 0
  rw [hPunctureZero]
  rfl

/-- Private end-to-end consumer.  If the actual homotopy has the reverse
orientation, pass H.symm.  No global puncture-vanishing provider is an input. -/
private theorem relative_h3_boundary_ne_zero_of_actual_avoiding_homotopy
    (W : Type u) [TopologicalSpace W] (A : Set W) (q : W)
    (F : C(W,W)) (H : (ContinuousMap.id W).Homotopy F)
    (hAvoid : ∀ x : W, F x ≠ q)
    (xi : (actualSingularPair W A).homology (C := ModuleCat.{u} ℚ) coeffQ.{u} 3)
    (rA : (actualSingularPair W A).chainComplex (C := ModuleCat.{u} ℚ) coeffQ.{u} ⟶
      (actualSingularPair W ({q}ᶜ)).chainComplex (C := ModuleCat.{u} ℚ) coeffQ.{u})
    (hPi : (actualSingularPair W A).chainComplexπ (C := ModuleCat.{u} ℚ) coeffQ.{u} ≫
      rA = (actualSingularPair W ({q}ᶜ)).chainComplexπ
        (C := ModuleCat.{u} ℚ) coeffQ.{u})
    (hGerm : (HomologicalComplex.homologyMap rA 3).hom xi ≠ 0) :
    ((actualSingularPair W A).homologyδ (A := ModuleCat.{u} ℚ) coeffQ.{u} 3 2).hom xi ≠ 0 := by
  exact relative_h3_boundary_ne_zero_of_puncture_germ W A q xi rA hPi
    (puncture_h3_projection_zero_of_actual_avoiding_homotopy W q F H hAvoid) hGerm


/-- For one actual collar, a nonzero normalized midpoint germ of a relative
class forces the same class to have nonzero actual connecting boundary. -/
theorem collar_germ_boundary_nonzero :
  ∀ {W0 : Type u} [TopologicalSpace W0] [T2Space W0] [CompactSpace W0]
    (A : Set W0) (hA : IsClosed A)
    (Sigma : Type u) [TopologicalSpace Sigma]
    (rho : ℝ) (hRho : 0 < rho) (V : Set W0) (hV : IsOpen V)
    (b : Sigma ≃ₜ ↥A)
    (C : (Sigma × ↥(Set.Ico (0 : ℝ) rho)) ≃ₜ ↥V)
    (hC0 : ∀ p : Sigma,
      (C (p,⟨0,le_rfl,hRho⟩)).val = (b p).val)
    (p0 : Sigma),
  let q : W0 :=
    (C (p0,⟨rho / 2,(half_pos hRho).le,half_lt_self hRho⟩)).val
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let PA := actualSingularPair W0 A
  let Pq := actualSingularPair W0 ({q}ᶜ)
  ∀ (xi : (PA.chainComplex (C := ModuleCat.{u} ℚ) R).homology
        (C := ModuleCat.{u} ℚ) 3)
    (rA : PA.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
      Pq.chainComplex (C := ModuleCat.{u} ℚ) R),
    PA.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rA =
      Pq.chainComplexπ (C := ModuleCat.{u} ℚ) R →
    (HomologicalComplex.homologyMap rA 3).hom xi ≠ 0 →
    (PA.homologyδ R 3 2).hom xi ≠ 0 := by
  classical
  intro W0 _ _ _ A hA Sigma _ rho hRho V hV b C hC0 p0 q R PA Pq xi rA hPi hGerm
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA.isCompact
  letI : CompactSpace Sigma := b.symm.compactSpace
  obtain ⟨F,H,hAvoid⟩ := collar_absolute_push_avoids_midpoint rho hRho V hV C p0
  exact relative_h3_boundary_ne_zero_of_actual_avoiding_homotopy
    W0 A q F H hAvoid xi rA hPi hGerm

end KnotHolonomy.ProofExecution20261021.Task0304CollarGermBoundaryNonzero
