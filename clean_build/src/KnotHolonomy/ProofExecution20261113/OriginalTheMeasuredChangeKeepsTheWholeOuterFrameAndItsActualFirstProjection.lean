import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction

noncomputable section
open Set Function Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix InnerProductSpace ComplexConjugate
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 45000000
open private same_frame_base same_inverse_frame same_projection_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection

universe u

private theorem same_coordinates {W : Type} [TopologicalSpace W] {V V' : W → Type u}
    (hV : V' = V)
    (t : TopologicalSpace (TotalSpace SU2Model V))
    (t' : TopologicalSpace (TotalSpace SU2Model V')) (ht : HEq t' t)
    (e : letI := t; Trivialization SU2Model (π SU2Model V))
    (e' : letI := t'; Trivialization SU2Model (π SU2Model V'))
    (he : HEq e' e) (q : W)
    {x : V q} {x' : V' q} (hx : HEq x' x) :
    (letI := t'; (e' (⟨q, x'⟩ : TotalSpace SU2Model V')).2) =
    (letI := t; (e (⟨q, x⟩ : TotalSpace SU2Model V)).2) := by
  cases hV
  cases ht
  cases he
  cases hx
  rfl

private theorem same_inner_value {W : Type} {V V' : W → Type u}
    (hV : V' = V)
    (n : ∀ p, NormedAddCommGroup (V p)) (n' : ∀ p, NormedAddCommGroup (V' p))
    (hn : HEq n' n)
    (h : letI := n; ∀ p, InnerProductSpace ℂ (V p))
    (h' : letI := n'; ∀ p, InnerProductSpace ℂ (V' p))
    (hh : HEq h' h) (q : W)
    {x y : V q} {x' y' : V' q} (hx : HEq x' x) (hy : HEq y' y) :
    (letI := n'; letI := h'; Inner.inner ℂ x' y') =
    (letI := n; letI := h; Inner.inner ℂ x y) := by
  cases hV
  cases hn
  cases hh
  cases hx
  cases hy
  rfl

private theorem same_determinant_value {W : Type} {V V' : W → Type u}
    (hV : V' = V)
    (n : ∀ p, NormedAddCommGroup (V p)) (n' : ∀ p, NormedAddCommGroup (V' p))
    (hn : HEq n' n)
    (h : letI := n; ∀ p, InnerProductSpace ℂ (V p))
    (h' : letI := n'; ∀ p, InnerProductSpace ℂ (V' p))
    (hh : HEq h' h)
    (D : letI := n; letI := h; ∀ p, V p [⋀^Fin 2]→L[ℂ] ℂ)
    (D' : letI := n'; letI := h'; ∀ p, V' p [⋀^Fin 2]→L[ℂ] ℂ)
    (hd : HEq D' D) (q : W)
    {x y : V q} {x' y' : V' q} (hx : HEq x' x) (hy : HEq y' y) :
    (letI := n'; letI := h'; D' q ![x', y']) =
    (letI := n; letI := h; D q ![x, y]) := by
  cases hV
  cases hn
  cases hh
  cases hd
  cases hx
  cases hy
  rfl

theorem the_measured_change_keeps_the_whole_outer_frame_and_its_actual_first_projection :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (_hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    let data := fun T : ASDSetup.Raw.{u} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    data S → data R := by
  intro K d ν omega S R hF hN A B W outer inner oldBundle newBundle
    hNorm hHerm hTop hDet hOuter hInner hProj data hS
  have hOld (q : W) :
      letI := A
      q ∈ S.bundle.outer.baseSet := by
    let _ := A
    have hb : S.bundle.outer.baseSet = Set.univ := hS.1
    exact hb.symm ▸ Set.mem_univ q
  have hNew (q : W) :
      letI := B
      q ∈ R.bundle.outer.baseSet :=
    same_frame_base hF
      (@NativeSU2Bundle.totalTopology W _ A oldBundle)
      (@NativeSU2Bundle.totalTopology W _ B newBundle) hTop
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle)
      (@FramedSU2BundleData.outer W _ B outer inner R.bundle) hOuter q (hOld q)
  have hFrame (q : W) (v : SU2Model) :
      HEq (letI := B; R.bundle.outer.symmL ℂ q v)
        (letI := A; S.bundle.outer.symmL ℂ q v) := by
    have hn := (letI := B; R.bundle.outer.symmL_apply (R := ℂ) (hNew q) v)
    have ho := (letI := A; S.bundle.outer.symmL_apply (R := ℂ) (hOld q) v)
    have hi := same_inverse_frame hF
      (@NativeSU2Bundle.normedFiber W _ A oldBundle)
      (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
      (@NativeSU2Bundle.totalTopology W _ A oldBundle)
      (@NativeSU2Bundle.totalTopology W _ B newBundle) hTop
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle)
      (@FramedSU2BundleData.outer W _ B outer inner R.bundle) hOuter q v
    exact ((heq_of_eq hn).trans hi).trans (heq_of_eq ho.symm)
  refine ⟨Set.eq_univ_of_forall hNew, ?_, ?_, ?_, ?_⟩
  · exact eq_of_heq ((hInner.trans (heq_of_eq hS.2.1)).trans hOuter.symm)
  · intro q v w
    have hi := same_inner_value hF
      (@NativeSU2Bundle.normedFiber W _ A oldBundle)
      (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle)
      (@NativeSU2Bundle.hermitianFiber W _ B newBundle) hHerm
      q (hFrame q v) (hFrame q w)
    exact hi.trans (hS.2.2.1 q v w)
  · intro q v w
    have hd := same_determinant_value hF
      (@NativeSU2Bundle.normedFiber W _ A oldBundle)
      (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle)
      (@NativeSU2Bundle.hermitianFiber W _ B newBundle) hHerm
      (@NativeSU2Bundle.determinant W _ A oldBundle)
      (@NativeSU2Bundle.determinant W _ B newBundle) hDet
      q (hFrame q v) (hFrame q w)
    exact hd.trans (hS.2.2.2.1 q v w)
  · intro q w
    let p : S.normalReduction.neighborhood :=
      ⟨q.val, Eq.mp (congrArg (fun U : TopologicalSpace.Opens W => q.val ∈ U) hN)
        q.property⟩
    let x : S.bundle.AmbientFiber q.val := cast (congrFun hF q.val) w
    have hx : HEq w x := (cast_heq (congrFun hF q.val) w).symm
    have hp := same_projection_value hF
      (@NativeSU2Bundle.normedFiber W _ A oldBundle)
      (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle)
      (@NativeSU2Bundle.hermitianFiber W _ B newBundle) hHerm
      q.val (S.normalReduction.projection p) (R.normalReduction.projection q)
      (hProj q) hx
    have hc := same_coordinates hF
      (@NativeSU2Bundle.totalTopology W _ A oldBundle)
      (@NativeSU2Bundle.totalTopology W _ B newBundle) hTop
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle)
      (@FramedSU2BundleData.outer W _ B outer inner R.bundle) hOuter q.val hx
    let first := fun v : SU2Model => (v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0
    let c : SU2Model :=
      letI := B
      (R.bundle.outer (⟨q.val, w⟩ : TotalSpace SU2Model R.bundle.AmbientFiber)).2
    have hf := hFrame q.val (first c)
    have hs := congrArg (fun v : SU2Model =>
      letI := A
      S.bundle.outer.symmL ℂ q.val (first v)) hc
    have he := hs.trans (hS.2.2.2.2 p x)
    exact eq_of_heq ((hf.trans (heq_of_eq he)).trans hp.symm)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (_hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    let data := fun T : ASDSetup.Raw.{u} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    data S → data R := the_measured_change_keeps_the_whole_outer_frame_and_its_actual_first_projection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection
