import KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceTransportsItsActualSectionsAndDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection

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
open private same_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection
open private same_frame_base same_inverse_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction
open KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceTransportsItsActualSectionsAndDerivatives

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMeasuredReferencePreservesItsActualFirstColumn

universe u

private theorem same_zero {W : Type} {V V' : W → Type u}
    (hV : V' = V)
    (n : ∀ p, NormedAddCommGroup (V p)) (n' : ∀ p, NormedAddCommGroup (V' p))
    (hn : HEq n' n) (q : W) :
    HEq (letI := n'; (0 : V' q)) (letI := n; (0 : V q)) := by
  cases hV
  cases hn
  rfl

private theorem transport_parallel {Q Z : Type} {V V' : Q → Type u}
    (smooth : (∀ p, V p) → Prop)
    (smooth' : (∀ p, V' p) → Prop)
    (connection : (∀ p, V p) → ∀ q, Z → V q)
    (connection' : (∀ p, V' p) → ∀ q, Z → V' q)
    (proj : ∀ p, V p → V p)
    (proj' : ∀ p, V' p → V' p)
    (move : ∀ p, V' p → V p)
    (hinj : ∀ p, Function.Injective (move p))
    (direction : Q → Z → Z)
    (hproj : ∀ p w, move p (proj' p w) = proj p (move p w))
    (hsmooth : ∀ s, smooth' s ↔ smooth (fun p => move p (s p)))
    (hconnection : ∀ s q v, move q (connection' s q v) =
      connection (fun p => move p (s p)) q (direction q v))
    (hparallel : ∀ s, smooth s →
      smooth (fun p => proj p (s p)) ∧
      ∀ q v, connection (fun p => proj p (s p)) q v = proj q (connection s q v)) :
    ∀ s, smooth' s →
      smooth' (fun p => proj' p (s p)) ∧
      ∀ q v, connection' (fun p => proj' p (s p)) q v = proj' q (connection' s q v) := by
  intro s hs
  let push := fun (t : ∀ p, V' p) p => move p (t p)
  let t := fun p => proj' p (s p)
  have he : push t = fun p => proj p (push s p) :=
    funext fun p => hproj p (s p)
  obtain ⟨hsection, hderiv⟩ := hparallel (push s) ((hsmooth s).mp hs)
  constructor
  · apply (hsmooth t).mpr
    change smooth (push t)
    rw [he]
    exact hsection
  · intro q v
    apply hinj q
    calc
      move q (connection' t q v) = connection (push t) q (direction q v) :=
        hconnection t q v
      _ = connection (fun p => proj p (push s p)) q (direction q v) :=
        congrArg (fun a => connection a q (direction q v)) he
      _ = proj q (connection (push s) q (direction q v)) :=
        hderiv q (direction q v)
      _ = proj q (move q (connection' s q v)) :=
        congrArg (proj q) (hconnection s q v).symm
      _ = move q (proj' q (connection' s q v)) :=
        (hproj q _).symm

theorem the_same_measured_reference_preserves_its_actual_first_column :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let G := S.completion
    let G' := R.completion
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    B.atlas = A.atlas →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
      (@NativeSU2Bundle.fiberBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
    let keeps := fun T : ASDSetup.Raw.{u} d ν omega =>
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
      let Q := ASDGeometry.Complement G
      let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
        E.outer.symmL ℂ q
          (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
        ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
          T.reference.val.val (fun p => p₀ p.val (s p)) q v =
            p₀ q.val (T.reference.val.val s q v)
    keeps S → keeps R := by
  intro K d ν omega S R hF
    A B W outer inner oldBundle newBundle G G' P P' Z evalRef dComp
    hAtlas hNorm hHerm hReal hTower hTop hFB hCV hRV hOuter hRef keeps hS
  obtain ⟨U, hU, _, _, _, hSmooth, hConn, _⟩ :=
    the_same_open_reference_transports_its_actual_sections_and_derivatives
      K d G G' S.bundle R.bundle S.reference R.reference hF hAtlas hNorm hHerm
      hReal hTower hTop hFB hCV hRV hRef
  -- Keep both chart instances local. The fibers agree only through hF.
  let read := fun T : ASDSetup.Raw.{u} d ν omega =>
    letI := T.completion.ambientCharts
    fun (q : W) (w : T.bundle.AmbientFiber q) =>
      (T.bundle.outer (⟨q, w⟩ : TotalSpace SU2Model T.bundle.AmbientFiber)).2
  let write := fun T : ASDSetup.Raw.{u} d ν omega =>
    letI := T.completion.ambientCharts
    fun (q : W) (v : SU2Model) => T.bundle.outer.symmL ℂ q v
  let first := fun v : SU2Model =>
    (v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0
  let column := fun T : ASDSetup.Raw.{u} d ν omega =>
    fun (q : ASDGeometry.Complement T.completion) (w : T.bundle.Fiber q) =>
      write T q.val (first (read T q.val w))
  -- No global frame hypothesis is needed for this transport.
  have hBase (q : W) :
      (letI := A; q ∈ S.bundle.outer.baseSet) ↔
      (letI := B; q ∈ R.bundle.outer.baseSet) := by
    constructor
    · exact same_frame_base hF
        (@NativeSU2Bundle.totalTopology W _ A oldBundle)
        (@NativeSU2Bundle.totalTopology W _ B newBundle) hTop
        (@FramedSU2BundleData.outer W _ A outer inner S.bundle)
        (@FramedSU2BundleData.outer W _ B outer inner R.bundle) hOuter q
    · exact same_frame_base hF.symm
        (@NativeSU2Bundle.totalTopology W _ B newBundle)
        (@NativeSU2Bundle.totalTopology W _ A oldBundle) hTop.symm
        (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
        (@FramedSU2BundleData.outer W _ A outer inner S.bundle) hOuter.symm q
  have hWrite (q : W) (v : SU2Model) : HEq (write R q v) (write S q v) := by
    by_cases ho : (letI := A; q ∈ S.bundle.outer.baseSet)
    · have hn := (hBase q).mp ho
      have en := (letI := B; R.bundle.outer.symmL_apply (R := ℂ) hn v)
      have eo := (letI := A; S.bundle.outer.symmL_apply (R := ℂ) ho v)
      have hi := same_inverse_frame hF
        (@NativeSU2Bundle.normedFiber W _ A oldBundle)
        (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
        (@NativeSU2Bundle.totalTopology W _ A oldBundle)
        (@NativeSU2Bundle.totalTopology W _ B newBundle) hTop
        (@FramedSU2BundleData.outer W _ A outer inner S.bundle)
        (@FramedSU2BundleData.outer W _ B outer inner R.bundle) hOuter q v
      exact ((heq_of_eq en).trans hi).trans (heq_of_eq eo.symm)
    · have hn := mt (hBase q).mpr ho
      have en := (letI := B; R.bundle.outer.symmL_apply_of_notMem (R := ℂ) hn v)
      have eo := (letI := A; S.bundle.outer.symmL_apply_of_notMem (R := ℂ) ho v)
      have hz := same_zero hF
        (@NativeSU2Bundle.normedFiber W _ A oldBundle)
        (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm q
      exact ((heq_of_eq en).trans hz).trans (heq_of_eq eo.symm)
  let move := fun (q : P') (w : R.bundle.Fiber q) =>
    cast (congrFun hF q.val) w
  have hMove (q : P') : Function.Injective (move q) := by
    intro x y h
    apply (U q).injective
    exact (hU q x).trans (h.trans (hU q y).symm)
  have hRead (q : P') (w : R.bundle.Fiber q) :
      read R q.val w = read S q.val (move q w) :=
    same_coordinates hF
      (@NativeSU2Bundle.totalTopology W _ A oldBundle)
      (@NativeSU2Bundle.totalTopology W _ B newBundle) hTop
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle)
      (@FramedSU2BundleData.outer W _ B outer inner R.bundle) hOuter q.val
      (cast_heq (congrFun hF q.val) w).symm
  have hReturn (q : P') (v : SU2Model) :
      move q (write R q.val v) = write S q.val v := by
    have hx := cast_heq (congrFun hF q.val) (write R q.val v)
    exact eq_of_heq (hx.trans (hWrite q.val v))
  have hColumn (q : P') (w : R.bundle.Fiber q) :
      move q (column R q w) = column S q (move q w) := by
    calc
      move q (column R q w) = write S q.val (first (read R q.val w)) :=
        hReturn q (first (read R q.val w))
      _ = write S q.val (first (read S q.val (move q w))) :=
        congrArg (fun c => write S q.val (first c)) (hRead q w)
      _ = column S q (move q w) := rfl
  have hDerivative (s : ASDConfiguration.Section R.bundle) (q : P') (v : Z) :
      move q (evalRef R.bundle R.reference s q v) =
        evalRef S.bundle S.reference (fun p => move p (s p)) q (dComp q v) :=
    (hU q (evalRef R.bundle R.reference s q v)).symm.trans (hConn s q v)
  exact transport_parallel (Q := P') (Z := Z)
    (V := S.bundle.Fiber) (V' := R.bundle.Fiber)
    (ASDConfiguration.SmoothSection S.bundle)
    (ASDConfiguration.SmoothSection R.bundle)
    (evalRef S.bundle S.reference)
    (evalRef R.bundle R.reference)
    (column S) (column R) move hMove (fun q v => dComp q v)
    hColumn hSmooth hDerivative hS

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    let G := S.completion
    let G' := R.completion
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    B.atlas = A.atlas →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
      (@NativeSU2Bundle.fiberBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
      let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
      HEq (evalRef R.bundle R.reference s' q v)
        (evalRef S.bundle S.reference s q (dComp q v))) →
    let keeps := fun T : ASDSetup.Raw.{u} d ν omega =>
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
      let Q := ASDGeometry.Complement G
      let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
        E.outer.symmL ℂ q
          (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
        ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
        ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
          T.reference.val.val (fun p => p₀ p.val (s p)) q v =
            p₀ q.val (T.reference.val.val s q v)
    keeps S → keeps R := the_same_measured_reference_preserves_its_actual_first_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMeasuredReferencePreservesItsActualFirstColumn
