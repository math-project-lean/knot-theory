import KnotHolonomy.ProofExecution20261113.TrivialNormalReduction
import KnotHolonomy.FullContracts20261013.ASDAdjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint
open TrivialFramedSU2Bundle TrivialNormalReduction

namespace KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterCoordinatesGiveAGlobalSmoothUnitaryFrame

universe u

variable {K : Representative} {d : ImmersedDisk K}

/-- The ambient framing is defined on the entire complement.  Apply the
inner product identity to its inverse, whose linear part is the inverse
of the *same* trivialization.  No choice of orthonormal bases is needed. -/
private theorem outerUnitary (G : Completion.Geometry d) :
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
      (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
        (F q).symm v = E.outer.symmL ℂ q.val v) ∧
      (∀ (q : ASDGeometry.Complement G) (v w : SU2Model),
        E.bundle.determinant q.val ![(F q).symm v, (F q).symm w] =
          v 0 * w 1 - v 1 * w 0) := by
  let E := trivialFramedBundle.{u} G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hE := trivialFramedBundle_spec.{u} G
  have hbase (q : ASDGeometry.Complement G) : q.val ∈ E.outer.baseSet := by
    have h : E.outer.baseSet = Set.univ := hE.2.1
    rw [h]
    exact Set.mem_univ _
  let T : ∀ q : ASDGeometry.Complement G, SU2Model ≃ₗ[ℂ] E.Fiber q :=
    fun q => (E.outer.linearEquivAt ℂ q.val (hbase q)).symm
  have hT (q : ASDGeometry.Complement G) (v : SU2Model) :
      T q v = E.outer.symmL ℂ q.val v := by
    exact (Trivialization.symmL_apply (R := ℂ) E.outer (hbase q) v).symm
  have hInner (q : ASDGeometry.Complement G) (v w : SU2Model) :
      inner ℂ (T q v) (T q w) = inner ℂ v w := by
    rw [hT q v, hT q w]
    exact hE.2.2.2.1 q.val v w
  let F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model :=
    fun q => ((T q).isometryOfInner (hInner q)).symm
  refine ⟨F, fun _ _ => rfl, hT, ?_⟩
  intro q v w
  change E.bundle.determinant q.val ![T q v, T q w] = _
  rw [hT q v, hT q w]
  exact hE.2.2.2.2 q.val v w

/-- Smoothness in both directions is checked in the pullback of the
ambient outer trivialization.  In particular, the total space here uses
the original topology on the complement bundle. -/
private theorem smoothTotalFrame (G : Completion.Geometry d) :
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
    (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : ASDGeometry.Complement G × SU2Model =>
        (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : TotalSpace SU2Model E.Fiber => (x.proj, F x.proj x.snd)) := by
  intro E F hF
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := E.complexVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  let e := E.outer.pullback (FramedLine.complementInclusion G)
  let _ : MemTrivializationAtlas e := ⟨⟨E.outer, inferInstance, rfl⟩⟩
  have he (x : TotalSpace SU2Model E.Fiber) : x ∈ e.source := by
    rw [e.mem_source]
    change x.proj.val ∈ E.outer.baseSet
    have h : E.outer.baseSet = Set.univ := (trivialFramedBundle_spec.{u} G).2.1
    rw [h]
    exact Set.mem_univ _
  have hRead (x : TotalSpace SU2Model E.Fiber) :
      (e x).2 = F x.proj x.snd := (hF x.proj x.snd).symm
  let g := fun p : ASDGeometry.Complement G × SU2Model =>
    (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)
  have hCancel : (fun p => (e (g p)).2) =
      (Prod.snd : ASDGeometry.Complement G × SU2Model → SU2Model) := by
    funext p
    rw [hRead]
    exact (F p.1).apply_symm_apply p.2
  constructor
  · apply (e.contMDiff_iff (f := g) (fun p => he (g p))).2
    refine ⟨contMDiff_fst, ?_⟩
    rw [hCancel]
    exact contMDiff_snd
  · have hId : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (id : TotalSpace SU2Model E.Fiber → _) :=
      contMDiff_id
    have hParts := (e.contMDiff_iff (f := id) (IB := 𝓡 4)
      (IM := (𝓡 4).prod 𝓘(ℝ, SU2Model)) (n := ∞) he).1 hId
    have hSnd : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
        (fun x : TotalSpace SU2Model E.Fiber => F x.proj x.snd) := by
      have hEq : (fun x : TotalSpace SU2Model E.Fiber => F x.proj x.snd) =
          (fun x => (e x).2) := funext fun x => (hRead x).symm
      rw [hEq]
      exact hParts.2
    exact hParts.1.prodMk hSnd

/-- Testing a section by the global coordinates loses no regularity.
Conversely any smooth model function lifts to a smooth original section. -/
private theorem smoothSections {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : ASDGeometry.Complement G × SU2Model =>
        (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : TotalSpace SU2Model E.Fiber => (x.proj, F x.proj x.snd)) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) ∧
    (∀ f : ASDGeometry.Complement G → SU2Model,
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f →
        SmoothOriginalSection E (fun q => (F q).symm (f q))) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hInverse hForward
  have lift (f : ASDGeometry.Complement G → SU2Model)
      (hf : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f) :
      SmoothOriginalSection E (fun q => (F q).symm (f q)) := by
    have hId : ContMDiff (𝓡 4) (𝓡 4) ∞
        (id : ASDGeometry.Complement G → ASDGeometry.Complement G) := contMDiff_id
    exact hInverse.comp (hId.prodMk hf)
  refine ⟨?_, lift⟩
  intro s
  constructor
  · intro hs
    have hGraph : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun q => (⟨q, s q⟩ : TotalSpace SU2Model E.Fiber)) := hs
    exact hForward.snd.comp hGraph
  · intro hs
    have hLift := lift (fun q => F q (s q)) hs
    have hEq : (fun q => (F q).symm (F q (s q))) = s :=
      funext fun q => (F q).symm_apply_apply (s q)
    rw [hEq] at hLift
    exact hLift

/-- Identify the basis-vector formula used to construct the projection
with the coordinate formula required by the reference connection. -/
private theorem firstAxis (v : SU2Model) :
    v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 =
      WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) i =
    if i = 0 then v 0 else 0
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- The projection and the infinitesimal normal action use exactly the
reduction chosen on the prescribed neighborhood, with no change of gauge. -/
private theorem reductionCoordinates (G : Completion.Geometry d) :
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
    (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
      (F q).symm v = E.outer.symmL ℂ q.val v) →
    ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
        (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
        let R := trivialNormalReduction.{u} G W hW
        R.neighborhood = W ∧
        (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
          (v : E.Fiber q),
          F q (R.projection ⟨q.val, hq⟩ v) =
            WithLp.toLp 2 (fun i => if i = 0 then F q v 0 else 0)) ∧
        (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
          (v : SU2Model),
          R.projection ⟨q.val, hq⟩ ((F q).symm v) =
            (F q).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) ∧
        (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
          (v : E.Fiber q),
          F q (ASDReference.residueAction E R ⟨q.val, hq⟩ v) =
            Complex.I • ((2 : ℂ) •
              (WithLp.toLp 2 (fun i => if i = 0 then F q v 0 else 0) : SU2Model) - F q v)) := by
  intro E F hInv W hW R
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hSpec := (trivialNormalReduction_spec.{u} G W hW).1
  let P := fun v : SU2Model =>
    (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0) : SU2Model)
  have hBack (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
      (v : SU2Model) :
      R.projection ⟨q.val, hq⟩ ((F q).symm v) = (F q).symm (P v) := by
    rw [hInv, hInv]
    have h : R.projection ⟨q.val, hq⟩ (E.outer.symmL ℂ q.val v) =
        E.outer.symmL ℂ q.val (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) :=
      hSpec.2 ⟨q.val, hq⟩ v
    rw [firstAxis] at h
    exact h
  have hRead (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
      (v : E.Fiber q) :
      F q (R.projection ⟨q.val, hq⟩ v) = P (F q v) := by
    have h := hBack q hq (F q v)
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    rw [h, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨hSpec.1, hRead, hBack, ?_⟩
  intro q hq v
  let y : E.Fiber q := R.projection ⟨q.val, hq⟩ v
  have hy : F q y = P (F q v) := hRead q hq v
  change F q (Complex.I • ((2 : ℂ) • y - v)) =
    Complex.I • ((2 : ℂ) • P (F q v) - F q v)
  rw [map_smul, map_sub, map_smul, hy]

/-- The chosen frame keeps both ambient end coordinates, the normalized
determinant, and the smooth structure of the actual restricted bundle.
The frame is chosen once, before the reduction neighborhood is given. -/
theorem trivialOuterCoordinatesGiveAGlobalSmoothUnitaryFrame :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := trivialFramedBundle.{u} G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
      (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
        (F q).symm v = E.outer.symmL ℂ q.val v) ∧
      (∀ (q : ASDGeometry.Complement G) (v w : SU2Model),
        E.bundle.determinant q.val ![(F q).symm v, (F q).symm w] =
          v 0 * w 1 - v 1 * w 0) ∧
      (∀ (side : Bool) (q : ASDGeometry.Complement G) (v : E.Fiber q),
        ASDReference.endCoefficient E side q v = F q v) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : ASDGeometry.Complement G × SU2Model =>
          (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x : TotalSpace SU2Model E.Fiber => (x.proj, F x.proj x.snd)) ∧
      (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
        ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) ∧
      (∀ f : ASDGeometry.Complement G → SU2Model,
        ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f →
          SmoothOriginalSection E (fun q => (F q).symm (f q))) ∧
      (∀ H : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
        (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
          H q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
        H = F) ∧
      ∀ (W : TopologicalSpace.Opens (Completion.Ambient d))
        (hW : Set.range (Completion.surfaceMap d) ⊆ (W : Set (Completion.Ambient d))),
        let R := trivialNormalReduction.{u} G W hW
        R.neighborhood = W ∧
        (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
          (v : E.Fiber q),
          F q (R.projection ⟨q.val, hq⟩ v) =
            WithLp.toLp 2 (fun i => if i = 0 then F q v 0 else 0)) ∧
        (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
          (v : SU2Model),
          R.projection ⟨q.val, hq⟩ ((F q).symm v) =
            (F q).symm (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0))) ∧
        (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
          (v : E.Fiber q),
          F q (ASDReference.residueAction E R ⟨q.val, hq⟩ v) =
            Complex.I • ((2 : ℂ) •
              (WithLp.toLp 2 (fun i => if i = 0 then F q v 0 else 0) : SU2Model) - F q v)) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨F, hRead, hBack, hDet⟩ := outerUnitary.{u} G
  obtain ⟨hInverse, hForward⟩ := smoothTotalFrame.{u} G F hRead
  obtain ⟨hSections, hLift⟩ := smoothSections E F hInverse hForward
  have hEnds (side : Bool) (q : ASDGeometry.Complement G) (v : E.Fiber q) :
      ASDReference.endCoefficient E side q v = F q v := by
    rw [hRead]
    cases side
    · have hInner : E.inner = E.outer := (trivialFramedBundle_spec.{u} G).2.2.1
      change (E.inner (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = _
      rw [hInner]
    · rfl
  have hUnique (H : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (hH : ∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        H q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) :
      H = F := by
    funext q
    apply LinearIsometryEquiv.ext
    intro v
    exact (hH q v).trans (hRead q v).symm
  exact ⟨F, hRead, hBack, hDet, hEnds, hInverse, hForward, hSections, hLift, hUnique,
    reductionCoordinates.{u} G F hBack⟩

end KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterCoordinatesGiveAGlobalSmoothUnitaryFrame
