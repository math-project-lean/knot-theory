import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalTheWholeOuterFrameSuppliesTheActualFirstColumnOfTheSplit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators


namespace KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame

universe u

section Linear
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def twiceProjection (T : V →L[ℂ] V) : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V - Complex.I • T

private theorem projection_eigen (T : V →L[ℂ] V) (hsq : ∀ z, T (T z) = -z) (v : V) :
    T (twiceProjection T v) = Complex.I • twiceProjection T v := by
  change T (v - Complex.I • T v) = Complex.I • (v - Complex.I • T v)
  rw [map_sub,map_smul,hsq,smul_neg,sub_neg_eq_add,smul_sub,smul_smul,
    Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,add_comm]

private theorem projection_nonzero (T : V →L[ℂ] V)
    (hne : ¬ ∃ z : ℂ, ∀ v : V, T v = z • v) :
    ∃ v, twiceProjection T v ≠ 0 := by
  by_contra! h
  apply hne
  refine ⟨-Complex.I,?_⟩
  intro v
  have he : v = Complex.I • T v := sub_eq_zero.mp (h v)
  calc
    T v = (-Complex.I * Complex.I) • T v := by
      rw [neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    _ = (-Complex.I) • v := by rw [mul_smul,← he]

section Rank
variable [FiniteDimensional ℂ V]

private theorem same_eigenline (T : V →L[ℂ] V) (hd : Module.finrank ℂ V = 2)
    (hne : ¬ ∃ z : ℂ, ∀ v : V, T v = z • v) (s w : V)
    (hs : T s = Complex.I • s) (hw : T w = Complex.I • w) (hs0 : s ≠ 0) :
    ∃ c : ℂ, c • s = w := by
  let D := LinearMap.ker (T.toLinearMap - Complex.I • (LinearMap.id : V →ₗ[ℂ] V))
  have hD (v : V) : v ∈ D ↔ T v = Complex.I • v := by
    change T v - Complex.I • v = 0 ↔ _
    exact sub_eq_zero
  have hlt : Module.finrank ℂ D < 2 := by
    by_contra! h
    have he : D = ⊤ :=
      Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,hd]; exact h)
    exact hne ⟨Complex.I,fun v => (hD v).mp (by rw [he]; exact Submodule.mem_top)⟩
  have hle : Submodule.span ℂ ({s} : Set V) ≤ D :=
    (Submodule.span_singleton_le_iff_mem s D).mpr ((hD s).mpr hs)
  have he : Submodule.span ℂ ({s} : Set V) = D :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hs0]; omega)
  apply Submodule.mem_span_singleton.mp
  rw [he]
  exact (hD w).mpr hw

private theorem eigen_cross_multiply (T : V →L[ℂ] V) (hd : Module.finrank ℂ V = 2)
    (hne : ¬ ∃ z : ℂ, ∀ v : V, T v = z • v) (L : V →L[ℂ] ℂ) (s w : V)
    (hs : T s = Complex.I • s) (hw : T w = Complex.I • w) :
    L s • w = L w • s := by
  by_cases h : s = 0
  · simp [h]
  obtain ⟨c,rfl⟩ := same_eigenline T hd hne s w hs hw h
  rw [map_smul,smul_eq_mul,smul_smul,mul_comm]

end Rank

private theorem projection_bound (T : V →L[ℂ] V) (K : ℝ)
    (h : ∀ v, ‖T v‖ ≤ K * ‖v‖) (v : V) :
    ‖twiceProjection T v‖ ≤ (1 + K) * ‖v‖ := by
  change ‖v - Complex.I • T v‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul,add_mul,one_mul]
  exact add_le_add le_rfl (h v)

private theorem principal_column_bound (T J : V →L[ℂ] V) (L : V →L[ℂ] ℂ) (e : V)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (he : L e = 1) (hj : J e = Complex.I • e)
    (h : ‖T e - J e‖ < 1) : 1 < ‖L (twiceProjection T e)‖ := by
  have ht : twiceProjection T e - (2 : ℂ) • e =
      -Complex.I • (T e - J e) := by
    change e - Complex.I • T e - (2 : ℂ) • e = _
    rw [hj,neg_smul,smul_sub Complex.I (T e),smul_smul,Complex.I_mul_I,neg_one_smul,two_smul]
    abel
  have hb : ‖L (twiceProjection T e) - (2 : ℂ)‖ < 1 := by
    have hp := hL (twiceProjection T e - (2 : ℂ) • e)
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,ht,norm_smul,norm_neg,Complex.norm_I,one_mul] at hp
    exact hp.trans_lt h
  have hc := (le_abs_self _).trans (abs_norm_sub_norm_le (2 : ℂ) (L (twiceProjection T e)))
  rw [norm_sub_rev (2 : ℂ)] at hc
  have ht2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [ht2] at hc
  linarith

end Linear

section Frame

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The same global chart on the actual bundle, with its two smooth total maps. -/
structure ColumnFrame (E : FramedSU2Bundle.{u} d G) where
  read (q : ASDGeometry.Complement G) : E.Fiber q ≃ₗᵢ[ℂ] SU2Model
  determinant (q : ASDGeometry.Complement G) (v w : E.Fiber q) :
    E.Determinant q v w = read q v 0 * read q w 1 - read q v 1 * read q w 0
  forward :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun z : TotalSpace SU2Model E.Fiber => (z.proj, read z.proj z.snd))
  backward :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun z : ASDGeometry.Complement G × SU2Model =>
        (⟨z.1,(read z.1).symm z.2⟩ : TotalSpace SU2Model E.Fiber))

private theorem the_outer_frame (E : FramedSU2Bundle.{u} d G) :
    let P := ASDGeometry.Complement G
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
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    ∃ C : ColumnFrame E, ∀ (q : P) (v : E.Fiber q), C.read q v =
      (E.outer (⟨q.val,v⟩ : TotalSpace SU2Model E.AmbientFiber)).2 := by
  intro P ho hi hd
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
  let f : ContMDiffMap (𝓡 4) (𝓡 4) P (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f
  have hbase (q : P) : q.val ∈ E.outer.baseSet := by rw [ho]; exact Set.mem_univ _
  let ep := E.outer.pullback (FramedLine.complementInclusion G)
  let _ : MemTrivializationAtlas ep := ⟨⟨E.outer,inferInstance,rfl⟩⟩
  have hp (q : P) : q ∈ ep.baseSet := hbase q
  let A (q : P) : E.Fiber q ≃L[ℂ] SU2Model := E.outer.continuousLinearEquivAt ℂ q.val (hbase q)
  have hinv (q : P) (v : E.Fiber q) :
      E.outer.symmL ℂ q.val (A q v) = v := by
    rw [← E.outer.symm_continuousLinearEquivAt_eq (R := ℂ) (hbase q)]
    exact (A q).symm_apply_apply v
  have hn (q : P) (v : E.Fiber q) : ‖A q v‖ = ‖v‖ := by
    have h := hi q.val (A q v) (A q v)
    rw [hinv] at h
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (A q v),norm_eq_sqrt_re_inner (𝕜 := ℂ) v,← h]
  let C (q : P) : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := ⟨(A q).toLinearEquiv,hn q⟩
  have hdet (q : P) (v w : E.Fiber q) :
      E.Determinant q v w = C q v 0 * C q w 1 - C q v 1 * C q w 0 := by
    have h := hd q.val (A q v) (A q w)
    rw [hinv q v,hinv q w] at h
    exact h
  refine ⟨⟨C,hdet,?_,?_⟩,fun _ _ => rfl⟩
  · let T := TotalSpace SU2Model E.Fiber
    have ht : ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (id : T → T) := contMDiff_id
    have h := (ep.contMDiff_iff (IB := 𝓡 4) (f := id) (fun x : T =>
      ep.mem_source.mpr (hp x.proj))).mp ht
    exact h.1.prodMk h.2
  · apply (ep.contMDiff_iff (IB := 𝓡 4) 
      (f := fun z : P × SU2Model => (⟨z.1,(C z.1).symm z.2⟩ : TotalSpace SU2Model E.Fiber))
      (fun z => ep.mem_source.mpr (hp z.1))).mpr
    refine ⟨contMDiff_fst,?_⟩
    change ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) 𝓘(ℝ,SU2Model) ∞
      (fun z : P × SU2Model => C z.1 ((C z.1).symm z.2))
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact
      (show ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) 𝓘(ℝ,SU2Model) ∞
        (fun z : P × SU2Model => z.2) from contMDiff_snd)

namespace ColumnFrame

variable {E : FramedSU2Bundle.{u} d G} (C : ColumnFrame E)

def basisSection (i : Fin 2) : ASDAdjoint.OriginalSection E :=
  fun q => (C.read q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)

def coord (i : Fin 2) (q : ASDGeometry.Complement G) : E.Fiber q →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp (C.read q).toContinuousLinearEquiv.toContinuousLinearMap

private theorem basisNorm (i : Fin 2) (q : ASDGeometry.Complement G) :
    ‖C.basisSection i q‖ = 1 := by
  unfold basisSection
  rw [LinearIsometryEquiv.norm_map]
  exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one i

private theorem basisCoord (i : Fin 2) (q : ASDGeometry.Complement G) :
    C.coord i q (C.basisSection i q) = 1 := by
  change C.read q ((C.read q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)) i = 1
  rw [LinearIsometryEquiv.apply_symm_apply,EuclideanSpace.basisFun_apply]
  apply PiLp.single_eq_same

private theorem coordBound (i : Fin 2) (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    ‖C.coord i q v‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le (C.read q v) i).trans_eq ((C.read q).norm_map v)

private theorem expand (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    C.coord 0 q v • C.basisSection 0 q + C.coord 1 q v • C.basisSection 1 q = v := by
  apply (C.read q).injective
  simp only [map_add,map_smul,basisSection,LinearIsometryEquiv.apply_symm_apply]
  have h := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (C.read q v)
  rw [Fin.sum_univ_two] at h
  exact h

private theorem smooth_iff (s : ASDAdjoint.OriginalSection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDAdjoint.SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ,SU2Model) ∞ (fun q => C.read q (s q)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  constructor
  · intro h
    exact (C.forward.comp h).snd
  · intro h
    have hc := C.backward.comp (contMDiff_id.prodMk h)
    simpa only [Function.comp_def,id_eq,LinearIsometryEquiv.symm_apply_apply,
      ASDAdjoint.SmoothOriginalSection] using hc

private theorem smoothBasis (i : Fin 2) : ASDAdjoint.SmoothOriginalSection E (C.basisSection i) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  apply (C.smooth_iff _).mpr
  simp only [basisSection,LinearIsometryEquiv.apply_symm_apply]
  exact contMDiff_const

private theorem smoothCoord (i : Fin 2) (s : ASDAdjoint.OriginalSection E)
    (hs : ASDAdjoint.SmoothOriginalSection E s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => C.coord i q (s q)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let p : SU2Model →L[ℂ] ℂ := EuclideanSpace.proj i
  exact (p.restrictScalars ℝ).contDiff.contMDiff.comp ((C.smooth_iff s).mp hs)

include C in
private theorem smoothScale (f : ASDGeometry.Complement G → ℂ) (s : ASDAdjoint.OriginalSection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → ASDAdjoint.SmoothOriginalSection E s →
    ASDAdjoint.SmoothOriginalSection E (fun q => f q • s q) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hf hs
  apply (C.smooth_iff _).mpr
  simp only [map_smul]
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × SU2Model => z.1 • z.2) :=
    contDiff_smul
  exact hmul.contMDiff.comp (hf.prodMk_space ((C.smooth_iff s).mp hs))

end ColumnFrame

end Frame

theorem original_outer_frame_has_both_actual_columns :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G),
    let P := ASDGeometry.Complement G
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
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    ∃ read : ∀ q : P, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ (q : P) (v : E.Fiber q), read q v =
        (E.outer (⟨q.val,v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
      (∀ (q : P) (v w : E.Fiber q), E.Determinant q v w =
        read q v 0 * read q w 1 - read q v 1 * read q w 0) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun z : TotalSpace SU2Model E.Fiber => (z.proj, read z.proj z.snd)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun z : P × SU2Model =>
          (⟨z.1,(read z.1).symm z.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
      ∀ i : Fin 2,
        let e : ASDAdjoint.OriginalSection E := fun q =>
          (read q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
        let L : ∀ q : P, E.Fiber q →L[ℂ] ℂ := fun q =>
          (EuclideanSpace.proj i).comp (read q).toContinuousLinearEquiv.toContinuousLinearMap
        ASDAdjoint.SmoothOriginalSection E e ∧ ∀ q : P, L q (e q) = 1 := by
  intro K d G E P ho hi hd
  obtain ⟨C,hread⟩ := the_outer_frame E ho hi hd
  exact ⟨C.read,hread,C.determinant,C.forward,C.backward,
    fun i => ⟨C.smoothBasis i,C.basisCoord i⟩⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G),
    let P := ASDGeometry.Complement G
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
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    ∃ read : ∀ q : P, E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ (q : P) (v : E.Fiber q), read q v =
        (E.outer (⟨q.val,v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
      (∀ (q : P) (v w : E.Fiber q), E.Determinant q v w =
        read q v 0 * read q w 1 - read q v 1 * read q w 0) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun z : TotalSpace SU2Model E.Fiber => (z.proj, read z.proj z.snd)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun z : P × SU2Model =>
          (⟨z.1,(read z.1).symm z.2⟩ : TotalSpace SU2Model E.Fiber)) ∧
      ∀ i : Fin 2,
        let e : ASDAdjoint.OriginalSection E := fun q =>
          (read q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
        let L : ∀ q : P, E.Fiber q →L[ℂ] ℂ := fun q =>
          (EuclideanSpace.proj i).comp (read q).toContinuousLinearEquiv.toContinuousLinearMap
        ASDAdjoint.SmoothOriginalSection E e ∧ ∀ q : P, L q (e q) = 1 := original_outer_frame_has_both_actual_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
