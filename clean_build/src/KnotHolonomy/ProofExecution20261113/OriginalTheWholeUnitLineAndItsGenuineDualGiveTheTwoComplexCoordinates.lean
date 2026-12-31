import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.Dual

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitLineAndItsGenuineDualGiveTheTwoComplexCoordinates

section Coordinates

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The unit vector is taken from the inverse chart.  In particular, the
functional in the second summand acts on an element of the original fiber. -/
private theorem oneGenerator
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (x : V) :
    a x • b 1 = x := by
  rw [← map_smul, smul_eq_mul, mul_one, hba]

private theorem evaluateAtGenerator
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (f : V →L[ℂ] ℂ) (x : V) :
    f x = a x * f (b 1) := by
  calc
    f x = f (a x • b 1) := congrArg f (oneGenerator a b hba x).symm
    _ = a x * f (b 1) := by rw [map_smul, smul_eq_mul]

/-- Explicit reconstruction on both summands.  It is important here that the
second coordinate multiplies the chart itself, a continuous complex functional. -/
private def linearCoordinates
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z) :
    (V × (V →L[ℂ] ℂ)) ≃ₗ[ℂ] SU2Model where
  toFun v := WithLp.toLp 2 ![a v.1, v.2 (b 1)]
  invFun z := (b (z 0), z 1 • a)
  left_inv := by
    intro v
    apply Prod.ext
    · exact hba v.1
    · apply ContinuousLinearMap.ext
      intro x
      change v.2 (b 1) * a x = v.2 x
      exact (mul_comm _ _).trans (evaluateAtGenerator a b hba v.2 x).symm
  right_inv := by
    intro z
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hab (z 0)
    · change z 1 * a (b 1) = z 1
      rw [hab, mul_one]
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_add a x.1 y.1
    · rfl
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_smul a c x.1
    · rfl

/-- Finiteness follows from the inverse already constructed, independently of
any choice of coordinates on the continuous dual. -/
private def coordinates
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z) :
    (V × (V →L[ℂ] ℂ)) ≃L[ℂ] SU2Model :=
  let e := linearCoordinates a b hba hab
  letI : FiniteDimensional ℂ (V × (V →L[ℂ] ℂ)) := e.symm.finiteDimensional
  e.toContinuousLinearEquiv

private theorem lineInner
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hu : ‖b 1‖ = 1) (x y : V) :
    inner ℂ x y = inner ℂ (a x) (a y) := by
  have hunit : inner ℂ (b 1) (b 1) = 1 := inner_self_eq_one_of_norm_eq_one hu
  calc
    inner ℂ x y = inner ℂ (a x • b 1) (a y • b 1) :=
      congrArg₂ (inner ℂ) (oneGenerator a b hba x).symm (oneGenerator a b hba y).symm
    _ = inner ℂ (a x) (a y) := by
      rw [inner_smul_right, inner_smul_left, hunit, mul_one, RCLike.inner_apply]

/-- The inverse Riesz map is conjugate linear.  The sign of conjugation
is fixed by evaluating its defining identity on the actual unit vector. -/
private theorem rieszCoefficient [CompleteSpace V]
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z)
    (hu : ‖b 1‖ = 1) (f : V →L[ℂ] ℂ) :
    a ((InnerProductSpace.toDual ℂ V).symm f) = conj (f (b 1)) := by
  let r := (InnerProductSpace.toDual ℂ V).symm f
  have hr : inner ℂ r (b 1) = f (b 1) :=
    InnerProductSpace.toDual_symm_apply (x := b 1) (y := f)
  rw [lineInner a b hba hu, hab, RCLike.inner_apply, one_mul] at hr
  change a r = conj (f (b 1))
  rw [← hr, starRingEnd_self_apply]

private theorem dualInner [CompleteSpace V]
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z)
    (hu : ‖b 1‖ = 1) (f g : V →L[ℂ] ℂ) :
    inner ℂ ((InnerProductSpace.toDual ℂ V).symm g)
      ((InnerProductSpace.toDual ℂ V).symm f) = inner ℂ (f (b 1)) (g (b 1)) := by
  rw [InnerProductSpace.toDual_symm_apply,
    evaluateAtGenerator a b hba g, rieszCoefficient a b hba hab hu f,
    RCLike.inner_apply']

/-- Reversing the two Riesz representatives in the dual Hermitian form
exactly compensates the conjugation in its coefficient. -/
private theorem coordinateInner [CompleteSpace V]
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z)
    (hu : ‖b 1‖ = 1) (v w : V × (V →L[ℂ] ℂ)) :
    inner ℂ (coordinates a b hba hab v) (coordinates a b hba hab w) =
      inner ℂ v.1 w.1 + inner ℂ ((InnerProductSpace.toDual ℂ V).symm w.2)
        ((InnerProductSpace.toDual ℂ V).symm v.2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (lineInner a b hba hu v.1 w.1).symm
    (dualInner a b hba hab hu v.2 w.2).symm

private theorem coordinateDeterminant
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z)
    (v w : V × (V →L[ℂ] ℂ)) :
    coordinates a b hba hab v 0 * coordinates a b hba hab w 1 -
      coordinates a b hba hab v 1 * coordinates a b hba hab w 0 =
      w.2 v.1 - v.2 w.1 := by
  change a v.1 * w.2 (b 1) - v.2 (b 1) * a w.1 = w.2 v.1 - v.2 w.1
  rw [evaluateAtGenerator a b hba w.2 v.1, evaluateAtGenerator a b hba v.2 w.1,
    mul_comm (v.2 (b 1))]

private theorem firstColumn
    (a : V →L[ℂ] ℂ) (b : ℂ →L[ℂ] V)
    (hba : ∀ x, b (a x) = x) (hab : ∀ z, a (b z) = z)
    (v : V × (V →L[ℂ] ℂ)) :
    coordinates a b hba hab (v.1, 0) =
      (coordinates a b hba hab v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  change (WithLp.toLp 2 ![a v.1, (0 : ℂ)] : SU2Model) =
    a v.1 • EuclideanSpace.basisFun (Fin 2) ℂ 0
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

end Coordinates

/-- The fixed model is the same construction with the identity chart.
Consequently no comparison of different complex dual topologies is needed. -/
private def modelCoordinates : SplitModel ≃L[ℂ] SU2Model :=
  coordinates (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ)
    (fun _ => rfl) (fun _ => rfl)

/-- In an atlas chart on the entire base, both directions of the total map
are determined by a single model equivalence.  This argument uses only the
given real smooth bundle structure. -/
private theorem smoothCoordinates
    {B : Type} [TopologicalSpace B] [ChartedSpace (Model 4) B]
    {D : B → Type} [∀ q, NormedAddCommGroup (D q)]
    [∀ q, NormedSpace ℂ (D q)] [∀ q, NormedSpace ℝ (D q)]
    [TopologicalSpace (TotalSpace SplitModel D)] [FiberBundle SplitModel D]
    [VectorBundle ℝ SplitModel D] [ContMDiffVectorBundle ∞ SplitModel D (𝓡 4)]
    (e : Trivialization SplitModel (TotalSpace.proj : TotalSpace SplitModel D → B))
    [MemTrivializationAtlas e]
    (he : ∀ p, p ∈ e.source)
    (T : ∀ q, D q ≃L[ℂ] SU2Model)
    (hT : ∀ q v, T q v = modelCoordinates (e ⟨q, v⟩).2) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : TotalSpace SplitModel D => (p.proj, T p.proj p.snd)) ∧
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞
      (fun p : B × SU2Model => (⟨p.1, (T p.1).symm p.2⟩ : TotalSpace SplitModel D)) := by
  let A : SplitModel →L[ℝ] SU2Model :=
    modelCoordinates.toContinuousLinearMap.restrictScalars ℝ
  let C : SU2Model →L[ℝ] SplitModel :=
    modelCoordinates.symm.toContinuousLinearMap.restrictScalars ℝ
  constructor
  · have hId : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SplitModel))
        ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞ (id : TotalSpace SplitModel D → _) :=
      contMDiff_id
    have hParts := (e.contMDiff_iff (f := id) (IB := 𝓡 4)
      (IM := (𝓡 4).prod 𝓘(ℝ, SplitModel)) (n := ∞) he).1 hId
    have hRead : (fun p : TotalSpace SplitModel D => T p.proj p.snd) =
        A ∘ (fun p => (e p).2) := funext fun p => hT p.proj p.snd
    have hSmooth : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SplitModel)) 𝓘(ℝ, SU2Model) ∞
        (fun p : TotalSpace SplitModel D => T p.proj p.snd) := by
      rw [hRead]
      exact A.contDiff.comp_contMDiff hParts.2
    exact hParts.1.prodMk hSmooth
  · let g := fun p : B × SU2Model =>
      (⟨p.1, (T p.1).symm p.2⟩ : TotalSpace SplitModel D)
    have hBack : (fun p => (e (g p)).2) = C ∘ Prod.snd := by
      funext p
      apply modelCoordinates.injective
      change modelCoordinates (e ⟨p.1, (T p.1).symm p.2⟩).2 =
        modelCoordinates (modelCoordinates.symm p.2)
      rw [← hT, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    apply (e.contMDiff_iff (f := g) (fun p => he (g p))).2
    refine ⟨contMDiff_fst, ?_⟩
    rw [hBack]
    exact C.contDiff.comp_contMDiff contMDiff_snd

/-- The product chart of the original line and the Hom chart of its dual
has second entry given by precomposition with the inverse frame.  Its target
bundle is the trivial complex line, whose chart acts identically. -/
private theorem actualSplitChart
    {B : Type} [TopologicalSpace B] [ChartedSpace (Model 4) B]
    (L : NativeHermitianLine.{0} B)
    (t : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ L.Fiber → B))
    [t.IsLinear ℂ] [MemTrivializationAtlas t] (ht : ∀ q, q ∈ t.baseSet) :
    ∃ e : Trivialization SplitModel
        (TotalSpace.proj : TotalSpace SplitModel L.SplitFiber → B),
      MemTrivializationAtlas e ∧ (∀ p, p ∈ e.source) ∧
      ∀ q (v : L.SplitFiber q), modelCoordinates (e ⟨q, v⟩).2 =
        WithLp.toLp 2 ![t.continuousLinearMapAt ℂ q v.1, v.2 (t.symmL ℂ q 1)] := by
  let s := Bundle.Trivial.trivialization B ℂ
  let _ : MemTrivializationAtlas s := ⟨rfl⟩
  let h := t.continuousLinearMap (RingHom.id ℂ) s
  let _ : MemTrivializationAtlas h := by
    unfold h
    infer_instance
  let e := t.prod h
  have he : MemTrivializationAtlas e := by
    unfold e
    infer_instance
  refine ⟨e, he, ?_, ?_⟩
  · intro p
    apply e.mem_source.mpr
    exact ⟨ht p.proj, ht p.proj, Set.mem_univ _⟩
  · intro q v
    have hscalar (x : ℂ) : s.continuousLinearMapAt ℂ q x = x := by
      rw [s.continuousLinearMapAt_apply_of_mem ℂ (show q ∈ s.baseSet from Set.mem_univ _)]
      rfl
    change (WithLp.toLp 2 ![(t ⟨q, v.1⟩).2,
      s.continuousLinearMapAt ℂ q (v.2 (t.symmL ℂ q 1))] : SU2Model) = _
    rw [hscalar, t.continuousLinearMapAt_apply_of_mem ℂ (ht q)]

/-- The same global unit frame supplies the Hermitian, determinant and
projection formulas, and both smooth total maps on the prescribed split. -/
theorem the_whole_unit_line_and_its_genuine_dual_give_the_two_complex_coordinates :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ L : ASDSectors.FramedLine.{0} d G,
    letI := L.line.normedFiber
    letI := L.line.fiberBundle
    letI := L.line.splitFiberBundle
    letI := L.splitRegularity.realBundle
    letI := L.splitRegularity.smoothBundle
    letI : ∀ q, TopologicalSpace (L.line.SplitFiber q) := fun q => inferInstance
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := SplitModel) (E := L.line.SplitFiber)
    L.outer.baseSet = Set.univ →
    (∀ q : Completion.Ambient d, ‖L.outer.symmL ℂ q 1‖ = 1) →
    ∃ T : ∀ q : Completion.Ambient d, L.line.SplitFiber q ≃L[ℂ] SU2Model,
      (∀ q v, T q v = WithLp.toLp 2
        ![L.outer.continuousLinearMapAt ℂ q v.1, v.2 (L.outer.symmL ℂ q 1)]) ∧
      (∀ q v w, inner ℂ (T q v) (T q w) = L.line.splitHermitian q v w) ∧
      (∀ q v w, T q v 0 * T q w 1 - T q v 1 * T q w 0 = L.line.splitDeterminant q v w) ∧
      (∀ q (z : SU2Model), T q (L.outer.symmL ℂ q (z 0),
        z 1 • L.outer.continuousLinearMapAt ℂ q) = z) ∧
      (∀ q (v : L.line.SplitFiber q), T q (v.1, 0) = (T q v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : TotalSpace SplitModel L.line.SplitFiber => (p.proj, T p.proj p.snd)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞
        (fun p : Completion.Ambient d × SU2Model =>
          (⟨p.1, (T p.1).symm p.2⟩ : TotalSpace SplitModel L.line.SplitFiber)) := by
  intro K d G L hbase hu
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := L.line.normedFiber
  let _ := L.line.fiberBundle
  let _ := L.line.splitFiberBundle
  let _ := L.splitRegularity.realBundle
  let _ := L.splitRegularity.smoothBundle
  have ht (q : Completion.Ambient d) : q ∈ L.outer.baseSet := by
    rw [hbase]
    exact Set.mem_univ _
  let a (q : Completion.Ambient d) := L.outer.continuousLinearMapAt ℂ q
  let b (q : Completion.Ambient d) := L.outer.symmL ℂ q
  have hba (q : Completion.Ambient d) (x : L.line.Fiber q) : b q (a q x) = x :=
    L.outer.symmL_continuousLinearMapAt (R := ℂ) (ht q) x
  have hab (q : Completion.Ambient d) (z : ℂ) : a q (b q z) = z :=
    L.outer.continuousLinearMapAt_symmL (R := ℂ) (ht q) z
  let T (q : Completion.Ambient d) : L.line.SplitFiber q ≃L[ℂ] SU2Model :=
    coordinates (a q) (b q) (hba q) (hab q)
  refine ⟨T, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro q v w
    exact coordinateInner (a q) (b q) (hba q) (hab q) (hu q) v w
  · intro q v w
    exact coordinateDeterminant (a q) (b q) (hba q) (hab q) v w
  · intro q z
    exact (T q).apply_symm_apply z
  · intro q v
    exact firstColumn (a q) (b q) (hba q) (hab q) v
  · obtain ⟨e, he, hsource, hread⟩ := actualSplitChart L.line L.outer ht
    let _ : MemTrivializationAtlas e := he
    exact smoothCoordinates e hsource T (fun q v => (hread q v).symm)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ L : ASDSectors.FramedLine.{0} d G,
    letI := L.line.normedFiber
    letI := L.line.fiberBundle
    letI := L.line.splitFiberBundle
    letI := L.splitRegularity.realBundle
    letI := L.splitRegularity.smoothBundle
    letI : ∀ q, TopologicalSpace (L.line.SplitFiber q) := fun q => inferInstance
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := SplitModel) (E := L.line.SplitFiber)
    L.outer.baseSet = Set.univ →
    (∀ q : Completion.Ambient d, ‖L.outer.symmL ℂ q 1‖ = 1) →
    ∃ T : ∀ q : Completion.Ambient d, L.line.SplitFiber q ≃L[ℂ] SU2Model,
      (∀ q v, T q v = WithLp.toLp 2
        ![L.outer.continuousLinearMapAt ℂ q v.1, v.2 (L.outer.symmL ℂ q 1)]) ∧
      (∀ q v w, inner ℂ (T q v) (T q w) = L.line.splitHermitian q v w) ∧
      (∀ q v w, T q v 0 * T q w 1 - T q v 1 * T q w 0 = L.line.splitDeterminant q v w) ∧
      (∀ q (z : SU2Model), T q (L.outer.symmL ℂ q (z 0),
        z 1 • L.outer.continuousLinearMapAt ℂ q) = z) ∧
      (∀ q (v : L.line.SplitFiber q), T q (v.1, 0) = (T q v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : TotalSpace SplitModel L.line.SplitFiber => (p.proj, T p.proj p.snd)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞
        (fun p : Completion.Ambient d × SU2Model =>
          (⟨p.1, (T p.1).symm p.2⟩ : TotalSpace SplitModel L.line.SplitFiber)) := the_whole_unit_line_and_its_genuine_dual_give_the_two_complex_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitLineAndItsGenuineDualGiveTheTwoComplexCoordinates
