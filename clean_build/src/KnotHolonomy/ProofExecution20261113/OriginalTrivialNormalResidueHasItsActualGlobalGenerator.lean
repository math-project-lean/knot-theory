import KnotHolonomy.ProofExecution20261113.TrivialNormalReduction

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator

universe u

private def diagonal : SU2Model →L[ℂ] SU2Model :=
  Complex.I • ((2 : ℂ) • ((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℂ 0)) - ContinuousLinearMap.id ℂ SU2Model)

private theorem diagonal_coords (v : SU2Model) :
    diagonal v 0 = Complex.I * v 0 ∧ diagonal v 1 = -Complex.I * v 1 := by
  change (Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v) : SU2Model) 0 = _ ∧
    (Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v) : SU2Model) 1 = _
  simp [EuclideanSpace.basisFun_apply]
  ring

private theorem diagonal_skew (v w : SU2Model) :
    inner ℂ (diagonal v) w + inner ℂ v (diagonal w) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply',
    (diagonal_coords v).1, (diagonal_coords v).2,
    (diagonal_coords w).1, (diagonal_coords w).2]
  simp
  ring

private theorem diagonal_det (v w : SU2Model) :
    (diagonal v 0 * w 1 - diagonal v 1 * w 0) +
      (v 0 * diagonal w 1 - v 1 * diagonal w 0) = 0 := by
  rw [(diagonal_coords v).1, (diagonal_coords v).2, (diagonal_coords w).1,
    (diagonal_coords w).2]
  ring

theorem trivial_normal_residue_has_its_actual_global_generator :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    R.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E R ∧
    (∀ (q : R.neighborhood) (v : E.AmbientFiber q.val),
      ASDReference.residueAction E R q v = H q.val v) ∧
    (∀ q v, C q (H q v) = J (C q v)) ∧
    (∀ q v w, H q (v + w) = H q v + H q w) ∧
    (∀ q (z : ℂ) v, H q (z • v) = z • H q v) ∧
    (∀ q v w, inner ℂ (H q v) w + inner ℂ v (H q w) = 0) ∧
    (∀ q v w, E.bundle.determinant q ![H q v, w] +
      E.bundle.determinant q ![v, H q w] = 0) ∧
    (∀ (q : R.neighborhood) v, H q.val (R.projection q v) = R.projection q (H q.val v)) := by
  intro K d G
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let := G.ambientCharts
  let := G.ambientManifold
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.complexVectorBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.smoothVectorBundle
  let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
    (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  let J := fun v : SU2Model =>
    Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
  let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
    E.outer.symmL ℂ q (J (C q v))
  dsimp only
  intro U hU
  let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
  have hE := TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G
  have hR := TrivialNormalReduction.trivialNormalReduction_spec.{u} G U hU
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    have he : E.outer.baseSet = Set.univ := hE.2.1
    rw [he]
    exact Set.mem_univ q
  have hC (q : Completion.Ambient d) (v : E.AmbientFiber q) :
      C q v = E.outer.continuousLinearMapAt ℂ q v :=
    (Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q) v).symm
  have hSC (q : Completion.Ambient d) (v : E.AmbientFiber q) :
      E.outer.symmL ℂ q (C q v) = v := by
    rw [hC]
    exact E.outer.symmL_continuousLinearMapAt (hbase q) _
  have hCS (q : Completion.Ambient d) (v : SU2Model) :
      C q (E.outer.symmL ℂ q v) = v := by
    rw [hC]
    exact E.outer.continuousLinearMapAt_symmL (hbase q) _
  have hP (q : R.neighborhood) (v : E.AmbientFiber q.val) :
      R.projection q v =
        E.outer.symmL ℂ q.val (C q.val v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
    exact (congrArg (R.projection q) (hSC q.val v)).symm.trans (hR.1.2 q (C q.val v))
  have hr (q : R.neighborhood) (v : E.AmbientFiber q.val) :
      ASDReference.residueAction E R q v = H q.val v := by
    change Complex.I • ((2 : ℂ) • R.projection q v - v) =
      E.outer.symmL ℂ q.val (Complex.I •
        ((2 : ℂ) • (C q.val v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - C q.val v))
    rw [map_smul, map_sub, map_smul, hSC, hP]
  let L (q : Completion.Ambient d) : E.AmbientFiber q →L[ℂ] E.AmbientFiber q :=
    (E.outer.symmL ℂ q).comp (diagonal.comp (E.outer.continuousLinearMapAt ℂ q))
  have hL (q : Completion.Ambient d) (v : E.AmbientFiber q) : H q v = L q v :=
    congrArg (fun x => E.outer.symmL ℂ q (diagonal x)) (hC q v)
  refine ⟨hR.1.1, hR.2, hr, fun q v => hCS q (J (C q v)), ?_, ?_, ?_, ?_, ?_⟩
  · intro q v w
    change H q (v + w) = H q v + H q w
    rw [hL q (v + w), hL q v, hL q w]
    exact (L q).map_add v w
  · intro q z v
    change H q (z • v) = z • H q v
    rw [hL q (z • v), hL q v]
    exact (L q).map_smul z v
  · intro q v w
    have hi (x y : SU2Model) :
        inner ℂ (E.outer.symmL ℂ q x) (E.outer.symmL ℂ q y) = inner ℂ x y :=
      hE.2.2.2.1 q x y
    have e := diagonal_skew (C q v) (C q w)
    rw [← hi (diagonal (C q v)) (C q w), ← hi (C q v) (diagonal (C q w)),
      hSC, hSC] at e
    exact e
  · intro q v w
    have hd (x y : SU2Model) :
        E.bundle.determinant q ![E.outer.symmL ℂ q x, E.outer.symmL ℂ q y] =
          x 0 * y 1 - x 1 * y 0 := hE.2.2.2.2 q x y
    have e := diagonal_det (C q v) (C q w)
    rw [← hd (diagonal (C q v)) (C q w), ← hd (C q v) (diagonal (C q w)),
      hSC, hSC] at e
    exact e
  · intro q v
    change H q.val (R.projection q v) = R.projection q (H q.val v)
    rw [← hr q, ← hr q]
    change Complex.I • ((2 : ℂ) • R.projection q (R.projection q v) - R.projection q v) =
      R.projection q (Complex.I • ((2 : ℂ) • R.projection q v - v))
    rw [map_smul, map_sub, map_smul]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    R.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E R ∧
    (∀ (q : R.neighborhood) (v : E.AmbientFiber q.val),
      ASDReference.residueAction E R q v = H q.val v) ∧
    (∀ q v, C q (H q v) = J (C q v)) ∧
    (∀ q v w, H q (v + w) = H q v + H q w) ∧
    (∀ q (z : ℂ) v, H q (z • v) = z • H q v) ∧
    (∀ q v w, inner ℂ (H q v) w + inner ℂ v (H q w) = 0) ∧
    (∀ q v w, E.bundle.determinant q ![H q v, w] +
      E.bundle.determinant q ![v, H q w] = 0) ∧
    (∀ (q : R.neighborhood) v, H q.val (R.projection q v) = R.projection q (H q.val v)) := trivial_normal_residue_has_its_actual_global_generator.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
