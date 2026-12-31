import KnotHolonomy.ProofExecution20261113.OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.Analysis.FredholmIndexConstancy

noncomputable section

open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreShearPreservesItsActualIndex
universe u

def ExpectedOriginalASDCompactCoreShearPreservesItsActualIndex : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let m := S.order
    let φ := S.weight
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ A D m φ
    ∀ (u₀ u₁ : S.Configuration) (a b : ASDAdjoint.CovariantTensor E 1)
      (P : Submodule ℝ X) (Q : Submodule ℝ Y) (T C : P →L[ℝ] Q),
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ a →
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₁ b →
      ASDLinearization.Realizes E J S.atlas g μ A D m φ a P Q T →
      T.IsFredholm → IsCompactOperator (C : P → Q) →
      (∀ z : X × Y, z ∈ CG b ↔
        ∃ (x : P) (y : Q), ((x : X), (y : Y)) ∈ CG a ∧
          z = ((x : X), ((y + C x : Q) : Y))) →
      ASDLinearization.Realizes E J S.atlas g μ A D m φ b P Q (T + C) ∧
      (T + C).IsFredholm ∧ (T + C).index = T.index ∧
      ASDLinearization.CompletedFredholmGoal E J S.atlas g μ A D m φ u₁ ∧
      S.IndexRelation u₀ T.index ∧ S.IndexRelation u₁ T.index ∧
      ∀ i : ℤ, S.IndexRelation u₀ i ↔ S.IndexRelation u₁ i

open scoped InnerProductSpace LinearMap.FiniteRangeSetoid

open private isFredholm_of_compact_parametrices from
  KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

/-- Extend a triangular addition to an ambient continuous linear equivalence. -/
private def ambientShear {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) : (X × Y) ≃L[ℝ] (X × Y) := by
  let fst := ContinuousLinearMap.fst ℝ X Y
  let snd := ContinuousLinearMap.snd ℝ X Y
  let forward := fst.prod (snd + L.comp fst)
  let inverse := fst.prod (snd - L.comp fst)
  refine ContinuousLinearEquiv.equivOfInverse forward inverse ?_ ?_
  · intro z
    change (z.1, z.2 + L z.1 - L z.1) = z
    rw [add_sub_cancel_right]
  · intro z
    change (z.1, z.2 - L z.1 + L z.1) = z
    rw [sub_add_cancel]

/-- The finite-dimensional range carries the compact identity through the same map. -/
private theorem compact_of_finite_range {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : L.toLinearMap.HasNoetherianRange) :
    IsCompactOperator (L : E → F) := by
  let _ : IsNoetherian ℝ L.range := hL.isNoetherian_range
  have hId : IsCompactOperator (_root_.id : L.range → L.range) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact (hId.comp_clm L.rangeRestrict).clm_comp L.range.subtypeL

/-- Keep the actual quasi-inverse and its two compact defects along the real line. -/
private theorem actual_compact_perturbation {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (T C : U →L[ℝ] V) (hT : T.IsFredholm) (hC : IsCompactOperator (C : U → V)) :
    (T + C).IsFredholm ∧ (T + C).index = T.index := by
  obtain ⟨R, hR⟩ := hT.exists_isQuasiInverse
  have hLeft : IsCompactOperator
      ((ContinuousLinearMap.id ℝ U - R.comp T : U →L[ℝ] U) : U → U) :=
    compact_of_finite_range _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp (Setoid.comm.mp hR.1.equiv))
  have hRight : IsCompactOperator
      ((ContinuousLinearMap.id ℝ V - T.comp R : V →L[ℝ] V) : V → V) :=
    compact_of_finite_range _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp (Setoid.comm.mp hR.2.equiv))
  have hPath (t : ℝ) : (T + t • C).IsFredholm := by
    have hCt : IsCompactOperator ((t • C : U →L[ℝ] V) : U → V) := hC.smul t
    apply isFredholm_of_compact_parametrices (T + t • C) R R
    · change IsCompactOperator
        ((ContinuousLinearMap.id ℝ U - R.comp (T + t • C) : U →L[ℝ] U) : U → U)
      rw [ContinuousLinearMap.comp_add, sub_add_eq_sub_sub]
      exact hLeft.sub (hCt.clm_comp R)
    · change IsCompactOperator
        ((ContinuousLinearMap.id ℝ V - (T + t • C).comp R : V →L[ℝ] V) : V → V)
      rw [ContinuousLinearMap.add_comp, sub_add_eq_sub_sub]
      exact hRight.sub (hCt.comp_clm R)
  have hContinuous : Continuous (fun t : ℝ => T + t • C) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hIndex := KnotHolonomy.Analysis.FredholmIndexConstancy.index_eq
    (fun t : ℝ => T + t • C) hContinuous hPath 1 0
  exact ⟨by simpa only [one_smul] using hPath 1,
    by simpa only [one_smul, zero_smul, add_zero] using hIndex⟩

/-- The specified actual core difference transports the graph and its Fredholm index. -/
theorem the_same_original_asd_compact_core_shear_preserves_its_actual_index :
    ExpectedOriginalASDCompactCoreShearPreservesItsActualIndex.{u} := by
  intro K disk ν omega S G E J g μ A D m φ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro X Y CG u₀ u₁ a b P Q T C ha hb hReal hFred hCompact hCore
  have hGraph := hReal.2.2.2.2
  have hP := hReal.2.2.1
  have hQ := hReal.2.2.2.1
  let _ : CompleteSpace P := hP.completeSpace_coe
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  let L : X →L[ℝ] Y := Q.subtypeL.comp (C.comp P.orthogonalProjectionOnto)
  let shear := ambientShear L
  have hShear (x : P) (y : Q) :
      shear ((x : X), (y : Y)) = ((x : X), ((y + C x : Q) : Y)) := by
    change ((x : X), (y : Y) + (C (P.orthogonalProjectionOnto (x : X)) : Y)) = _
    rw [P.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  have hCoreImage : shear '' CG a = CG b := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwClosed : w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ A D m φ a :=
        subset_closure hw
      rw [← hGraph] at hwClosed
      obtain ⟨x, rfl⟩ := hwClosed
      exact (hCore _).2 ⟨x, T x, hw, hShear x (T x)⟩
    · intro hz
      obtain ⟨x, y, hxy, hzEq⟩ := (hCore z).1 hz
      exact ⟨_, hxy, (hShear x y).trans hzEq.symm⟩
  have hRange :
      shear '' Set.range (fun x : P => ((x : X), (T x : Y))) =
        Set.range (fun x : P => ((x : X), ((T + C) x : Y))) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hShear x (T x)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, hShear x (T x)⟩
  have hNewReal : ASDLinearization.Realizes E J S.atlas g μ A D m φ b P Q (T + C) := by
    refine ⟨hReal.1, hReal.2.1, hP, hQ, ?_⟩
    change Set.range (fun x : P => ((x : X), ((T + C) x : Y))) = closure (CG b)
    calc
      _ = shear '' Set.range (fun x : P => ((x : X), (T x : Y))) := hRange.symm
      _ = shear '' closure (CG a) := congrArg (fun s => shear '' s) hGraph
      _ = closure (shear '' CG a) := shear.toHomeomorph.image_closure (CG a)
      _ = closure (CG b) := congrArg closure hCoreImage
  obtain ⟨hNewFred, hIndex⟩ := actual_compact_perturbation (U := P) (V := Q) T C hFred hCompact
  have hOriginal :=
    OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex.the_original_asd_background_has_its_unique_actual_closed_graph_index S u₀
  have hChanged :=
    OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex.the_original_asd_background_has_its_unique_actual_closed_graph_index S u₁
  obtain ⟨hI₀, hAll₀⟩ := hOriginal.2.2.2 a P Q T ha hReal hFred
  obtain ⟨hI₁, hAll₁⟩ := hChanged.2.2.2 b P Q (T + C) hb hNewReal hNewFred
  have hCompleted : ASDLinearization.CompletedFredholmGoal E J S.atlas g μ A D m φ u₁ :=
    hChanged.2.2.1.mp ⟨(T + C).index, hI₁, fun i hi => (hAll₁ i).mp hi⟩
  refine ⟨hNewReal, hNewFred, hIndex, hCompleted, hI₀, hIndex ▸ hI₁, ?_⟩
  intro i
  exact (hAll₀ i).trans (by simpa only [hIndex] using (hAll₁ i).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreShearPreservesItsActualIndex
